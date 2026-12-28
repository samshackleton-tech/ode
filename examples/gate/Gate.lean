import Receipt
import ElfModel
import Blake3Model
import B32Model

/-!
# What the contracts of the three parts of `gate-check` mean

`elf_gate` finds the contract in an object file and says whether the file is fit to be linked (`GateElf.ValidElf64ETRel`); `b3_slice_256` hashes a part of
a buffer with BLAKE3 (`GateBlake3.blake3_256`, by the text of its specification); `gate_verdict` compares a hash with the 52 letters of an ID
(`GateB32.rfc4648Lower32`). `composed_gate_sound` says what follows when somebody calls all three and the last writes `1`: the object is fit, and the contract
in it is the one with this ID.
-/

namespace Gate
open Ode
open InLean (cons_ nil_ name_)

/-! ## What stands where: the register of an argument is another on AArch64 (`arm`) than on x86-64 -/

/-- The 24-byte header written by `elf_gate` into `a0` (`rdi` on x86-64, `x0` on arm64). -/
def elfOutBytes (arm : Bool) (initial final : State) : List Nat :=
  (List.range 24).map fun k => (final.mem (initial.reg (if arm then 0 else 7) + k)).val

/-- The candidate ELF64 byte slice `a1[0 .. a1_len)` read by `elf_gate`. -/
def elfInBytes (arm : Bool) (initial : State) : List Nat :=
  (List.range (initial.reg 2)).map fun k => (initial.mem (initial.reg (if arm then 1 else 6) + k)).val

/-- The 52-byte target contract ID `a2[0 .. 52)` read by `elf_gate`. -/
def elfWantBytes (arm : Bool) (initial : State) : List Nat :=
  (List.range 52).map fun k => (initial.mem (initial.reg (if arm then 3 else 1) + k)).val

/-- The 32-byte BLAKE3-256 digest written by `b3_slice_256` into `a0`. -/
def b3OutBytes (arm : Bool) (initial final : State) : List Nat :=
  (List.range 32).map fun k => (final.mem (initial.reg (if arm then 0 else 7) + k)).val

/-- The source buffer `a1[0 .. a1_len)` read by `b3_slice_256`. -/
def b3InBytes (arm : Bool) (initial : State) : List Nat :=
  (List.range (initial.reg 2)).map fun k => (initial.mem (initial.reg (if arm then 1 else 6) + k)).val

/-- The slice offset `a2` (`rcx` = reg 1 on x86-64, `x3` = reg 3 on arm64) passed to `b3_slice_256`. -/
def b3Off (arm : Bool) (initial : State) : Nat :=
  initial.reg (if arm then 3 else 1)

/-- The slice length `a3` (`r8` = reg 8 on x86-64, `x4` = reg 31 on arm64) passed to `b3_slice_256`. -/
def b3Len (arm : Bool) (initial : State) : Nat :=
  initial.reg (if arm then 31 else 8)

/-- The 2-byte verdict line written by `gate_verdict` into `a0`. -/
def b32OutBytes (arm : Bool) (initial final : State) : List Nat :=
  (List.range 2).map fun k => (final.mem (initial.reg (if arm then 0 else 7) + k)).val

/-- The 24-byte `elf_gate` output passed as `a1` to `gate_verdict`. -/
def b32HdrBytes (arm : Bool) (initial : State) : List Nat :=
  (List.range 24).map fun k => (initial.mem (initial.reg (if arm then 1 else 6) + k)).val

/-- The 32-byte BLAKE3-256 digest passed as `a2` to `gate_verdict`. -/
def b32DigBytes (initial : State) : List Nat :=
  (List.range 32).map fun k => (initial.mem (initial.reg 2 + k)).val

/-- The 52-byte target contract ID passed as `a3` to `gate_verdict`. -/
def b32WantBytes (arm : Bool) (initial : State) : List Nat :=
  (List.range 52).map fun k => (initial.mem (initial.reg (if arm then 3 else 1) + k)).val

/-! ## Component 1: `elf_gate` -/

/-- Machine-level soundness consequence for `elf_gate`:
    1. All 24 output bytes in `a0` equal `GateElf.elfGateOut` on `(elf, want)`.
    2. Whenever byte 0 of `a0` is `1`, the input `elf` satisfies `GateElf.ValidElf64ETRel`
       for contract ID `want`, with its unique `.accord` section located at
       `[rdU64 out 8 .. rdU64 out 8 + rdU64 out 16)`. -/
def ElfSoundOut (arm : Bool) (initial final : State) : Prop :=
  elfOutBytes arm initial final = GateElf.elfGateOut (elfInBytes arm initial) (elfWantBytes arm initial) ∧
  ((elfOutBytes arm initial final).getD 0 0 = 1 →
    GateElf.ValidElf64ETRel
      (elfInBytes arm initial)
      (elfWantBytes arm initial)
      (GateElf.rdU64 (elfOutBytes arm initial final) 8)
      (GateElf.rdU64 (elfOutBytes arm initial final) 16))

theorem elf_observed {arm : Bool} {initial final : State} (post : (GateElf.order arm).post GateElf.text initial final) : ElfSoundOut arm initial final := by
  have out : elfOutBytes arm initial final = GateElf.elfGateOut (elfInBytes arm initial) (elfWantBytes arm initial) :=
    Receipt.leaves post (.head _) (by cases arm <;> decide)
      (InLean.Is.of_value fun _ => GateElf.f38.said _ _ (by cases arm <;> exact cons_ (name_ rfl) (cons_ (name_ rfl) nil_)))
  exact ⟨out, fun ok => by rw [out] at ok ⊢; exact GateElf.elfGateOut_sound _ _ (by simp [elfWantBytes]) ok⟩

/-- The receipt for `elf_gate`. -/
def elf_gate := Receipt.function GateElf.order GateElf.text ElfSoundOut fun _ => elf_observed

/-! ## Component 2: `b3_slice_256` -/

/-- Machine-level soundness consequence for `b3_slice_256`:
    1. All 32 output bytes in `a0` equal `GateBlake3.b3SliceDigest` on `(buf, off, n)`.
    2. Whenever `off + n ≤ buf.length` and `n ≤ 1048576` (up to 1 MiB / 1,024 chunks),
       those 32 bytes equal the official textbook 16-word multi-chunk Merkle-tree
       BLAKE3-256 digest `GateBlake3.blake3_256 ((buf.drop off).take n)`. -/
def B3SoundOut (arm : Bool) (initial final : State) : Prop :=
  b3OutBytes arm initial final =
    GateBlake3.b3SliceDigest (b3InBytes arm initial) (b3Off arm initial) (b3Len arm initial) ∧
  (b3Off arm initial + b3Len arm initial ≤ (b3InBytes arm initial).length →
   b3Len arm initial ≤ 1048576 →
    b3OutBytes arm initial final =
      GateBlake3.blake3_256 (((b3InBytes arm initial).drop (b3Off arm initial)).take (b3Len arm initial)))

theorem b3_observed {arm : Bool} {initial final : State} (post : (GateBlake3.order arm).post GateBlake3.text initial final) : B3SoundOut arm initial final := by
  have out : b3OutBytes arm initial final = GateBlake3.b3SliceDigest (b3InBytes arm initial) (b3Off arm initial) (b3Len arm initial) :=
    Receipt.leaves post (.head _) (by cases arm <;> decide)
      (InLean.Is.of_value fun _ => GateBlake3.f39.said _ _ _ (by cases arm <;> exact cons_ (name_ rfl) (cons_ (name_ rfl) (cons_ (name_ rfl) nil_))))
  exact ⟨out, fun inside most => out.trans (GateBlake3.b3SliceDigest_eq_blake3 _ _ _ inside most)⟩

/-- The receipt for `b3_slice_256`. -/
def b3_slice := Receipt.function GateBlake3.order GateBlake3.text B3SoundOut fun _ => b3_observed

/-! ## Component 3: `b32_verdict` -/

/-- Machine-level soundness consequence for `b32_verdict`:
    1. Both output bytes in `a0` equal `GateB32.verdictLine` on `(elfHdr, dig, want)`.
    2. Whenever `a0` equals `"1\n"` (`[49, 10]`), `elfHdr[0] = 1` and
       `want = GateB32.rfc4648Lower32 dig`. -/
def B32SoundOut (arm : Bool) (initial final : State) : Prop :=
  b32OutBytes arm initial final =
    GateB32.verdictLine (b32HdrBytes arm initial) (b32DigBytes initial) (b32WantBytes arm initial) ∧
  (b32OutBytes arm initial final = [49, 10] →
    (b32HdrBytes arm initial).getD 0 0 = 1 ∧
    b32WantBytes arm initial = GateB32.rfc4648Lower32 (b32DigBytes initial))

theorem b32_observed {arm : Bool} {initial final : State} (post : (GateB32.order arm).post GateB32.text initial final) : B32SoundOut arm initial final := by
  have out : b32OutBytes arm initial final = GateB32.verdictLine (b32HdrBytes arm initial) (b32DigBytes initial) (b32WantBytes arm initial) :=
    Receipt.leaves post (.head _) (by cases arm <;> decide)
      (InLean.Is.of_value fun _ => GateB32.f6.said _ _ _ (by cases arm <;> exact cons_ (name_ rfl) (cons_ (name_ rfl) (cons_ (name_ rfl) nil_))))
  exact ⟨out, fun ok => GateB32.verdictLine_sound _ _ _ (by simp [b32WantBytes]) (out ▸ ok)⟩

/-- The receipt for `b32_verdict`. -/
def b32_verdict := Receipt.function GateB32.order GateB32.text B32SoundOut fun _ => b32_observed

/-! ## End-to-end three-component gate composition theorem -/

/-- Gap-free three-component composition of `elf_gate`, `b3_slice_256`, and `b32_verdict`:
    When Carol runs:
    1. `elf_gate(hdr, elf, want)`,
    2. `b3_slice_256(dig, elf, rdU64 hdr 8, rdU64 hdr 16)`, and
    3. `gate_verdict(verdict, hdr, dig, want)`,
    and observes `verdict = "1\n"` (`[49, 10]`), then:
    1. `want = GateB32.rfc4648Lower32 (GateBlake3.blake3_256 ((elf.drop accordOff).take accordSz))`
       — Carol's chosen 52-character contract ID equals the lowercase RFC 4648 base-32
       encoding of the official multi-chunk Merkle-tree BLAKE3-256 digest of the object's
       unique `.accord` section, and
    2. `GateElf.ValidElf64ETRel elf want accordOff accordSz` — the delivered ELF64 `ET_REL`
       object has zero startup/teardown hooks, zero extra executable sections, zero
       `SHN_UNDEF` symbols, valid in-bounds relocations, a unique `.accord` section at
       `[accordOff .. accordOff + accordSz)`, and a unique global `STT_FUNC` export named
       `"accord_" ++ want`. -/
theorem composed_gate_sound {arm : Bool}
    {elfInit elfFinal b3Init b3Final b32Init b32Final : State}
    (helf : ElfSoundOut arm elfInit elfFinal)
    (hb3 : B3SoundOut arm b3Init b3Final)
    (hb32 : B32SoundOut arm b32Init b32Final)
    (hb3Buf : b3InBytes arm b3Init = elfInBytes arm elfInit)
    (hb3Off : b3Off arm b3Init = GateElf.rdU64 (elfOutBytes arm elfInit elfFinal) 8)
    (hb3Len : b3Len arm b3Init = GateElf.rdU64 (elfOutBytes arm elfInit elfFinal) 16)
    (hhdr : b32HdrBytes arm b32Init = elfOutBytes arm elfInit elfFinal)
    (hdig : b32DigBytes b32Init = b3OutBytes arm b3Init b3Final)
    (hwant : b32WantBytes arm b32Init = elfWantBytes arm elfInit)
    (haccept : b32OutBytes arm b32Init b32Final = [49, 10]) :
    elfWantBytes arm elfInit =
      GateB32.rfc4648Lower32
        (GateBlake3.blake3_256
          (((elfInBytes arm elfInit).drop (GateElf.rdU64 (elfOutBytes arm elfInit elfFinal) 8)).take
            (GateElf.rdU64 (elfOutBytes arm elfInit elfFinal) 16))) ∧
    GateElf.ValidElf64ETRel
      (elfInBytes arm elfInit)
      (elfWantBytes arm elfInit)
      (GateElf.rdU64 (elfOutBytes arm elfInit elfFinal) 8)
      (GateElf.rdU64 (elfOutBytes arm elfInit elfFinal) 16) := by
  have ⟨hflag, hcid⟩ := hb32.2 haccept
  rw [hhdr] at hflag
  rw [hwant, hdig] at hcid
  have hvalid := helf.2 hflag
  have hacc := hvalid.accord_section_bounds
  have hmax : GateElf.rdU64 (elfOutBytes arm elfInit elfFinal) 16 ≤ 1048576 := hacc.2.2.2.2.2.1
  have hbd : GateElf.rdU64 (elfOutBytes arm elfInit elfFinal) 8 +
      GateElf.rdU64 (elfOutBytes arm elfInit elfFinal) 16 ≤ (elfInBytes arm elfInit).length :=
    hacc.2.2.2.2.2.2
  have hb3eq : b3OutBytes arm b3Init b3Final =
      GateBlake3.blake3_256
        (((elfInBytes arm elfInit).drop (GateElf.rdU64 (elfOutBytes arm elfInit elfFinal) 8)).take
          (GateElf.rdU64 (elfOutBytes arm elfInit elfFinal) 16)) := by
    have h := hb3.2 (by rw [hb3Off, hb3Len, hb3Buf]; exact hbd) (by rw [hb3Len]; exact hmax)
    rw [hb3Buf, hb3Off, hb3Len] at h
    exact h
  rw [hb3eq] at hcid
  exact ⟨hcid, hvalid⟩

end Gate

#print axioms GateBlake3.vector_blake3_empty
#print axioms GateBlake3.vector_blake3_abc
#print axioms GateBlake3.vector_blake3_seq65
#print axioms GateBlake3.vector_blake3_zeros1025
#print axioms Gate.composed_gate_sound
receipts Gate.elf_gate, Gate.b3_slice, Gate.b32_verdict
