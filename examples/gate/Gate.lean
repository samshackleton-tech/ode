import Receipt
import ElfGateBridge2
import Blake3Bridge
import B32Bridge

/-!
# What the contracts of the three parts of `gate-check` mean

`elf_gate` finds the contract in an object file and says whether the file is fit to be linked (`GateElf.ValidElf64ETRel`); `b3_slice_256` hashes a part of
a buffer with BLAKE3 (`GateBlake3.blake3_256`, by the text of its specification); `gate_verdict` compares a hash with the 52 letters of an ID
(`GateB32.rfc4648Lower32`). `composed_gate_sound` says what follows when somebody calls all three and the last writes `1`: the object is fit, and the contract
in it is the one with this ID.
-/

namespace Gate
open Ode GateEval

/-! ## The three contracts, on both processors -/

/-- Exact contract of `elf_gate(out dst: [24]vartime u8, elf: []vartime u8, want: [52]vartime u8)`. -/
def elfGateOrder (arm : Bool) : Contract :=
  { arm64 := arm,
    args := [("a0", .out 24), ("a1", .bytes "a1_len"), ("a1_len", .number), ("a2", .bytesConst 52)],
    returns := none,
    bounds := [("a1_len", 8388609)],
    disjoint := [("a0", "a1", 1), ("a0", "a2", 1)],
    ensures := [{ run := "a0", lo := .num 0, hi := .num 24,
                  value := .call "f0" (.cons (.name "a1") (.cons (.name "a2") .nil)) }],
    stack := 2560 }

/-- Exact contract of `b3_slice_256(out dst: [32]vartime u8, buf: []vartime u8, off: vartime u64, n: vartime u64)`. -/
def b3SliceOrder (arm : Bool) : Contract :=
  { arm64 := arm,
    args := [("a0", .out 32), ("a1", .bytes "a1_len"), ("a1_len", .number),
             ("a2", .number), ("a3", .number)],
    returns := none,
    bounds := [("a1_len", 8388609)],
    disjoint := [("a0", "a1", 1)],
    ensures := [{ run := "a0", lo := .num 0, hi := .num 32,
                  value := .call "f0" (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a3") .nil))) }],
    stack := 15360 }

/-- Exact contract of `gate_verdict(out dst: [2]u8, elf_hdr: [24]u8, d: [32]u8, want: [52]vartime u8)`. -/
def b32VerdictOrder (arm : Bool) : Contract :=
  { arm64 := arm,
    args := [("a0", .out 2), ("a1", .bytesConst 24), ("a2", .bytesConst 32), ("a3", .bytesConst 52)],
    returns := none,
    disjoint := [("a0", "a1", 1), ("a0", "a2", 1), ("a0", "a3", 1)],
    hidden := ["a1", "a2"],
    ensures := [{ run := "a0", lo := .num 0, hi := .num 2,
                  value := .call "f0" (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a3") .nil))) }],
    stack := 128 }

/-! ## Machine-state projections for `elf_gate` and `b32_verdict` -/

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

private theorem bytes_inj {l1 l2 : List Nat} (h : Val.bytes l1 = Val.bytes l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => simp [Val.bytes] at h
  | cons x xs ih =>
    cases l2 with
    | nil => simp [Val.bytes] at h
    | cons y ys =>
      simp only [Val.bytes, List.map_cons, Val.list.injEq, List.cons.injEq, Val.int.injEq] at h
      rw [Int.ofNat_inj.mp h.1, ih (l2 := ys) (by simp [Val.bytes, h.2])]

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

theorem elf_observed {arm : Bool} {ds : List Def} {initial final : State}
    (sh : GateElfBridge.ShapeNew ds)
    (post : (elfGateOrder arm).post ds initial final) :
    ElfSoundOut arm initial final := by
  have hens := post.2.2.2.2.2.2.1.1 _ (List.Mem.head _)
  rcases hens with ⟨r, n, a, b, l, hout, hlo, hhi, hval, ha0, hlen, _, hmem⟩
  have hr : r = (if arm then 0 else 7) ∧ n = 24 := by
    cases arm <;> simp [elfGateOrder, Contract.outs, outsIn, Contract.argRegs, argRegsX86, argRegsArm] at hout <;>
      exact ⟨hout.1, hout.2⟩
  have ha : a = 0 := Val.int.inj (hlo.unique (Value.num (by decide)))
  have hb : b = 24 := Val.int.inj (hhi.unique (Value.num (by decide)))
  have hllen : l.length = 24 := by omega
  have ha1 : Value GateElfBridge.expectedDefs ((elfGateOrder arm).envAfter initial final) (.name "a1")
      (.bytes (elfInBytes arm initial)) := by
    apply Value.name; cases arm <;> rfl
  have ha2 : Value GateElfBridge.expectedDefs ((elfGateOrder arm).envAfter initial final) (.name "a2")
      (.bytes (elfWantBytes arm initial)) := by
    apply Value.name; cases arm <;> rfl
  have hwlen : (elfWantBytes arm initial).length = 52 := by simp [elfWantBytes]
  have hval' := GateElfBridge.liftValueNew sh (by decide) (by decide) (by decide) hval
  have hf0 := GateElfBridge.f0_gives (GateElfBridge.checkShape_sound (by decide)) hwlen (.cons ha1 (.cons ha2 .nil))
  have hl_eq : l = GateElf.elfGateOut (elfInBytes arm initial) (elfWantBytes arm initial) :=
    bytes_inj (hval'.unique hf0)
  subst hl_eq
  have hout_eq : elfOutBytes arm initial final =
      GateElf.elfGateOut (elfInBytes arm initial) (elfWantBytes arm initial) := by
    apply List.ext_getElem
    · simp [elfOutBytes, GateElf.elfGateOut]
    · intro k hk1 hk2
      have hk24 : k < 24 := by simp [elfOutBytes] at hk1; exact hk1
      have hmk := hmem k (by omega)
      rw [hr.1, ha] at hmk
      simp only [Int.toNat_zero, Nat.add_zero] at hmk
      simp only [elfOutBytes, List.getElem_map, List.getElem_range]
      exact hmk
  refine ⟨hout_eq, fun h1 => ?_⟩
  rw [hout_eq] at h1 ⊢
  exact GateElf.elfGateOut_sound (elfInBytes arm initial) (elfWantBytes arm initial) hwlen h1

/-- The receipt for `elf_gate`. -/
def elf_gate := Receipt.function elfGateOrder GateElfBridge.checkShapeNew ElfSoundOut fun known _ post => elf_observed (GateElfBridge.checkShapeNew_sound known) post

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

theorem b3_observed {arm : Bool} {ds : List Def} {initial final : State}
    (sh : GateBlake3Bridge.ShapeNew ds)
    (post : (b3SliceOrder arm).post ds initial final) :
    B3SoundOut arm initial final := by
  have hens := post.2.2.2.2.2.2.1.1 _ (List.Mem.head _)
  rcases hens with ⟨r, n, a, b, l, hout, hlo, hhi, hval, ha0, hlen, _, hmem⟩
  have hr : r = (if arm then 0 else 7) ∧ n = 32 := by
    cases arm <;> simp [b3SliceOrder, Contract.outs, outsIn, Contract.argRegs, argRegsX86, argRegsArm] at hout <;>
      exact ⟨hout.1, hout.2⟩
  have ha : a = 0 := Val.int.inj (hlo.unique (Value.num (by decide)))
  have hb : b = 32 := Val.int.inj (hhi.unique (Value.num (by decide)))
  have hllen : l.length = 32 := by omega
  have ha1 : Value GateBlake3Bridge.expectedDefs ((b3SliceOrder arm).envAfter initial final) (.name "a1")
      (.bytes (b3InBytes arm initial)) := by
    apply Value.name; cases arm <;> rfl
  have ha2 : Value GateBlake3Bridge.expectedDefs ((b3SliceOrder arm).envAfter initial final) (.name "a2")
      (.int (b3Off arm initial)) := by
    apply Value.name; cases arm <;> rfl
  have ha3 : Value GateBlake3Bridge.expectedDefs ((b3SliceOrder arm).envAfter initial final) (.name "a3")
      (.int (b3Len arm initial)) := by
    apply Value.name; cases arm <;> rfl
  have hval' := GateBlake3Bridge.liftValueNew sh (by decide) (by decide) (by decide) hval
  have hf0 := GateBlake3Bridge.f0_gives (GateBlake3Bridge.checkShape_sound (by decide))
    (b3InBytes arm initial) (b3Off arm initial) (b3Len arm initial)
    (.cons ha1 (.cons ha2 (.cons ha3 .nil)))
  have hl_eq : l = GateBlake3.b3SliceDigest (b3InBytes arm initial) (b3Off arm initial) (b3Len arm initial) :=
    bytes_inj (hval'.unique hf0)
  subst hl_eq
  have hout_eq : b3OutBytes arm initial final =
      GateBlake3.b3SliceDigest (b3InBytes arm initial) (b3Off arm initial) (b3Len arm initial) := by
    apply List.ext_getElem
    · rw [GateBlake3.b3SliceDigest_length]; simp [b3OutBytes]
    · intro k hk1 _
      have hk32 : k < 32 := by simp [b3OutBytes] at hk1; exact hk1
      have hmk := hmem k (by omega)
      rw [hr.1, ha] at hmk
      simp only [Int.toNat_zero, Nat.add_zero] at hmk
      simp only [b3OutBytes, List.getElem_map, List.getElem_range]
      exact hmk
  refine ⟨hout_eq, fun hbd hmax => ?_⟩
  rw [hout_eq]
  exact GateBlake3.b3SliceDigest_eq_blake3 _ _ _ hbd hmax

/-- The receipt for `b3_slice_256`. -/
def b3_slice := Receipt.function b3SliceOrder GateBlake3Bridge.checkShapeNew B3SoundOut fun known _ post => b3_observed (GateBlake3Bridge.checkShapeNew_sound known) post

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

theorem b32_observed {arm : Bool} {ds : List Def} {initial final : State}
    (sh : GateB32Bridge.ShapeNew ds)
    (post : (b32VerdictOrder arm).post ds initial final) :
    B32SoundOut arm initial final := by
  have hens := post.2.2.2.2.2.2.1.1 _ (List.Mem.head _)
  rcases hens with ⟨r, n, a, b, l, hout, hlo, hhi, hval, ha0, hlen, _, hmem⟩
  have hr : r = (if arm then 0 else 7) ∧ n = 2 := by
    cases arm <;> simp [b32VerdictOrder, Contract.outs, outsIn, Contract.argRegs, argRegsX86, argRegsArm] at hout <;>
      exact ⟨hout.1, hout.2⟩
  have ha : a = 0 := Val.int.inj (hlo.unique (Value.num (by decide)))
  have hb : b = 2 := Val.int.inj (hhi.unique (Value.num (by decide)))
  have hllen : l.length = 2 := by omega
  have ha1 : Value GateB32Bridge.expectedDefs ((b32VerdictOrder arm).envAfter initial final) (.name "a1")
      (.bytes (b32HdrBytes arm initial)) := by
    apply Value.name; cases arm <;> rfl
  have ha2 : Value GateB32Bridge.expectedDefs ((b32VerdictOrder arm).envAfter initial final) (.name "a2")
      (.bytes (b32DigBytes initial)) := by
    apply Value.name; cases arm <;> rfl
  have ha3 : Value GateB32Bridge.expectedDefs ((b32VerdictOrder arm).envAfter initial final) (.name "a3")
      (.bytes (b32WantBytes arm initial)) := by
    apply Value.name; cases arm <;> rfl
  have helen : (b32HdrBytes arm initial).length = 24 := by simp [b32HdrBytes]
  have hdlen : (b32DigBytes initial).length = 32 := by simp [b32DigBytes]
  have hwlen : (b32WantBytes arm initial).length = 52 := by simp [b32WantBytes]
  have hval' := GateB32Bridge.liftValueNew sh (by decide) (by decide) (by decide) hval
  have hf0 := GateB32Bridge.f0_gives (GateB32Bridge.checkShape_sound (by decide)) helen hdlen hwlen ha1 ha2 ha3
  have hl_eq : l = GateB32.verdictLine (b32HdrBytes arm initial) (b32DigBytes initial) (b32WantBytes arm initial) :=
    bytes_inj (hval'.unique hf0)
  subst hl_eq
  have hout_eq : b32OutBytes arm initial final =
      GateB32.verdictLine (b32HdrBytes arm initial) (b32DigBytes initial) (b32WantBytes arm initial) := by
    apply List.ext_getElem
    · simp [b32OutBytes, GateB32.verdictLine]
    · intro k hk1 hk2
      have hk2' : k < 2 := by simp [b32OutBytes] at hk1; exact hk1
      have hmk := hmem k (by omega)
      rw [hr.1, ha] at hmk
      simp only [Int.toNat_zero, Nat.add_zero] at hmk
      simp only [b32OutBytes, List.getElem_map, List.getElem_range]
      exact hmk
  refine ⟨hout_eq, fun h1 => ?_⟩
  rw [hout_eq] at h1
  exact GateB32.verdictLine_sound _ _ _ hwlen h1

/-- The receipt for `b32_verdict`. -/
def b32_verdict := Receipt.function b32VerdictOrder GateB32Bridge.checkShapeNew B32SoundOut fun known _ post => b32_observed (GateB32Bridge.checkShapeNew_sound known) post

/-! ## End-to-end three-component gate composition theorem -/

/-- Gap-free three-component composition of `elf_gate`, `b3_slice_256`, and `b32_verdict`:
    When Carol runs:
    1. `elf_gate(hdr, elf, want)`,
    2. `b3_slice_256(dig, elf, rdU64 hdr 8, rdU64 hdr 16)`, and
    3. `gate_verdict(verdict, hdr, dig, want)`,
    and observes `verdict = "1\n"` (`[49, 10]`), then:
    1. `want = GateB32.rfc4648Lower32 (GateBlake3.blake3_256 ((elf.drop oclOff).take oclSz))`
       — Carol's chosen 52-character contract ID equals the lowercase RFC 4648 base-32
       encoding of the official multi-chunk Merkle-tree BLAKE3-256 digest of the object's
       unique `.accord` section, and
    2. `GateElf.ValidElf64ETRel elf want oclOff oclSz` — the delivered ELF64 `ET_REL`
       object has zero startup/teardown hooks, zero extra executable sections, zero
       `SHN_UNDEF` symbols, valid in-bounds relocations, a unique `.accord` section at
       `[oclOff .. oclOff + oclSz)`, and a unique global `STT_FUNC` export named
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
  have hocl := hvalid.ocl_section_bounds
  have hmax : GateElf.rdU64 (elfOutBytes arm elfInit elfFinal) 16 ≤ 1048576 := hocl.2.2.2.2.2.1
  have hbd : GateElf.rdU64 (elfOutBytes arm elfInit elfFinal) 8 +
      GateElf.rdU64 (elfOutBytes arm elfInit elfFinal) 16 ≤ (elfInBytes arm elfInit).length :=
    hocl.2.2.2.2.2.2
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
