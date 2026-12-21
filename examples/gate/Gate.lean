import ElfGateBridge2
import Blake3Bridge
import B32Bridge

/-!
# Recipient receipt for Carol's proof-carrying ELF64 `ET_REL` delivery gate

Connects all three `needs=none` cross-ISA components end to end:
1. `elf_gate.ode` (`2cozvwl4kcg7dbadukz2ag3z2ldhyocmihxzxs2mkycyrb2pafpa`):
   39 canonical contract equations (`GateElfBridge.Shape`, `GateElfBridge.f0_gives`)
   and declarative ELF64 `ET_REL` validity (`GateElf.elfGateOut_sound` ->
   `GateElf.ValidElf64ETRel`),
2. `b3_slice.ode` (`4mnmvxteiy2neocnga5tor366bido5x2k4brifgfz566wyscqjkq`):
   40 canonical contract equations (`GateBlake3Bridge.Shape`, `GateBlake3Bridge.f0_gives`),
   equivalence between byte-level `compressBytes` and textbook 16-word BLAKE3
   (`GateBlake3.compressBytes_eq_compressW`), depth-free multi-chunk Merkle-tree
   BLAKE3-256 soundness (`GateBlake3.b3SliceDigest_eq_blake3`, up to 1 MiB / 1,024 chunks),
   and four kernel-checked official BLAKE3-256 test vectors (0 B, 3 B, 65 B 2-block chunk,
   and 1,025 B 2-chunk Merkle parent merge),
3. `b32_verdict.ode` (`kijqa4vqvephux4k6ajxyu5n63aap6tq7az35r47tfxopoowyfzq`):
   7 canonical contract equations (`GateB32Bridge.Shape`, `GateB32Bridge.f0_gives`),
   trace-independence clauses (`hidden a1`, `hidden a2`), and RFC 4648 base-32
   verdict soundness (`GateB32.verdictLine_sound`),
4. Whole-program machine-code verification (`Ode.verify_all_sound`) for both
   x86-64 and AArch64, and
5. Gap-free three-component composition (`composed_gate_sound`): when
   `elf_gate(hdr, elf, want)`, `b3_slice_256(dig, elf, rdU64 hdr 8, rdU64 hdr 16)`,
   and `gate_verdict(verdict, hdr, dig, want)` produce `verdict = "1\n"`, the
   delivered bytes satisfy `GateElf.ValidElf64ETRel` and
   `want = GateB32.rfc4648Lower32 (GateBlake3.blake3_256 ((elf.drop oclOff).take oclSz))`.

Running this file checks a manifest of decoded `(task, symbol, statement, proof)` tuples
without calling any compiler, prover, or executing the submitted machine code.
-/

namespace Gate
open Ode GateEval

deriving instance DecidableEq for Ode.Kind
deriving instance DecidableEq for Ode.Ensure
deriving instance DecidableEq for Ode.EnsureW
deriving instance DecidableEq for Ode.StackBits
deriving instance DecidableEq for Ode.ValArraySpec
deriving instance DecidableEq for Ode.Contract

/-! ## Exact contract definitions for both cross-ISA components -/

def elfGateCid : String := "qmbgpheqe6sshwibfxj4farrot4jqomljy5mcx576cexdedlngkq"
def elfGateSym : String := "accord_" ++ elfGateCid

/-- Exact contract of `elf_gate(out: &out [trace u8; 24], elf: &[trace u8], want: &[trace u8; 52])`. -/
def elfGateOrder (arm : Bool) : Contract :=
  { arm64 := arm,
    args := [("a0", .out 24), ("a1", .bytes "a1_len"), ("a1_len", .number), ("a2", .bytesConst 52)],
    returns := none,
    bounds := [("a1_len", 8388609)],
    disjoint := [("a0", "a1", 1), ("a0", "a2", 1)],
    ensures := [{ run := "a0", lo := .num 0, hi := .num 24,
                  value := .call "f0" (.cons (.name "a1") (.cons (.name "a2") .nil)) }],
    stack := 2560 }

def b3SliceCid : String := "iq3on2f6m57sndi7xpxcqxodgthy2embtmy73zbvsn4mesjbsina"
def b3SliceSym : String := "accord_" ++ b3SliceCid

/-- Exact contract of `b3_slice_256(out: &out [trace u8; 32], buf: &[trace u8], off: trace u64, n: trace u64)`. -/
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

def b32VerdictCid : String := "2cn2ahxt2umugty2jffz6p7bcpa6e3gl2urssf5zy6fqz7qylmca"
def b32VerdictSym : String := "accord_" ++ b32VerdictCid

/-- Exact contract of `gate_verdict(out: &out [u8; 2], elf_hdr: &[u8; 24], d: &[u8; 32], want: &[trace u8; 52])`. -/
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

/-! ## Component 1: `elf_gate` machine-code soundness & receipt -/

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
  have hpre : (elfGateOrder arm).preVals ds initial := by
    intro x r l ch el hm
    cases arm <;> simp [elfGateOrder, Contract.valArrays, valArraysIn, Contract.argRegs, argRegsX86, argRegsArm] at hm
  have hens := (post.2.2.2.2.2.2.1 hpre).1 _ (List.Mem.head _)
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

/-- Whole-program machine-code guarantee for `elf_gate`. -/
def ElfMeaning (job : Job) (name : String) (arm : Bool) : Prop :=
  ∀ world, Linked world job.fns → ∃ pr, findProgram world name = some pr ∧
    ∀ initial, Loaded job.pieces initial → (elfGateOrder arm).clear world job.pieces initial →
      (elfGateOrder arm).pre pr initial →
      RunsPlain world ((elfGateOrder arm).perm job.pieces initial) pr (fun final =>
        (elfGateOrder arm).post job.defs initial final ∧ ElfSoundOut arm initial final) initial

theorem elf_certify {job : Job} {f : Fn} {name : String} {arm : Bool}
    (sh : GateElfBridge.ShapeNew job.defs)
    (last : job.fns.getLast? = some f)
    (symbol : f.name = name)
    (contract : f.contract = elfGateOrder arm)
    (proof : verdictAll job.pieces job.defs job.fns = none) :
    ElfMeaning job name arm := by
  intro world link
  obtain ⟨pr, found, meets⟩ := verify_all_sound world _ _ _ link proof f (List.mem_of_getLast? last)
  rw [symbol] at found
  rw [contract] at meets
  refine ⟨pr, found, ?_⟩
  intro initial loaded clear pre
  exact runsPlain_mono (fun _ post => ⟨post, elf_observed sh post⟩) (meets initial loaded clear pre)

def elf_receive (job : Job) (name : String) (arm : Bool) :
    Except String (PLift (ElfMeaning job name arm)) := do
  job.checkSections none
  match last : job.fns.getLast? with
  | none => throw "no entry"
  | some f =>
    if hsh : GateElfBridge.checkShapeNew job.defs = true then
      if header : f.name = name ∧ f.contract = elfGateOrder arm then
        if proof : verdictAll job.pieces job.defs job.fns = none then
          return ⟨elf_certify (GateElfBridge.checkShapeNew_sound hsh) last header.1 header.2 proof⟩
        else throw "proof"
      else throw "contract"
    else throw "equations"

/-! ## Component 2: `b3_slice_256` machine-code soundness & receipt -/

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
  have hpre : (b3SliceOrder arm).preVals ds initial := by
    intro x r l ch el hm
    cases arm <;> simp [b3SliceOrder, Contract.valArrays, valArraysIn, Contract.argRegs, argRegsX86, argRegsArm] at hm
  have hens := (post.2.2.2.2.2.2.1 hpre).1 _ (List.Mem.head _)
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

/-- Whole-program machine-code guarantee for `b3_slice_256`. -/
def B3Meaning (job : Job) (name : String) (arm : Bool) : Prop :=
  ∀ world, Linked world job.fns → ∃ pr, findProgram world name = some pr ∧
    ∀ initial, Loaded job.pieces initial → (b3SliceOrder arm).clear world job.pieces initial →
      (b3SliceOrder arm).pre pr initial →
      RunsPlain world ((b3SliceOrder arm).perm job.pieces initial) pr (fun final =>
        (b3SliceOrder arm).post job.defs initial final ∧ B3SoundOut arm initial final) initial

theorem b3_certify {job : Job} {f : Fn} {name : String} {arm : Bool}
    (sh : GateBlake3Bridge.ShapeNew job.defs)
    (last : job.fns.getLast? = some f)
    (symbol : f.name = name)
    (contract : f.contract = b3SliceOrder arm)
    (proof : verdictAll job.pieces job.defs job.fns = none) :
    B3Meaning job name arm := by
  intro world link
  obtain ⟨pr, found, meets⟩ := verify_all_sound world _ _ _ link proof f (List.mem_of_getLast? last)
  rw [symbol] at found
  rw [contract] at meets
  refine ⟨pr, found, ?_⟩
  intro initial loaded clear pre
  exact runsPlain_mono (fun _ post => ⟨post, b3_observed sh post⟩) (meets initial loaded clear pre)

def b3_receive (job : Job) (name : String) (arm : Bool) :
    Except String (PLift (B3Meaning job name arm)) := do
  job.checkSections none
  match last : job.fns.getLast? with
  | none => throw "no entry"
  | some f =>
    if hsh : GateBlake3Bridge.checkShapeNew job.defs = true then
      if header : f.name = name ∧ f.contract = b3SliceOrder arm then
        if proof : verdictAll job.pieces job.defs job.fns = none then
          return ⟨b3_certify (GateBlake3Bridge.checkShapeNew_sound hsh) last header.1 header.2 proof⟩
        else throw "proof"
      else throw "contract"
    else throw "equations"

/-! ## Component 3: `b32_verdict` machine-code soundness & receipt -/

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
  have hpre : (b32VerdictOrder arm).preVals ds initial := by
    intro x r l ch el hm
    cases arm <;> simp [b32VerdictOrder, Contract.valArrays, valArraysIn, Contract.argRegs, argRegsX86, argRegsArm] at hm
  have hens := (post.2.2.2.2.2.2.1 hpre).1 _ (List.Mem.head _)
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

/-- Whole-program machine-code guarantee for `b32_verdict`. -/
def B32Meaning (job : Job) (name : String) (arm : Bool) : Prop :=
  ∀ world, Linked world job.fns → ∃ pr, findProgram world name = some pr ∧
    ∀ initial, Loaded job.pieces initial → (b32VerdictOrder arm).clear world job.pieces initial →
      (b32VerdictOrder arm).pre pr initial →
      RunsPlain world ((b32VerdictOrder arm).perm job.pieces initial) pr (fun final =>
        (b32VerdictOrder arm).post job.defs initial final ∧ B32SoundOut arm initial final) initial

theorem b32_certify {job : Job} {f : Fn} {name : String} {arm : Bool}
    (sh : GateB32Bridge.ShapeNew job.defs)
    (last : job.fns.getLast? = some f)
    (symbol : f.name = name)
    (contract : f.contract = b32VerdictOrder arm)
    (proof : verdictAll job.pieces job.defs job.fns = none) :
    B32Meaning job name arm := by
  intro world link
  obtain ⟨pr, found, meets⟩ := verify_all_sound world _ _ _ link proof f (List.mem_of_getLast? last)
  rw [symbol] at found
  rw [contract] at meets
  refine ⟨pr, found, ?_⟩
  intro initial loaded clear pre
  exact runsPlain_mono (fun _ post => ⟨post, b32_observed sh post⟩) (meets initial loaded clear pre)

def b32_receive (job : Job) (name : String) (arm : Bool) :
    Except String (PLift (B32Meaning job name arm)) := do
  job.checkSections none
  match last : job.fns.getLast? with
  | none => throw "no entry"
  | some f =>
    if hsh : GateB32Bridge.checkShapeNew job.defs = true then
      if header : f.name = name ∧ f.contract = b32VerdictOrder arm then
        if proof : verdictAll job.pieces job.defs job.fns = none then
          return ⟨b32_certify (GateB32Bridge.checkShapeNew_sound hsh) last header.1 header.2 proof⟩
        else throw "proof"
      else throw "contract"
    else throw "equations"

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

/-- Recipient CLI: checks a manifest of `TASK\tSYMBOL\tSTATEMENT\tPROOF` lines,
    where `TASK` is `elf_gate`, `b3_slice`, or `b32_verdict`. -/
def main (args : List String) : IO UInt32 := do
  let [table, arch, manifest] := args | return 2
  unless ["x86_64", "arm64"].contains arch do return 2
  let arm := arch == "arm64"
  let tab ← IO.ofExcept (Ode.readTable (← IO.FS.readFile table))
  let entries ← IO.FS.lines manifest
  if entries.isEmpty then return 2
  let mut ok := true
  for row in entries do
    let [task, name, statement, proof] := row.splitOn "\t" | return 2
    let job0 ← IO.ofExcept (← Job.readFile tab false {} statement)
    if task == "elf_gate" then
      if !(GateElfBridge.checkShapeNew job0.defs) then
        ok := false
        IO.println "different equations"
      else
        match job0.fns.getLast? with
        | none =>
          ok := false
          IO.println "different no entry"
        | some f =>
          if !(decide (f.name = name ∧ f.contract = Gate.elfGateOrder arm)) then
            ok := false
            IO.println "different contract"
          else
            let job ← IO.ofExcept (← Job.readPair tab statement proof)
            match Gate.elf_receive job name arm with
            | .ok _ => IO.println s!"{task} matches"
            | .error reason =>
              ok := false
              IO.println s!"different {reason}"
    else if task == "b3_slice" then
      if !(GateBlake3Bridge.checkShapeNew job0.defs) then
        ok := false
        IO.println "different equations"
      else
        match job0.fns.getLast? with
        | none =>
          ok := false
          IO.println "different no entry"
        | some f =>
          if !(decide (f.name = name ∧ f.contract = Gate.b3SliceOrder arm)) then
            ok := false
            IO.println "different contract"
          else
            let job ← IO.ofExcept (← Job.readPair tab statement proof)
            match Gate.b3_receive job name arm with
            | .ok _ => IO.println s!"{task} matches"
            | .error reason =>
              ok := false
              IO.println s!"different {reason}"
    else if task == "b32_verdict" then
      if !(GateB32Bridge.checkShapeNew job0.defs) then
        ok := false
        IO.println "different equations"
      else
        match job0.fns.getLast? with
        | none =>
          ok := false
          IO.println "different no entry"
        | some f =>
          if !(decide (f.name = name ∧ f.contract = Gate.b32VerdictOrder arm)) then
            ok := false
            IO.println "different contract"
          else
            let job ← IO.ofExcept (← Job.readPair tab statement proof)
            match Gate.b32_receive job name arm with
            | .ok _ => IO.println s!"{task} matches"
            | .error reason =>
              ok := false
              IO.println s!"different {reason}"
    else
      return 2
  return if ok then 0 else 1

#print axioms GateB32.vector_blake3_empty
#print axioms GateB32.vector_blake3_abc
#print axioms GateB32.verdictLine_sound
#print axioms GateB32Bridge.f0_gives
#print axioms GateBlake3.vector_blake3_empty
#print axioms GateBlake3.vector_blake3_abc
#print axioms GateBlake3.vector_blake3_seq65
#print axioms GateBlake3.vector_blake3_zeros1025
#print axioms GateBlake3.compressBytes_eq_compressW
#print axioms GateBlake3.b3SliceDigest_eq_blake3
#print axioms GateBlake3Bridge.f0_gives
#print axioms GateElf.elfGateOut_sound
#print axioms GateElfBridge.f0_gives
#print axioms Gate.elf_observed
#print axioms Gate.elf_certify
#print axioms Gate.elf_receive
#print axioms Gate.b3_observed
#print axioms Gate.b3_certify
#print axioms Gate.b3_receive
#print axioms Gate.b32_observed
#print axioms Gate.b32_certify
#print axioms Gate.b32_receive
#print axioms Gate.composed_gate_sound
