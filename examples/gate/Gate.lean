import ElfGateBridge2
import B32Bridge

/-!
# Recipient receipt for Carol's proof-carrying ELF64 `ET_REL` delivery gate

Connects:
1. The 39 canonical contract equations (`GateElfBridge.Shape`, `GateElfBridge.f0_gives`)
   of `elf_gate.ode` (`tcktw2vmviwdeej3uowl4kcqj6mdloikk3yjadugnezyycmjrymq`),
2. The declarative ELF64 `ET_REL` soundness theorem (`GateElf.elfGateOut_sound`,
   establishing `GateElf.ValidElf64ETRel`),
3. The 7 canonical contract equations (`GateB32Bridge.Shape`, `GateB32Bridge.f0_gives`)
   of `b32_verdict.ode` (`kijqa4vqvephux4k6ajxyu5n63aap6tq7az35r47tfxopoowyfzq`),
4. The RFC 4648 base-32 verdict soundness theorem (`GateB32.verdictLine_sound`,
   with kernel-checked BLAKE3 `""` and `"abc"` test vectors),
5. Whole-program machine-code verification (`Ode.verify_all_sound`) for both
   x86-64 and AArch64, and
6. End-to-end composition (`composed_gate_sound`): when `elf_gate` writes `hdr`
   and `gate_verdict(hdr, dig, want)` writes `"1\n"`, the delivered bytes form a
   valid ELF64 `ET_REL` object whose unique global export is `"ode_" ++ rfc4648Lower32 dig`
   and whose unique `.ode.ocl` section lies at `[rdU64 hdr 8 .. rdU64 hdr 8 + rdU64 hdr 16)`.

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

def elfGateCid : String := "tcktw2vmviwdeej3uowl4kcqj6mdloikk3yjadugnezyycmjrymq"
def elfGateSym : String := "ode_" ++ elfGateCid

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

def b32VerdictCid : String := "kijqa4vqvephux4k6ajxyu5n63aap6tq7az35r47tfxopoowyfzq"
def b32VerdictSym : String := "ode_" ++ b32VerdictCid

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
       for contract ID `want`, with its unique `.ode.ocl` section located at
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
    (sh : GateElfBridge.Shape ds)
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
  have ha1 : Value ds ((elfGateOrder arm).envAfter initial final) (.name "a1")
      (.bytes (elfInBytes arm initial)) := by
    apply Value.name; cases arm <;> rfl
  have ha2 : Value ds ((elfGateOrder arm).envAfter initial final) (.name "a2")
      (.bytes (elfWantBytes arm initial)) := by
    apply Value.name; cases arm <;> rfl
  have hwlen : (elfWantBytes arm initial).length = 52 := by simp [elfWantBytes]
  have hf0 := GateElfBridge.f0_gives sh hwlen (.cons ha1 (.cons ha2 .nil))
  have hl_eq : l = GateElf.elfGateOut (elfInBytes arm initial) (elfWantBytes arm initial) :=
    bytes_inj (hval.unique hf0)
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
    (sh : GateElfBridge.Shape job.defs)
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
    if hsh : GateElfBridge.checkShape job.defs = true then
      if header : f.name = name ∧ f.contract = elfGateOrder arm then
        if proof : verdictAll job.pieces job.defs job.fns = none then
          return ⟨elf_certify (GateElfBridge.checkShape_sound hsh) last header.1 header.2 proof⟩
        else throw "proof"
      else throw "contract"
    else throw "equations"

/-! ## Component 2: `b32_verdict` machine-code soundness & receipt -/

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
    (sh : GateB32Bridge.Shape ds)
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
  have ha1 : Value ds ((b32VerdictOrder arm).envAfter initial final) (.name "a1")
      (.bytes (b32HdrBytes arm initial)) := by
    apply Value.name; cases arm <;> rfl
  have ha2 : Value ds ((b32VerdictOrder arm).envAfter initial final) (.name "a2")
      (.bytes (b32DigBytes initial)) := by
    apply Value.name; cases arm <;> rfl
  have ha3 : Value ds ((b32VerdictOrder arm).envAfter initial final) (.name "a3")
      (.bytes (b32WantBytes arm initial)) := by
    apply Value.name; cases arm <;> rfl
  have helen : (b32HdrBytes arm initial).length = 24 := by simp [b32HdrBytes]
  have hdlen : (b32DigBytes initial).length = 32 := by simp [b32DigBytes]
  have hwlen : (b32WantBytes arm initial).length = 52 := by simp [b32WantBytes]
  have hf0 := GateB32Bridge.f0_gives sh helen hdlen hwlen ha1 ha2 ha3
  have hl_eq : l = GateB32.verdictLine (b32HdrBytes arm initial) (b32DigBytes initial) (b32WantBytes arm initial) :=
    bytes_inj (hval.unique hf0)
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
    (sh : GateB32Bridge.Shape job.defs)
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
    if hsh : GateB32Bridge.checkShape job.defs = true then
      if header : f.name = name ∧ f.contract = b32VerdictOrder arm then
        if proof : verdictAll job.pieces job.defs job.fns = none then
          return ⟨b32_certify (GateB32Bridge.checkShape_sound hsh) last header.1 header.2 proof⟩
        else throw "proof"
      else throw "contract"
    else throw "equations"

/-! ## End-to-end gate composition theorem -/

/-- Composing `elf_gate` and `b32_verdict`:
    When `elf_gate` writes `hdr` on `(elf, want)` and `gate_verdict(hdr, dig, want)` writes
    `"1\n"` (`[49, 10]`), then:
    1. `want = GateB32.rfc4648Lower32 dig`, and
    2. `GateElf.ValidElf64ETRel elf (GateB32.rfc4648Lower32 dig) (rdU64 hdr 8) (rdU64 hdr 16)` —
       the delivered ELF64 `ET_REL` object has zero startup/teardown hooks, zero extra
       executable sections, zero `SHN_UNDEF` symbols, valid in-bounds relocations, a unique
       `.ode.ocl` section at `[rdU64 hdr 8 .. rdU64 hdr 8 + rdU64 hdr 16)`, and a unique
       global `STT_FUNC` export named `"ode_" ++ rfc4648Lower32 dig`. -/
theorem composed_gate_sound {arm : Bool}
    {elfInit elfFinal b32Init b32Final : State}
    (helf : ElfSoundOut arm elfInit elfFinal)
    (hb32 : B32SoundOut arm b32Init b32Final)
    (hhdr : b32HdrBytes arm b32Init = elfOutBytes arm elfInit elfFinal)
    (hwant : b32WantBytes arm b32Init = elfWantBytes arm elfInit)
    (haccept : b32OutBytes arm b32Init b32Final = [49, 10]) :
    elfWantBytes arm elfInit = GateB32.rfc4648Lower32 (b32DigBytes b32Init) ∧
    GateElf.ValidElf64ETRel
      (elfInBytes arm elfInit)
      (GateB32.rfc4648Lower32 (b32DigBytes b32Init))
      (GateElf.rdU64 (elfOutBytes arm elfInit elfFinal) 8)
      (GateElf.rdU64 (elfOutBytes arm elfInit elfFinal) 16) := by
  have ⟨hflag, hcid⟩ := hb32.2 haccept
  rw [hhdr] at hflag
  rw [hwant] at hcid
  have hvalid := helf.2 hflag
  rw [hcid] at hvalid
  exact ⟨hcid, hvalid⟩

end Gate

/-- Recipient CLI: checks a manifest of `TASK\tSYMBOL\tSTATEMENT\tPROOF` lines,
    where `TASK` is `elf_gate` or `b32_verdict`. -/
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
      if !(GateElfBridge.checkShape job0.defs) then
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
    else if task == "b32_verdict" then
      if !(GateB32Bridge.checkShape job0.defs) then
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
#print axioms GateElf.elfGateOut_sound
#print axioms GateElfBridge.f0_gives
#print axioms Gate.elf_observed
#print axioms Gate.elf_certify
#print axioms Gate.elf_receive
#print axioms Gate.b32_observed
#print axioms Gate.b32_certify
#print axioms Gate.b32_receive
#print axioms Gate.composed_gate_sound
