import ElfModel
import Blake3Model
import B32Model
import PathFarkasModel
import CfgModel

/-!
# End-to-End 5-Layer ELF64 & Independent Bob-Before-Alice Composition Soundness (`ElfCarolModel`)

Composes the five verified Lean 4 models behind `examples/verifier/core/elf_carol_verify.ode`
using only Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`):

1. `elfGateCid_sound`: bridges `GateElf.elfGateOut`, `GateBlake3.b3SliceDigest`, and
   `GateB32.verdictLine` into `GateElf.ValidElf64ETRel` plus exact cryptographic
   `want = rfc4648Lower32 (blake3_256 ((elf.drop oclOff).take oclSz))`.
2. `elfCarol_sound`: full 5-layer byte-to-verdict soundness for a standalone ELF64
   `ET_REL` object (`EM_X86_64` or `EM_AARCH64`), proving ELF structural validity,
   BLAKE3-256 contract-ID binding, total termination, exact return-value postcondition,
   and two-run constant-time branch-trace noninterference.
3. `bob_alice_compose_sound`: independent Bob-before-Alice composition theorem. Bob proves
   his caller against ONLY Alice's 52-char Accord contract ID `calleeCid` and contract
   function `specFn` before Alice delivers machine code; Alice independently proves her
   ELF64 object for `calleeCid`; Carol checks both proofs and the link binding
   `relocTarget = GateElf.odePrefix ++ calleeCid`; the actual linked two-object machine
   execution (`LinkedRunsTo`) terminates, returns Bob's postcondition `wantBob`, and
   satisfies two-run cross-function trace noninterference.
-/

namespace ElfCarolModel
open GateElf GateBlake3 GateB32 PathFarkasModel CfgModel

/-- Layer 1 + Layer 2 combined byte-to-digest soundness:
    when `verdictLine (elfGateOut elf want) (b3SliceDigest elf oclOff oclSz) want = "1\n"`,
    the ELF64 `ET_REL` object is structurally valid for `want` AND its `.accord` section
    hashes under official BLAKE3-256 + RFC 4648 lowercase base-32 to `want`. -/
theorem elfGateCid_sound (elf want : List Nat) (hw : want.length = 52)
    (hverdict :
      let hdr := elfGateOut elf want
      let oclOff := GateElf.rdU64 hdr 8
      let oclSz := GateElf.rdU64 hdr 16
      verdictLine hdr (b3SliceDigest elf oclOff oclSz) want = [49, 10]) :
    let hdr := elfGateOut elf want
    let oclOff := GateElf.rdU64 hdr 8
    let oclSz := GateElf.rdU64 hdr 16
    ValidElf64ETRel elf want oclOff oclSz ∧
    want = rfc4648Lower32 (blake3_256 ((elf.drop oclOff).take oclSz)) := by
  dsimp only at hverdict ⊢
  obtain ⟨hhdr1, hcid⟩ := verdictLine_sound _ _ want hw hverdict
  have hvalid : ValidElf64ETRel elf want (GateElf.rdU64 (elfGateOut elf want) 8)
      (GateElf.rdU64 (elfGateOut elf want) 16) :=
    elfGateOut_sound elf want hw hhdr1
  have hob := hvalid.ocl_section_bounds
  dsimp only at hob
  have hmax : GateElf.rdU64 (elfGateOut elf want) 16 ≤ 1048576 := hob.2.2.2.2.2.1
  have hlen : GateElf.rdU64 (elfGateOut elf want) 8 +
      GateElf.rdU64 (elfGateOut elf want) 16 ≤ elf.length := hob.2.2.2.2.2.2
  have hb3 := b3SliceDigest_eq_blake3 elf
      (GateElf.rdU64 (elfGateOut elf want) 8)
      (GateElf.rdU64 (elfGateOut elf want) 16) hlen hmax
  rw [hb3] at hcid
  exact ⟨hvalid, hcid⟩

/-- Full 5-layer verification witness for a standalone ELF64 `ET_REL` object against Carol's
    chosen 52-char Accord contract ID `want` and evaluated return value `wantVal`. -/
structure ElfCarolVerified (elf want : List Nat) (wantVal textLen : Nat) (prog : Prog)
    (entryPc : Nat) (entrySym : SymAbs) : Prop where
  wantLen : want.length = 52
  gateAndCidOk :
    let hdr := elfGateOut elf want
    let oclOff := GateElf.rdU64 hdr 8
    let oclSz := GateElf.rdU64 hdr 16
    verdictLine hdr (b3SliceDigest elf oclOff oclSz) want = [49, 10]
  decodeCovers : ∀ pc, pc < textLen → (prog pc).isSome = true
  cfgOk : CfgProof prog wantVal entryPc entrySym

/-- Key Theorem 1: End-to-end 5-layer ELF64 soundness — Carol's verdict implies valid ELF64
    `ET_REL`, exact BLAKE3-256 + RFC 4648 base-32 contract-ID binding, total termination,
    exact return value `wantVal`, and two-run constant-time branch-trace noninterference. -/
theorem elfCarol_sound {elf want : List Nat} {wantVal textLen : Nat} {prog : Prog}
    {entryPc : Nat} {entrySym : SymAbs}
    (hv : ElfCarolVerified elf want wantVal textLen prog entryPc entrySym) :
    (let hdr := elfGateOut elf want
     let oclOff := GateElf.rdU64 hdr 8
     let oclSz := GateElf.rdU64 hdr 16
     ValidElf64ETRel elf want oclOff oclSz ∧
     want = rfc4648Lower32 (blake3_256 ((elf.drop oclOff).take oclSz))) ∧
    (∀ v1 v2 c1 c2,
      c1.pc = entryPc → Refines v1 entrySym c1 → Refines v2 entrySym c2 →
      CleanAgree entrySym c1 c2 →
      ∃ c1' c2', RunsTo prog c1 c1' ∧ RunsTo prog c2 c2' ∧
        c1'.trace = c2'.trace ∧ c1'.regs 0 = wantVal ∧ c2'.regs 0 = wantVal) :=
  ⟨elfGateCid_sound elf want hv.wantLen hv.gateAndCidOk,
   cfgProof_trace_noninterference hv.cfgOk⟩

/-! ## Independent Bob-Before-Alice Composition Soundness -/

/-- Caller-side instruction: either any standard `CInstr` or a call to Alice's linked symbol. -/
inductive BobInstr where
  | plain (i : CInstr)
  | callCallee

abbrev BobProg := Nat → Option BobInstr

/-- Concrete two-object linked execution: at `.callCallee`, execution invokes Alice's
    concrete machine `progAlice` starting at PC 0 (carrying Bob's registers and branch trace),
    runs Alice to Alice's `RET` (`RunsTo progAlice`), and resumes Bob at `pc + 1`. -/
inductive LinkedRunsTo (progBob : BobProg) (progAlice : Prog) : CState → CState → Prop where
  | ret {c : CState} :
      progBob c.pc = some (.plain .ret) →
      LinkedRunsTo progBob progAlice c c
  | stepPlain {c c1 c2 : CState} {i : CInstr} :
      progBob c.pc = some (.plain i) →
      stepConcrete i c = some c1 →
      LinkedRunsTo progBob progAlice c1 c2 →
      LinkedRunsTo progBob progAlice c c2
  | stepCall {c cMid c2 : CState} :
      progBob c.pc = some .callCallee →
      RunsTo progAlice { c with pc := 0 } cMid →
      LinkedRunsTo progBob progAlice { cMid with pc := c.pc + 1 } c2 →
      LinkedRunsTo progBob progAlice c c2

/-- Callee-saved registers are `r ≥ 4` (`r0..r3` are caller-saved, matching x86-64/AArch64 ABI). -/
def isCalleeSaved (r : Fin 16) : Bool := decide (4 ≤ r.val)

/-- Alice's independent ELF64 verification certificate for contract ID `calleeCid` and
    pure specification `specFn : Nat → Nat` (total termination, exact return `specFn r0 % M32`,
    callee-saved register preservation `r ≥ 4`, and two-run trace noninterference). -/
structure AliceObjVerified (elfAlice calleeCid : List Nat) (specFn : Nat → Nat)
    (progAlice : Prog) : Prop where
  cidLen : calleeCid.length = 52
  gateAndCidOk :
    let hdr := elfGateOut elfAlice calleeCid
    let oclOff := GateElf.rdU64 hdr 8
    let oclSz := GateElf.rdU64 hdr 16
    verdictLine hdr (b3SliceDigest elfAlice oclOff oclSz) calleeCid = [49, 10]
  totalAndSpec :
    ∀ c : CState, c.pc = 0 →
      ∃ c', RunsTo progAlice c c' ∧
        c'.regs 0 = specFn (c.regs 0) % M32 ∧
        (∀ r : Fin 16, isCalleeSaved r = true → c'.regs r = c.regs r)
  traceNoninterf :
    ∀ c1 c2 c1' c2' : CState,
      c1.pc = 0 → c2.pc = 0 → c1.trace = c2.trace → c1.regs 0 = c2.regs 0 →
      RunsTo progAlice c1 c1' → RunsTo progAlice c2 c2' →
      c1'.trace = c2'.trace

/-- Symbolic state update at a contracted call site in Bob's caller proof. -/
def symAfterCall (specFn : Nat → Nat) (sym : SymAbs) : SymAbs :=
  let r0 := sym.regs 0
  let newR0 : Cell :=
    if r0.tag = 0 then ⟨0, specFn r0.val % M32, r0.clean, Nat.zero_le 1⟩
    else ⟨1, sym.nextId, r0.clean, Nat.le_refl 1⟩
  let newRegs : Fin 16 → Cell := fun r =>
    if r = 0 then newR0
    else if isCalleeSaved r then sym.regs r
    else ⟨1, sym.nextId + r.val, false, Nat.le_refl 1⟩
  { regs := newRegs, flags := none, pfacts := sym.pfacts, nextId := sym.nextId + 4 }

/-- Extended valuation after a concrete call returns `cMid`. -/
def valAfterCall (v : Nat → Int) (base : Nat) (cMid : CState) : Nat → Int :=
  fun k =>
    if k = base then (cMid.regs 0 : Int)
    else if k = base + 1 then (cMid.regs 1 : Int)
    else if k = base + 2 then (cMid.regs 2 : Int)
    else if k = base + 3 then (cMid.regs 3 : Int)
    else v k

private theorem valOf_valAfterCall_of_lt {v : Nat → Int} {base : Nat} {cMid : CState}
    {t x : Nat} (ht : t ≤ 1) (hlt : t = 1 → x < base) :
    valOf (valAfterCall v base cMid) t x = valOf v t x := by
  unfold valOf valAfterCall
  by_cases h0 : t = 0
  · simp [h0]
  · have h1 : t = 1 := by omega
    have hlt' : x < base := hlt h1
    have hne0 : x ≠ base := by omega
    have hne1 : x ≠ base + 1 := by omega
    have hne2 : x ≠ base + 2 := by omega
    have hne3 : x ≠ base + 3 := by omega
    simp [h0, hne0, hne1, hne2, hne3]

private theorem refines_afterCall {v : Nat → Int} {sym : SymAbs} {c cMid : CState}
    {specFn : Nat → Nat}
    (hr : Refines v sym c)
    (hr0 : cMid.regs 0 = specFn (c.regs 0) % M32)
    (hcs : ∀ r : Fin 16, isCalleeSaved r = true → cMid.regs r = c.regs r) :
    Refines (valAfterCall v sym.nextId cMid) (symAfterCall specFn sym) { cMid with pc := c.pc + 1 } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    dsimp only [symAfterCall]
    by_cases h0 : r = 0
    · subst h0
      simp only [↓reduceIte]
      by_cases ht0 : (sym.regs 0).tag = 0
      · simp only [ht0, ↓reduceIte, valOf]
        have hreg0 := hr.regsOk 0
        rw [ht0] at hreg0; simp only [valOf, ↓reduceIte] at hreg0
        have heq : c.regs 0 = (sym.regs 0).val := by omega
        rw [hr0, heq]
      · simp [ht0, valOf, valAfterCall]
    · simp only [h0, ↓reduceIte]
      by_cases hcs_r : isCalleeSaved r = true
      · simp only [hcs_r, ↓reduceIte]
        rw [hcs r hcs_r, valOf_valAfterCall_of_lt (sym.regs r).htag (hr.freshOk r)]
        exact hr.regsOk r
      · simp only [hcs_r, Bool.false_eq_true, ↓reduceIte, valOf, valAfterCall]
        have hr_pos : 1 ≤ r.val := by
          have : r.val ≠ 0 := fun hz => h0 (Fin.ext hz)
          omega
        have hr_lt4 : r.val < 4 := by
          unfold isCalleeSaved at hcs_r
          simp only [decide_eq_true_eq] at hcs_r
          omega
        have hcases : r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by omega
        rcases hcases with h1 | h2 | h3
        · have heq : r = ⟨1, by decide⟩ := Fin.ext h1
          subst heq; simp
        · have heq : r = ⟨2, by decide⟩ := Fin.ext h2
          subst heq; simp
        · have heq : r = ⟨3, by decide⟩ := Fin.ext h3
          subst heq; simp
  · intro fa hfa; dsimp only [symAfterCall] at hfa; cases hfa
  · intro f hf
    dsimp only [symAfterCall] at hf
    obtain ⟨hf1, hf2⟩ := hr.factsFreshOk f hf
    unfold CmpFact.holds
    rw [valOf_valAfterCall_of_lt f.hta hf1, valOf_valAfterCall_of_lt f.htb hf2]
    exact hr.factsOk f hf
  · intro r hr1
    dsimp only [symAfterCall] at hr1 ⊢
    by_cases h0 : r = 0
    · subst h0; simp only [↓reduceIte] at hr1 ⊢
      by_cases ht0 : (sym.regs 0).tag = 0
      · simp [ht0] at hr1
      · simp only [ht0, ↓reduceIte] at hr1 ⊢; omega
    · simp only [h0, ↓reduceIte] at hr1 ⊢
      by_cases hcs_r : isCalleeSaved r = true
      · simp only [hcs_r, ↓reduceIte] at hr1 ⊢
        have := hr.freshOk r hr1; omega
      · simp only [hcs_r, Bool.false_eq_true, ↓reduceIte] at hr1 ⊢
        unfold isCalleeSaved at hcs_r
        simp only [decide_eq_true_eq] at hcs_r
        omega
  · intro fa hfa; dsimp only [symAfterCall] at hfa; cases hfa
  · intro f hf
    dsimp only [symAfterCall] at hf ⊢
    obtain ⟨h1, h2⟩ := hr.factsFreshOk f hf
    exact ⟨fun h => by have := h1 h; omega, fun h => by have := h2 h; omega⟩

/-- Bob's independent caller proof tree: proved BEFORE Alice delivers machine code,
    relying ONLY on Alice's contract ID `calleeCid` and specification function `specFn`.
    Requires `(sym.regs 0).clean = true` at every call site so Alice's trace is trace-clean. -/
inductive BobProof (progBob : BobProg) (wantBob : Nat) (calleeCid : List Nat)
    (specFn : Nat → Nat) : Nat → SymAbs → Prop where
  | retOk {pc : Nat} {sym : SymAbs} :
      progBob pc = some (.plain .ret) →
      (sym.regs 0).tag = 0 → (sym.regs 0).val = wantBob → (sym.regs 0).clean = true →
      BobProof progBob wantBob calleeCid specFn pc sym
  | stepStraight {pc : Nat} {i : CInstr} {sym sym' : SymAbs} :
      progBob pc = some (.plain i) →
      symStep i sym = some sym' →
      BobProof progBob wantBob calleeCid specFn (nextPcOf pc i) sym' →
      BobProof progBob wantBob calleeCid specFn pc sym
  | stepCall {pc : Nat} {sym : SymAbs} :
      progBob pc = some .callCallee →
      (sym.regs 0).clean = true →
      BobProof progBob wantBob calleeCid specFn (pc + 1) (symAfterCall specFn sym) →
      BobProof progBob wantBob calleeCid specFn pc sym
  | branchBothLive {pc kind tgt fall : Nat} {sym : SymAbs} {fa : FlagAbs} :
      progBob pc = some (.plain (.branch kind tgt fall)) →
      1 ≤ kind ∧ kind ≤ 6 →
      sym.flags = some fa →
      fa.clean = true →
      BobProof progBob wantBob calleeCid specFn tgt
        { sym with pfacts := ⟨kind, fa.ta, fa.va, fa.tb, fa.vb, fa.hta, fa.htb⟩ :: sym.pfacts } →
      BobProof progBob wantBob calleeCid specFn fall
        { sym with pfacts := ⟨invCond kind, fa.ta, fa.va, fa.tb, fa.vb, fa.hta, fa.htb⟩ :: sym.pfacts } →
      BobProof progBob wantBob calleeCid specFn pc sym
  | branchDeadTaken {pc kind tgt fall : Nat} {sym : SymAbs} {fa : FlagAbs} :
      progBob pc = some (.plain (.branch kind tgt fall)) →
      1 ≤ kind ∧ kind ≤ 6 →
      sym.flags = some fa →
      fa.clean = true →
      DeadCert sym.pfacts fa kind →
      BobProof progBob wantBob calleeCid specFn fall
        { sym with pfacts := ⟨invCond kind, fa.ta, fa.va, fa.tb, fa.vb, fa.hta, fa.htb⟩ :: sym.pfacts } →
      BobProof progBob wantBob calleeCid specFn pc sym
  | branchDeadFall {pc kind tgt fall : Nat} {sym : SymAbs} {fa : FlagAbs} :
      progBob pc = some (.plain (.branch kind tgt fall)) →
      1 ≤ kind ∧ kind ≤ 6 →
      sym.flags = some fa →
      fa.clean = true →
      BobProof progBob wantBob calleeCid specFn tgt
        { sym with pfacts := ⟨kind, fa.ta, fa.va, fa.tb, fa.vb, fa.hta, fa.htb⟩ :: sym.pfacts } →
      DeadCert sym.pfacts fa (invCond kind) →
      BobProof progBob wantBob calleeCid specFn pc sym

/-- Key Theorem 2 (Independent Bob-Before-Alice Composition Soundness):
    When Bob proves his caller against `calleeCid` + `specFn` before seeing Alice's code,
    Alice independently proves her ELF64 object `elfAlice` against `calleeCid` + `specFn`,
    and Carol checks the link binding `relocTarget = GateElf.odePrefix ++ calleeCid`,
    the actual linked two-object execution (`LinkedRunsTo progBob progAlice`):
    (1) binds `elfAlice`'s `.accord` section cryptographically to `calleeCid`,
    (2) terminates in finite steps with Bob's Accord postcondition `wantBob`, and
    (3) satisfies two-run cross-function constant-time branch-trace noninterference. -/
theorem bob_alice_compose_sound
    {progBob : BobProg} {progAlice : Prog} {elfAlice calleeCid relocTarget : List Nat}
    {wantBob pc : Nat} {specFn : Nat → Nat} {sym : SymAbs}
    (hbob : BobProof progBob wantBob calleeCid specFn pc sym)
    (halice : AliceObjVerified elfAlice calleeCid specFn progAlice)
    (hlink : relocTarget = GateElf.odePrefix ++ calleeCid) :
    (relocTarget = GateElf.odePrefix ++
      rfc4648Lower32 (blake3_256
        ((elfAlice.drop (GateElf.rdU64 (elfGateOut elfAlice calleeCid) 8)).take
          (GateElf.rdU64 (elfGateOut elfAlice calleeCid) 16)))) ∧
    (∀ v1 v2 c1 c2,
      c1.pc = pc → Refines v1 sym c1 → Refines v2 sym c2 → CleanAgree sym c1 c2 →
      ∃ c1' c2', LinkedRunsTo progBob progAlice c1 c1' ∧ LinkedRunsTo progBob progAlice c2 c2' ∧
        c1'.trace = c2'.trace ∧ c1'.regs 0 = wantBob ∧ c2'.regs 0 = wantBob) := by
  have hcid := (elfGateCid_sound elfAlice calleeCid halice.cidLen halice.gateAndCidOk).2
  refine ⟨by rw [hlink, ← hcid], ?_⟩
  induction hbob with
  | retOk hret htag hval _ =>
    intro v1 v2 c1 c2 hpc hr1 hr2 hag
    have hpc2 : c2.pc = _ := hag.pcEq.symm.trans hpc
    have h01 := hr1.regsOk 0; rw [htag, hval] at h01; simp only [valOf, ↓reduceIte] at h01
    have h02 := hr2.regsOk 0; rw [htag, hval] at h02; simp only [valOf, ↓reduceIte] at h02
    exact ⟨c1, c2, LinkedRunsTo.ret (hpc ▸ hret), LinkedRunsTo.ret (hpc2 ▸ hret),
      hag.traceEq, by omega, by omega⟩
  | stepStraight hfetch hsym _ ih =>
    intro v1 v2 c1 c2 hpc hr1 hr2 hag
    have hpc2 : c2.pc = _ := hag.pcEq.symm.trans hpc
    obtain ⟨v1a, c1a, hc1a, hr1a⟩ := (symStep_sound hsym).1 v1 c1 hr1
    obtain ⟨v2a, c2a, hc2a, hr2a⟩ := (symStep_sound hsym).1 v2 c2 hr2
    have hag' := (symStep_sound hsym).2 c1 c2 c1a c2a hag hc1a hc2a
    have hpc1a : c1a.pc = nextPcOf _ _ := hpc ▸ stepConcrete_pc hsym hc1a
    obtain ⟨c1', c2', hrun1, hrun2, htr, hw1, hw2⟩ := ih v1a v2a c1a c2a hpc1a hr1a hr2a hag'
    exact ⟨c1', c2', LinkedRunsTo.stepPlain (hpc ▸ hfetch) hc1a hrun1,
      LinkedRunsTo.stepPlain (hpc2 ▸ hfetch) hc2a hrun2, htr, hw1, hw2⟩
  | @stepCall cpc csym hfetch hcl0 _ ih =>
    intro v1 v2 c1 c2 hpc hr1 hr2 hag
    have hpc2 : c2.pc = cpc := hag.pcEq.symm.trans hpc
    obtain ⟨c1m, ha1, hr0_1, hcs1⟩ := halice.totalAndSpec { c1 with pc := 0 } rfl
    obtain ⟨c2m, ha2, hr0_2, hcs2⟩ := halice.totalAndSpec { c2 with pc := 0 } rfl
    have hr0eq : c1.regs 0 = c2.regs 0 := hag.regsClean 0 hcl0
    have htrMid : c1m.trace = c2m.trace :=
      halice.traceNoninterf { c1 with pc := 0 } { c2 with pc := 0 } c1m c2m
        rfl rfl hag.traceEq hr0eq ha1 ha2
    have hr1' := refines_afterCall hr1 hr0_1 hcs1
    have hr2' := refines_afterCall hr2 hr0_2 hcs2
    have hag' : CleanAgree (symAfterCall specFn csym) { c1m with pc := c1.pc + 1 } { c2m with pc := c2.pc + 1 } := by
      refine ⟨by simp [hag.pcEq], htrMid, ?_, fun _ hfa _ => by dsimp only [symAfterCall] at hfa; cases hfa⟩
      intro r hrc
      dsimp only [symAfterCall] at hrc
      by_cases h0 : r = 0
      · subst h0; dsimp only; rw [hr0_1, hr0_2, hr0eq]
      · simp only [h0, ↓reduceIte] at hrc
        by_cases hcsr : isCalleeSaved r = true
        · simp only [hcsr, ↓reduceIte] at hrc
          dsimp only; rw [hcs1 r hcsr, hcs2 r hcsr]; exact hag.regsClean r hrc
        · simp [hcsr] at hrc
    obtain ⟨c1', c2', hrun1, hrun2, htr, hw1, hw2⟩ :=
      ih _ _ _ _ (by simp [hpc]) hr1' hr2' hag'
    exact ⟨c1', c2', LinkedRunsTo.stepCall (hpc ▸ hfetch) ha1 hrun1,
      LinkedRunsTo.stepCall (hpc2 ▸ hfetch) ha2 hrun2, htr, hw1, hw2⟩
  | @branchBothLive bpc kind tgt fall bsym fa hfetch hk hfl hcl _ _ iht ihf =>
    intro v1 v2 c1 c2 hpc hr1 hr2 hag
    have hpc2 : c2.pc = bpc := hag.pcEq.symm.trans hpc
    obtain ⟨ca, cb, hcf1, hca1, hcb1⟩ := hr1.flagsOk _ hfl
    have hcf2 : c2.flags = some (ca, cb) := (hag.flagsClean _ hfl hcl).symm.trans hcf1
    obtain ⟨ca2, cb2, hcf2', hca2, hcb2⟩ := hr2.flagsOk _ hfl
    rw [hcf2] at hcf2'; injection hcf2' with hp2; injection hp2 with ha2 hb2; subst ha2; subst hb2
    cases htake : condEval kind ca cb with
    | true =>
      have hcmp := (condEval_true_iff hk).mp htake
      have hs1 : stepConcrete (.branch kind tgt fall) c1 = some { c1 with pc := tgt, trace := c1.trace ++ [(c1.pc, true)] } := by
        simp [stepConcrete, hcf1, htake]
      have hs2 : stepConcrete (.branch kind tgt fall) c2 = some { c2 with pc := tgt, trace := c2.trace ++ [(c2.pc, true)] } := by
        simp [stepConcrete, hcf2, htake]
      obtain ⟨c1', c2', hrun1, hrun2, htr, hw1, hw2⟩ :=
        iht v1 v2 _ _ rfl
          (refines_push_fact hr1 hfl hca1 hcb1 hcmp tgt true)
          (refines_push_fact hr2 hfl hca2 hcb2 hcmp tgt true)
          (cleanAgree_push_fact hag _ tgt true)
      exact ⟨c1', c2', LinkedRunsTo.stepPlain (hpc ▸ hfetch) hs1 hrun1,
        LinkedRunsTo.stepPlain (hpc2 ▸ hfetch) hs2 hrun2, htr, hw1, hw2⟩
    | false =>
      have hcmp := (condEval_false_iff hk).mp htake
      have hs1 : stepConcrete (.branch kind tgt fall) c1 = some { c1 with pc := fall, trace := c1.trace ++ [(c1.pc, false)] } := by
        simp [stepConcrete, hcf1, htake]
      have hs2 : stepConcrete (.branch kind tgt fall) c2 = some { c2 with pc := fall, trace := c2.trace ++ [(c2.pc, false)] } := by
        simp [stepConcrete, hcf2, htake]
      obtain ⟨c1', c2', hrun1, hrun2, htr, hw1, hw2⟩ :=
        ihf v1 v2 _ _ rfl
          (refines_push_fact hr1 hfl hca1 hcb1 hcmp fall false)
          (refines_push_fact hr2 hfl hca2 hcb2 hcmp fall false)
          (cleanAgree_push_fact hag _ fall false)
      exact ⟨c1', c2', LinkedRunsTo.stepPlain (hpc ▸ hfetch) hs1 hrun1,
        LinkedRunsTo.stepPlain (hpc2 ▸ hfetch) hs2 hrun2, htr, hw1, hw2⟩
  | @branchDeadTaken bpc kind tgt fall bsym fa hfetch hk hfl hcl hdt _ ihf =>
    intro v1 v2 c1 c2 hpc hr1 hr2 hag
    have hpc2 : c2.pc = bpc := hag.pcEq.symm.trans hpc
    obtain ⟨ca, cb, hcf1, hca1, hcb1⟩ := hr1.flagsOk _ hfl
    have hcf2 : c2.flags = some (ca, cb) := (hag.flagsClean _ hfl hcl).symm.trans hcf1
    obtain ⟨ca2, cb2, hcf2', hca2, hcb2⟩ := hr2.flagsOk _ hfl
    rw [hcf2] at hcf2'; injection hcf2' with hp2; injection hp2 with ha2 hb2; subst ha2; subst hb2
    cases htake : condEval kind ca cb with
    | true =>
      exact False.elim (branch_dead_unreachable hr1 hfl hdt hcf1 ((condEval_true_iff hk).mp htake))
    | false =>
      have hcmp := (condEval_false_iff hk).mp htake
      have hs1 : stepConcrete (.branch kind tgt fall) c1 = some { c1 with pc := fall, trace := c1.trace ++ [(c1.pc, false)] } := by
        simp [stepConcrete, hcf1, htake]
      have hs2 : stepConcrete (.branch kind tgt fall) c2 = some { c2 with pc := fall, trace := c2.trace ++ [(c2.pc, false)] } := by
        simp [stepConcrete, hcf2, htake]
      obtain ⟨c1', c2', hrun1, hrun2, htr, hw1, hw2⟩ :=
        ihf v1 v2 _ _ rfl
          (refines_push_fact hr1 hfl hca1 hcb1 hcmp fall false)
          (refines_push_fact hr2 hfl hca2 hcb2 hcmp fall false)
          (cleanAgree_push_fact hag _ fall false)
      exact ⟨c1', c2', LinkedRunsTo.stepPlain (hpc ▸ hfetch) hs1 hrun1,
        LinkedRunsTo.stepPlain (hpc2 ▸ hfetch) hs2 hrun2, htr, hw1, hw2⟩
  | @branchDeadFall bpc kind tgt fall bsym fa hfetch hk hfl hcl _ hdf iht =>
    intro v1 v2 c1 c2 hpc hr1 hr2 hag
    have hpc2 : c2.pc = bpc := hag.pcEq.symm.trans hpc
    obtain ⟨ca, cb, hcf1, hca1, hcb1⟩ := hr1.flagsOk _ hfl
    have hcf2 : c2.flags = some (ca, cb) := (hag.flagsClean _ hfl hcl).symm.trans hcf1
    obtain ⟨ca2, cb2, hcf2', hca2, hcb2⟩ := hr2.flagsOk _ hfl
    rw [hcf2] at hcf2'; injection hcf2' with hp2; injection hp2 with ha2 hb2; subst ha2; subst hb2
    cases htake : condEval kind ca cb with
    | true =>
      have hcmp := (condEval_true_iff hk).mp htake
      have hs1 : stepConcrete (.branch kind tgt fall) c1 = some { c1 with pc := tgt, trace := c1.trace ++ [(c1.pc, true)] } := by
        simp [stepConcrete, hcf1, htake]
      have hs2 : stepConcrete (.branch kind tgt fall) c2 = some { c2 with pc := tgt, trace := c2.trace ++ [(c2.pc, true)] } := by
        simp [stepConcrete, hcf2, htake]
      obtain ⟨c1', c2', hrun1, hrun2, htr, hw1, hw2⟩ :=
        iht v1 v2 _ _ rfl
          (refines_push_fact hr1 hfl hca1 hcb1 hcmp tgt true)
          (refines_push_fact hr2 hfl hca2 hcb2 hcmp tgt true)
          (cleanAgree_push_fact hag _ tgt true)
      exact ⟨c1', c2', LinkedRunsTo.stepPlain (hpc ▸ hfetch) hs1 hrun1,
        LinkedRunsTo.stepPlain (hpc2 ▸ hfetch) hs2 hrun2, htr, hw1, hw2⟩
    | false =>
      exact False.elim (branch_dead_unreachable hr1 hfl hdf hcf1 ((condEval_false_iff hk).mp htake))

end ElfCarolModel
