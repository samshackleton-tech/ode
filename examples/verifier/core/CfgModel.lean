import PathFarkasModel

/-!
# Soundness of the Pure-Ode Symbolic CFG Verifier (`CfgModel`)

Establishes the mathematical soundness of the pure-Ode symbolic CFG + Farkas
dead-branch + loop-measure + constant-time noninterference model implemented in
`examples/verifier/core/{sym_exec,path_farkas,cfg_verify,carol_fn_verify}.ode`,
using only Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`):

1. `symStepBasic_sound`: concrete 16-GPR transitions preserve both symbolic
   refinement (`Refines v`) and two-run clean agreement (`CleanAgree`).
2. `branch_dead_unreachable`: importing `PathFarkasModel.deadBranch_unsat_of_refutes`,
   no concrete state refining `sym` can take a branch edge whose `path_farkas`
   refutation succeeded.
3. `branch_trace_agree`: whenever `flag_clean = true`, any two concrete states
   satisfying `CleanAgree sym c1 c2` take identical branch outcomes and emit
   identical control-flow traces.
4. `cfgProof_sound`, `cfgProof_trace_noninterference`, and
   `loop_terminates_of_decrease`: inductive total correctness, exact return-value
   equality (`c'.regs 0 = want`), two-run trace noninterference, and well-founded
   loop termination under strict `Nat` measure decrease.
-/

namespace CfgModel
open Ode.Arithmetic PathFarkasModel

abbrev M32 : Nat := 4294967296

/-- Abstract symbolic register cell matching `sym_exec_spec.ode`:
    `tag = 0` is concrete constant `val < 2^32`, `tag = 1` is immutable SSA symbol `val`. -/
structure Cell where
  tag : Nat
  val : Nat
  clean : Bool
  htag : tag ≤ 1
  deriving Repr

/-- Abstract symbolic flag pair recorded by `CMP(ra, rb)`. -/
structure FlagAbs where
  ta : Nat
  va : Nat
  tb : Nat
  vb : Nat
  clean : Bool
  hta : ta ≤ 1
  htb : tb ≤ 1
  deriving Repr

/-- Symbolic machine state matching `cfg_verify_spec.ode`'s active `[4096]u8` slot. -/
structure SymAbs where
  regs : Fin 16 → Cell
  flags : Option FlagAbs
  pfacts : List CmpFact
  nextId : Nat

/-- Concrete 16-GPR machine state with explicit branch-outcome trace. -/
structure CState where
  pc : Nat
  regs : Fin 16 → Nat
  flags : Option (Nat × Nat)
  trace : List (Nat × Bool)

/-- Instruction set matching `cfg_verify_spec.ode`. -/
inductive CInstr where
  | setConst (dst : Fin 16) (imm : Nat) (clean : Bool)
  | mov (dst src : Fin 16)
  | addWrap (dst src : Fin 16)
  | subWrap (dst src : Fin 16)
  | xorOp (dst src : Fin 16)
  | andOp (dst src : Fin 16)
  | orOp (dst src : Fin 16)
  | cmp (ra rb : Fin 16)
  | cmov (dst src : Fin 16) (cond : Nat)
  | branch (cond : Nat) (tgt fall : Nat)
  | jmp (tgt : Nat)
  | placeJoin (decReg : Fin 16) (nextPc : Nat)
  | ret

abbrev Prog := Nat → Option CInstr

/-- Concrete evaluation of the 6 comparison kinds (`1=eq, 2=ne, 3=lt, 4=le, 5=gt, 6=ge`). -/
def condEval (kind a b : Nat) : Bool :=
  match kind with
  | 1 => decide (a = b)
  | 2 => decide (a ≠ b)
  | 3 => decide (a < b)
  | 4 => decide (a ≤ b)
  | 5 => decide (a > b)
  | 6 => decide (a ≥ b)
  | _ => false

/-- Condition inversion matching `cfg_verify_spec.ode::inv_cond`. -/
def invCond (kind : Nat) : Nat :=
  match kind with
  | 1 => 2
  | 2 => 1
  | 3 => 6
  | 4 => 5
  | 5 => 4
  | 6 => 3
  | _ => 0

theorem condEval_true_iff {kind a b : Nat} (hk : 1 ≤ kind ∧ kind ≤ 6) :
    condEval kind a b = true ↔ cmpHolds kind (a : Int) (b : Int) := by
  match kind with
  | 1 => simp [condEval, cmpHolds]; omega
  | 2 => simp [condEval, cmpHolds]; omega
  | 3 => simp [condEval, cmpHolds]
  | 4 => simp [condEval, cmpHolds]
  | 5 => simp [condEval, cmpHolds]
  | 6 => simp [condEval, cmpHolds]
  | 0 => omega
  | n + 7 => omega

theorem condEval_false_iff {kind a b : Nat} (hk : 1 ≤ kind ∧ kind ≤ 6) :
    condEval kind a b = false ↔ cmpHolds (invCond kind) (a : Int) (b : Int) := by
  match kind with
  | 1 => simp [condEval, invCond, cmpHolds]; omega
  | 2 => simp [condEval, invCond, cmpHolds]; omega
  | 3 => simp [condEval, invCond, cmpHolds]
  | 4 => simp [condEval, invCond, cmpHolds]
  | 5 => simp [condEval, invCond, cmpHolds]
  | 6 => simp [condEval, invCond, cmpHolds]
  | 0 => omega
  | n + 7 => omega

/-- Functional update on `Fin 16 → α`. -/
def upd {α : Type} (f : Fin 16 → α) (r : Fin 16) (x : α) : Fin 16 → α :=
  fun k => if k = r then x else f k

/-- Single concrete straight-line machine step (non-`ret`). -/
def stepConcrete (i : CInstr) (c : CState) : Option CState :=
  match i with
  | .setConst d imm _ => some { c with pc := c.pc + 1, regs := upd c.regs d (imm % M32) }
  | .mov d s => some { c with pc := c.pc + 1, regs := upd c.regs d (c.regs s) }
  | .addWrap d s => some { c with pc := c.pc + 1, regs := upd c.regs d ((c.regs d + c.regs s) % M32) }
  | .subWrap d s =>
    let vd := c.regs d; let vs := c.regs s
    let res := if vd ≥ vs then vd - vs else (vd + M32) - vs
    some { c with pc := c.pc + 1, regs := upd c.regs d res }
  | .xorOp d s => some { c with pc := c.pc + 1, regs := upd c.regs d (c.regs d ^^^ c.regs s) }
  | .andOp d s => some { c with pc := c.pc + 1, regs := upd c.regs d (c.regs d &&& c.regs s) }
  | .orOp d s => some { c with pc := c.pc + 1, regs := upd c.regs d (c.regs d ||| c.regs s) }
  | .cmp ra rb => some { c with pc := c.pc + 1, flags := some (c.regs ra, c.regs rb) }
  | .cmov d s kind =>
    match c.flags with
    | none => none
    | some (va, vb) =>
      let nv := if condEval kind va vb then c.regs s else c.regs d
      some { c with pc := c.pc + 1, regs := upd c.regs d nv }
  | .branch kind tgt fall =>
    match c.flags with
    | none => none
    | some (va, vb) =>
      let take := condEval kind va vb
      some { c with pc := if take then tgt else fall, trace := c.trace ++ [(c.pc, take)] }
  | .jmp tgt => some { c with pc := tgt }
  | .placeJoin _ nextPc => some { c with pc := nextPc }
  | .ret => none

/-- Multi-step concrete execution terminating at a `ret` instruction. -/
inductive RunsTo (prog : Prog) : CState → CState → Prop where
  | ret {c : CState} : prog c.pc = some .ret → RunsTo prog c c
  | step {c c1 c2 : CState} {i : CInstr} :
      prog c.pc = some i → stepConcrete i c = some c1 → RunsTo prog c1 c2 → RunsTo prog c c2

/-- Symbolic refinement: valuation `v` interprets every concrete/SSA cell, flag, and path fact. -/
structure Refines (v : Nat → Int) (sym : SymAbs) (c : CState) : Prop where
  regsOk : ∀ r : Fin 16, (c.regs r : Int) = valOf v (sym.regs r).tag (sym.regs r).val
  flagsOk : ∀ fa, sym.flags = some fa →
    ∃ ca cb, c.flags = some (ca, cb) ∧
      (ca : Int) = valOf v fa.ta fa.va ∧ (cb : Int) = valOf v fa.tb fa.vb
  factsOk : ∀ f ∈ sym.pfacts, f.holds v
  freshOk : ∀ r : Fin 16, (sym.regs r).tag = 1 → (sym.regs r).val < sym.nextId
  flagFreshOk : ∀ fa, sym.flags = some fa →
    (fa.ta = 1 → fa.va < sym.nextId) ∧ (fa.tb = 1 → fa.vb < sym.nextId)
  factsFreshOk : ∀ f ∈ sym.pfacts,
    (f.ta = 1 → f.va < sym.nextId) ∧ (f.tb = 1 → f.vb < sym.nextId)

/-- Two-run trace-clean agreement between concrete states `c1` and `c2` under `sym`. -/
structure CleanAgree (sym : SymAbs) (c1 c2 : CState) : Prop where
  pcEq : c1.pc = c2.pc
  traceEq : c1.trace = c2.trace
  regsClean : ∀ r : Fin 16, (sym.regs r).clean = true → c1.regs r = c2.regs r
  flagsClean : ∀ fa, sym.flags = some fa → fa.clean = true → c1.flags = c2.flags

/-- Update `v` at a strictly fresh SSA symbol `nid` without disturbing any existing cells/facts. -/
def updVal (v : Nat → Int) (nid : Nat) (x : Int) : Nat → Int :=
  fun k => if k = nid then x else v k

/-- Soundness of updating a fresh SSA symbol `sym.nextId` (`tag = 1`, `val = sym.nextId`). -/
theorem refines_fresh {v : Nat → Int} {sym : SymAbs} {c : CState}
    (hr : Refines v sym c) (d : Fin 16) (nv : Nat) (cl : Bool) :
    Refines (updVal v sym.nextId (nv : Int))
      { sym with
        regs := upd sym.regs d ⟨1, sym.nextId, cl, by decide⟩,
        nextId := sym.nextId + 1 }
      { c with pc := c.pc + 1, regs := upd c.regs d nv } := by
  have hval : ∀ {t x : Nat}, t ≤ 1 → (t = 1 → x < sym.nextId) →
      valOf (updVal v sym.nextId (nv : Int)) t x = valOf v t x := by
    intro t x ht hlt
    unfold valOf updVal
    by_cases h0 : t = 0
    · simp [h0]
    · have h1 : t = 1 := by omega
      have hne : x ≠ sym.nextId := Nat.ne_of_lt (hlt h1)
      simp [h0, hne]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    unfold upd
    by_cases hEq : r = d
    · subst hEq; simp [valOf, updVal]
    · simp only [hEq, ↓reduceIte]
      rw [hval (sym.regs r).htag (hr.freshOk r)]
      exact hr.regsOk r
  · intro fa hfa
    obtain ⟨ca, cb, hcf, hca, hcb⟩ := hr.flagsOk fa hfa
    obtain ⟨hfa1, hfa2⟩ := hr.flagFreshOk fa hfa
    exact ⟨ca, cb, hcf, by rw [hval fa.hta hfa1]; exact hca, by rw [hval fa.htb hfa2]; exact hcb⟩
  · intro f hf
    obtain ⟨hf1, hf2⟩ := hr.factsFreshOk f hf
    unfold CmpFact.holds
    rw [hval f.hta hf1, hval f.htb hf2]
    exact hr.factsOk f hf
  · intro r hr1
    unfold upd at hr1 ⊢
    by_cases hEq : r = d
    · subst hEq; simp
    · simp only [hEq, ↓reduceIte] at hr1 ⊢
      have := hr.freshOk r hr1; omega
  · intro fa hfa
    obtain ⟨h1, h2⟩ := hr.flagFreshOk fa hfa
    exact ⟨fun h => Nat.lt_succ_of_lt (h1 h), fun h => Nat.lt_succ_of_lt (h2 h)⟩
  · intro f hf
    obtain ⟨h1, h2⟩ := hr.factsFreshOk f hf
    exact ⟨fun h => Nat.lt_succ_of_lt (h1 h), fun h => Nat.lt_succ_of_lt (h2 h)⟩

/-- Key Theorem 1: Dead branch soundness — any branch edge refuted via `PathFarkasModel`
    is mathematically unreachable from any concrete state refining `sym`. -/
theorem branch_dead_unreachable
    {v : Nat → Int} {sym : SymAbs} {c : CState} {fa : FlagAbs}
    (hr : Refines v sym c) (hfl : sym.flags = some fa)
    {edgeKind : Nat}
    (href :
      if edgeKind ≠ 2 then
        ∃ starts steps,
          Ode.Arithmetic.refutes
            (rowsOfFacts sym.pfacts ++ rowsOfCmp edgeKind fa.ta fa.va fa.tb fa.vb)
            starts steps = true
      else
        (∃ s1 t1, Ode.Arithmetic.refutes
            (rowsOfFacts sym.pfacts ++ rowsOfCmp 3 fa.ta fa.va fa.tb fa.vb) s1 t1 = true) ∧
        (∃ s2 t2, Ode.Arithmetic.refutes
            (rowsOfFacts sym.pfacts ++ rowsOfCmp 5 fa.ta fa.va fa.tb fa.vb) s2 t2 = true))
    {ca cb : Nat} (hcf : c.flags = some (ca, cb)) :
    ¬ cmpHolds edgeKind (ca : Int) (cb : Int) := by
  obtain ⟨ca', cb', hcf', hca, hcb⟩ := hr.flagsOk fa hfl
  rw [hcf] at hcf'
  injection hcf' with hp
  injection hp with h1 h2
  subst h1; subst h2
  let dead : CmpFact := ⟨edgeKind, fa.ta, fa.va, fa.tb, fa.vb, fa.hta, fa.htb⟩
  have hunsat := deadBranch_unsat_of_refutes sym.pfacts dead href v hr.factsOk
  intro hholds
  apply hunsat
  unfold CmpFact.holds
  dsimp only [dead]
  rw [← hca, ← hcb]
  exact hholds

/-- Key Theorem 2: Branch trace noninterference — whenever `fa.clean = true`,
    two clean-agreeing concrete states take identical branch outcomes and traces. -/
theorem branch_trace_agree
    {sym : SymAbs} {c1 c2 : CState} {fa : FlagAbs}
    (hag : CleanAgree sym c1 c2) (hfl : sym.flags = some fa) (hcl : fa.clean = true)
    (kind tgt fall : Nat) {c1' : CState}
    (hs1 : stepConcrete (.branch kind tgt fall) c1 = some c1') :
    ∃ c2', stepConcrete (.branch kind tgt fall) c2 = some c2' ∧
      c1'.pc = c2'.pc ∧ c1'.trace = c2'.trace := by
  have hfeq := hag.flagsClean fa hfl hcl
  unfold stepConcrete at hs1 ⊢
  rw [← hfeq]
  cases hf1 : c1.flags with
  | none => rw [hf1] at hs1; cases hs1
  | some p =>
    rw [hf1] at hs1
    injection hs1 with h1; subst h1
    refine ⟨_, rfl, ?_, ?_⟩
    · rfl
    · simp [hag.pcEq, hag.traceEq]

/-- Shared binary ALU symbolic transition matching `sym_exec_spec.ode`. -/
def symBinop (sym : SymAbs) (d s : Fin 16) (op : Nat → Nat → Nat) : Option SymAbs :=
  let a := sym.regs d; let b := sym.regs s; let cl := a.clean && b.clean
  if a.tag = 0 ∧ b.tag = 0 then
    some { sym with regs := upd sym.regs d ⟨0, op a.val b.val, cl, Nat.zero_le 1⟩ }
  else
    some { sym with regs := upd sym.regs d ⟨1, sym.nextId, cl, Nat.le_refl 1⟩, nextId := sym.nextId + 1 }

/-- Helper: symbolic step of every straight-line instruction (`setConst`, `mov`, `addWrap`,
    `subWrap`, `xorOp`, `andOp`, `orOp`, `cmp`, `cmov`, `jmp`), mirroring `sym_exec_spec.ode`. -/
def symStep (i : CInstr) (sym : SymAbs) : Option SymAbs :=
  match i with
  | .setConst d imm cl =>
    some { sym with regs := upd sym.regs d ⟨0, imm % M32, cl, Nat.zero_le 1⟩ }
  | .mov d s =>
    some { sym with regs := upd sym.regs d (sym.regs s) }
  | .addWrap d s => symBinop sym d s (fun x y => (x + y) % M32)
  | .subWrap d s => symBinop sym d s (fun x y => if x ≥ y then x - y else (x + M32) - y)
  | .xorOp d s => symBinop sym d s (· ^^^ ·)
  | .andOp d s => symBinop sym d s (· &&& ·)
  | .orOp d s => symBinop sym d s (· ||| ·)
  | .cmp ra rb =>
    let a := sym.regs ra; let b := sym.regs rb
    some { sym with flags := some ⟨a.tag, a.val, b.tag, b.val, a.clean && b.clean, a.htag, b.htag⟩ }
  | .cmov d s kind =>
    match sym.flags with
    | none => none
    | some fa =>
      let a := sym.regs d; let b := sym.regs s
      let cl := fa.clean && a.clean && b.clean
      if fa.ta = 0 ∧ fa.tb = 0 then
        let nv := if condEval kind fa.va fa.vb then b else a
        some { sym with regs := upd sym.regs d ⟨nv.tag, nv.val, cl, nv.htag⟩ }
      else
        some { sym with regs := upd sym.regs d ⟨1, sym.nextId, cl, by decide⟩, nextId := sym.nextId + 1 }
  | .jmp _ => some sym
  | _ => none

private theorem refines_const {v : Nat → Int} {sym : SymAbs} {c : CState}
    (hr : Refines v sym c) (d : Fin 16) (nv : Nat) (cl : Bool) :
    Refines v
      { sym with regs := upd sym.regs d ⟨0, nv, cl, by decide⟩ }
      { c with pc := c.pc + 1, regs := upd c.regs d nv } := by
  refine ⟨?_, hr.flagsOk, hr.factsOk, ?_, hr.flagFreshOk, hr.factsFreshOk⟩
  · intro r; unfold upd; by_cases h : r = d
    · subst h; simp [valOf]
    · simp [h, hr.regsOk r]
  · intro r hr1; unfold upd at hr1 ⊢; by_cases h : r = d
    · subst h; simp at hr1
    · simp only [h, ↓reduceIte] at hr1 ⊢; exact hr.freshOk r hr1

private theorem cleanAgree_binop {sym : SymAbs} {c1 c2 : CState}
    (hag : CleanAgree sym c1 c2) (d s : Fin 16) (t val nid : Nat) (ht : t ≤ 1)
    (op : Nat → Nat → Nat) :
    CleanAgree
      { sym with regs := upd sym.regs d ⟨t, val, (sym.regs d).clean && (sym.regs s).clean, ht⟩,
                 nextId := nid }
      { c1 with pc := c1.pc + 1, regs := upd c1.regs d (op (c1.regs d) (c1.regs s)) }
      { c2 with pc := c2.pc + 1, regs := upd c2.regs d (op (c2.regs d) (c2.regs s)) } := by
  refine ⟨by simp [hag.pcEq], hag.traceEq, ?_, hag.flagsClean⟩
  intro r hrc; unfold upd at hrc ⊢
  by_cases h : r = d
  · subst h
    simp only [↓reduceIte, Bool.and_eq_true] at hrc ⊢
    rw [hag.regsClean r hrc.1, hag.regsClean s hrc.2]
  · simp only [h, ↓reduceIte] at hrc ⊢
    exact hag.regsClean r hrc

private theorem binop_step_sound {sym sym' : SymAbs} (d s : Fin 16) (op : Nat → Nat → Nat)
    (hstep : symBinop sym d s op = some sym') :
    (∀ v c, Refines v sym c →
      ∃ v', Refines v' sym' { c with pc := c.pc + 1, regs := upd c.regs d (op (c.regs d) (c.regs s)) }) ∧
    (∀ c1 c2, CleanAgree sym c1 c2 →
      CleanAgree sym'
        { c1 with pc := c1.pc + 1, regs := upd c1.regs d (op (c1.regs d) (c1.regs s)) }
        { c2 with pc := c2.pc + 1, regs := upd c2.regs d (op (c2.regs d) (c2.regs s)) }) := by
  unfold symBinop at hstep
  dsimp only at hstep
  split at hstep
  · next h0 =>
    injection hstep with hstep; subst hstep
    constructor
    · intro v c hr
      have hd := hr.regsOk d; have hs := hr.regsOk s
      rw [h0.1] at hd; rw [h0.2] at hs
      simp only [valOf, ↓reduceIte] at hd hs
      have hde : c.regs d = (sym.regs d).val := by omega
      have hse : c.regs s = (sym.regs s).val := by omega
      refine ⟨v, ?_⟩
      rw [hde, hse]; exact refines_const hr d (op (sym.regs d).val (sym.regs s).val) _
    · intro c1 c2 hag
      exact cleanAgree_binop hag d s 0 _ sym.nextId (by decide) op
  · injection hstep with hstep; subst hstep
    constructor
    · intro v c hr; exact ⟨_, refines_fresh hr d (op (c.regs d) (c.regs s)) _⟩
    · intro c1 c2 hag
      exact cleanAgree_binop hag d s 1 sym.nextId (sym.nextId + 1) (by decide) op

/-- Key Theorem 3: Every straight-line symbolic step (`setConst`, `mov`, `addWrap`, `subWrap`,
    `xorOp`, `andOp`, `orOp`, `cmp`, `cmov`, `jmp`) preserves both symbolic refinement (for an
    extended valuation `v'`) and two-run clean agreement. -/
theorem symStep_sound {i : CInstr} {sym sym' : SymAbs}
    (hstep : symStep i sym = some sym') :
    (∀ v c, Refines v sym c → ∃ v' c', stepConcrete i c = some c' ∧ Refines v' sym' c') ∧
    (∀ c1 c2 c1' c2', CleanAgree sym c1 c2 →
      stepConcrete i c1 = some c1' → stepConcrete i c2 = some c2' → CleanAgree sym' c1' c2') := by
  cases i with
  | setConst d imm cl =>
    simp only [symStep, Option.some.injEq] at hstep; subst hstep
    constructor
    · intro v c hr; exact ⟨v, _, rfl, refines_const hr d (imm % M32) cl⟩
    · intro c1 c2 c1' c2' hag h1 h2
      injection h1 with h1; injection h2 with h2; subst h1; subst h2
      refine ⟨by simp [hag.pcEq], hag.traceEq, ?_, hag.flagsClean⟩
      intro r hrc; unfold upd at hrc ⊢; by_cases h : r = d
      · subst h; simp
      · simp only [h, ↓reduceIte] at hrc ⊢; exact hag.regsClean r hrc
  | mov d s =>
    simp only [symStep, Option.some.injEq] at hstep; subst hstep
    constructor
    · intro v c hr
      refine ⟨v, _, rfl, ?_, hr.flagsOk, hr.factsOk, ?_, hr.flagFreshOk, hr.factsFreshOk⟩
      · intro r; unfold upd; by_cases h : r = d
        · subst h; simp [hr.regsOk s]
        · simp [h, hr.regsOk r]
      · intro r hr1; unfold upd at hr1 ⊢; by_cases h : r = d
        · subst h; simp only [↓reduceIte] at hr1 ⊢; exact hr.freshOk s hr1
        · simp only [h, ↓reduceIte] at hr1 ⊢; exact hr.freshOk r hr1
    · intro c1 c2 c1' c2' hag h1 h2
      injection h1 with h1; injection h2 with h2; subst h1; subst h2
      refine ⟨by simp [hag.pcEq], hag.traceEq, ?_, hag.flagsClean⟩
      intro r hrc; unfold upd at hrc ⊢; by_cases h : r = d
      · subst h; simp only [↓reduceIte] at hrc ⊢; exact hag.regsClean s hrc
      · simp only [h, ↓reduceIte] at hrc ⊢; exact hag.regsClean r hrc
  | addWrap d s =>
    have hb := binop_step_sound d s (fun x y => (x + y) % M32) hstep
    exact ⟨fun v c hr => let ⟨v', hr'⟩ := hb.1 v c hr; ⟨v', _, rfl, hr'⟩,
           fun c1 c2 c1' c2' hag h1 h2 => by
             injection h1 with h1; injection h2 with h2; subst h1; subst h2; exact hb.2 c1 c2 hag⟩
  | subWrap d s =>
    have hb := binop_step_sound d s (fun x y => if x ≥ y then x - y else (x + M32) - y) hstep
    exact ⟨fun v c hr => let ⟨v', hr'⟩ := hb.1 v c hr; ⟨v', _, rfl, hr'⟩,
           fun c1 c2 c1' c2' hag h1 h2 => by
             injection h1 with h1; injection h2 with h2; subst h1; subst h2; exact hb.2 c1 c2 hag⟩
  | xorOp d s =>
    have hb := binop_step_sound d s (· ^^^ ·) hstep
    exact ⟨fun v c hr => let ⟨v', hr'⟩ := hb.1 v c hr; ⟨v', _, rfl, hr'⟩,
           fun c1 c2 c1' c2' hag h1 h2 => by
             injection h1 with h1; injection h2 with h2; subst h1; subst h2; exact hb.2 c1 c2 hag⟩
  | andOp d s =>
    have hb := binop_step_sound d s (· &&& ·) hstep
    exact ⟨fun v c hr => let ⟨v', hr'⟩ := hb.1 v c hr; ⟨v', _, rfl, hr'⟩,
           fun c1 c2 c1' c2' hag h1 h2 => by
             injection h1 with h1; injection h2 with h2; subst h1; subst h2; exact hb.2 c1 c2 hag⟩
  | orOp d s =>
    have hb := binop_step_sound d s (· ||| ·) hstep
    exact ⟨fun v c hr => let ⟨v', hr'⟩ := hb.1 v c hr; ⟨v', _, rfl, hr'⟩,
           fun c1 c2 c1' c2' hag h1 h2 => by
             injection h1 with h1; injection h2 with h2; subst h1; subst h2; exact hb.2 c1 c2 hag⟩
  | cmp ra rb =>
    simp only [symStep, Option.some.injEq] at hstep; subst hstep
    constructor
    · intro v c hr
      refine ⟨v, _, rfl, hr.regsOk, ?_, hr.factsOk, hr.freshOk, ?_, hr.factsFreshOk⟩
      · intro fa hfa; injection hfa with hfa; subst hfa
        exact ⟨c.regs ra, c.regs rb, rfl, hr.regsOk ra, hr.regsOk rb⟩
      · intro fa hfa; injection hfa with hfa; subst hfa
        exact ⟨hr.freshOk ra, hr.freshOk rb⟩
    · intro c1 c2 c1' c2' hag h1 h2
      injection h1 with h1; injection h2 with h2; subst h1; subst h2
      refine ⟨by simp [hag.pcEq], hag.traceEq, hag.regsClean, ?_⟩
      intro fa hfa hcl; injection hfa with hfa; subst hfa
      simp only [Bool.and_eq_true] at hcl
      simp [hag.regsClean ra hcl.1, hag.regsClean rb hcl.2]
  | cmov d s kind =>
    cases sym with
    | mk regs flags pfacts nextId =>
      cases flags with
      | none => simp [symStep] at hstep
      | some fa =>
        dsimp only [symStep] at hstep
        split at hstep
        · next h0 =>
          injection hstep with hstep; subst hstep
          constructor
          · intro v c hr
            obtain ⟨ca, cb, hcf, hca, hcb⟩ := hr.flagsOk fa rfl
            rw [h0.1] at hca; rw [h0.2] at hcb
            simp only [valOf, ↓reduceIte] at hca hcb
            have hcae : ca = fa.va := by omega
            have hcbe : cb = fa.vb := by omega
            refine ⟨v, { c with pc := c.pc + 1, regs := upd c.regs d (if condEval kind ca cb then c.regs s else c.regs d) },
              by simp [stepConcrete, hcf], ?_, hr.flagsOk, hr.factsOk, ?_, hr.flagFreshOk, hr.factsFreshOk⟩
            · intro r; unfold upd; by_cases hrq : r = d
              · subst hrq; simp only [↓reduceIte, hcae, hcbe]
                cases condEval kind fa.va fa.vb <;> simp [hr.regsOk r, hr.regsOk s]
              · simp [hrq, hr.regsOk r]
            · intro r hr1; unfold upd at hr1 ⊢; by_cases hrq : r = d
              · subst hrq; simp only [↓reduceIte] at hr1 ⊢
                cases hcnd : condEval kind fa.va fa.vb with
                | true => simp only [hcnd] at hr1 ⊢; exact hr.freshOk s hr1
                | false => simp only [hcnd] at hr1 ⊢; exact hr.freshOk r hr1
              · simp only [hrq, ↓reduceIte] at hr1 ⊢; exact hr.freshOk r hr1
          · intro c1 c2 c1' c2' hag h1 h2
            unfold stepConcrete at h1 h2
            cases hf1 : c1.flags with
            | none => rw [hf1] at h1; cases h1
            | some p1 =>
              cases hf2 : c2.flags with
              | none => rw [hf2] at h2; cases h2
              | some p2 =>
                rw [hf1] at h1; rw [hf2] at h2
                injection h1 with h1; injection h2 with h2; subst h1; subst h2
                refine ⟨by simp [hag.pcEq], hag.traceEq, ?_, fun fa' hfa' hcl' => by
                  have := hag.flagsClean fa' hfa' hcl'; rw [hf1, hf2] at this; exact this⟩
                intro r hrc; unfold upd at hrc ⊢; by_cases hrq : r = d
                · subst hrq
                  simp only [↓reduceIte, Bool.and_eq_true] at hrc ⊢
                  have hfeq := hag.flagsClean fa rfl hrc.1.1
                  rw [hf1, hf2] at hfeq; injection hfeq with hp; subst hp
                  rw [hag.regsClean r hrc.1.2, hag.regsClean s hrc.2]
                · simp only [hrq, ↓reduceIte] at hrc ⊢; exact hag.regsClean r hrc
        · injection hstep with hstep; subst hstep
          constructor
          · intro v c hr
            obtain ⟨ca, cb, hcf, _, _⟩ := hr.flagsOk fa rfl
            let nv := if condEval kind ca cb then c.regs s else c.regs d
            refine ⟨updVal v nextId (nv : Int), { c with pc := c.pc + 1, regs := upd c.regs d nv },
              by simp [stepConcrete, hcf, nv], refines_fresh hr d nv _⟩
          · intro c1 c2 c1' c2' hag h1 h2
            unfold stepConcrete at h1 h2
            cases hf1 : c1.flags with
            | none => rw [hf1] at h1; cases h1
            | some p1 =>
              cases hf2 : c2.flags with
              | none => rw [hf2] at h2; cases h2
              | some p2 =>
                rw [hf1] at h1; rw [hf2] at h2
                injection h1 with h1; injection h2 with h2; subst h1; subst h2
                refine ⟨by simp [hag.pcEq], hag.traceEq, ?_, fun fa' hfa' hcl' => by
                  have := hag.flagsClean fa' hfa' hcl'; rw [hf1, hf2] at this; exact this⟩
                intro r hrc; unfold upd at hrc ⊢; by_cases hrq : r = d
                · subst hrq
                  simp only [↓reduceIte, Bool.and_eq_true] at hrc ⊢
                  have hfeq := hag.flagsClean fa rfl hrc.1.1
                  rw [hf1, hf2] at hfeq; injection hfeq with hp; subst hp
                  rw [hag.regsClean r hrc.1.2, hag.regsClean s hrc.2]
                · simp only [hrq, ↓reduceIte] at hrc ⊢; exact hag.regsClean r hrc
  | jmp tgt =>
    simp only [symStep, Option.some.injEq] at hstep; subst hstep
    constructor
    · intro v c hr
      exact ⟨v, _, rfl, ⟨hr.regsOk, hr.flagsOk, hr.factsOk, hr.freshOk, hr.flagFreshOk, hr.factsFreshOk⟩⟩
    · intro c1 c2 c1' c2' hag h1 h2
      injection h1 with h1; injection h2 with h2; subst h1; subst h2
      exact ⟨rfl, hag.traceEq, hag.regsClean, hag.flagsClean⟩
  | _ => simp [symStep] at hstep

/-- Helper: concrete next PC of every straight-line `symStep` instruction. -/
def nextPcOf (pc : Nat) (i : CInstr) : Nat :=
  match i with
  | .jmp tgt => tgt
  | _ => pc + 1

theorem stepConcrete_pc {i : CInstr} {sym sym' : SymAbs} {c c' : CState}
    (hsym : symStep i sym = some sym') (hc : stepConcrete i c = some c') :
    c'.pc = nextPcOf c.pc i := by
  cases i with
  | cmov d s kind =>
    unfold stepConcrete at hc
    cases hf : c.flags with
    | none => rw [hf] at hc; cases hc
    | some _ => rw [hf] at hc; injection hc with hc; subst hc; rfl
  | branch _ _ _ => simp [symStep] at hsym
  | placeJoin _ _ => simp [symStep] at hsym
  | ret => simp [symStep] at hsym
  | _ => unfold stepConcrete at hc; injection hc with hc; subst hc; rfl

/-- Shorthand: Farkas dead-edge certificate predicate matching `path_farkas.check_dead_cfg`. -/
def DeadCert (pfacts : List CmpFact) (fa : FlagAbs) (edgeKind : Nat) : Prop :=
  if edgeKind ≠ 2 then
    ∃ starts steps, Ode.Arithmetic.refutes
      (rowsOfFacts pfacts ++ rowsOfCmp edgeKind fa.ta fa.va fa.tb fa.vb) starts steps = true
  else
    (∃ s1 t1, Ode.Arithmetic.refutes (rowsOfFacts pfacts ++ rowsOfCmp 3 fa.ta fa.va fa.tb fa.vb) s1 t1 = true) ∧
    (∃ s2 t2, Ode.Arithmetic.refutes (rowsOfFacts pfacts ++ rowsOfCmp 5 fa.ta fa.va fa.tb fa.vb) s2 t2 = true)

/-- Verified CFG proof tree witnessing total correctness (`c'.regs 0 = want`) and two-run
    constant-time trace noninterference (`c1'.trace = c2'.trace`) from `(pc, sym)`. -/
inductive CfgProof (prog : Prog) (want : Nat) : Nat → SymAbs → Prop where
  | retOk {pc : Nat} {sym : SymAbs} :
      prog pc = some .ret →
      (sym.regs 0).tag = 0 → (sym.regs 0).val = want → (sym.regs 0).clean = true →
      CfgProof prog want pc sym
  | stepStraight {pc : Nat} {i : CInstr} {sym sym' : SymAbs} :
      prog pc = some i →
      symStep i sym = some sym' →
      CfgProof prog want (nextPcOf pc i) sym' →
      CfgProof prog want pc sym
  | branchBothLive {pc kind tgt fall : Nat} {sym : SymAbs} {fa : FlagAbs} :
      prog pc = some (.branch kind tgt fall) →
      1 ≤ kind ∧ kind ≤ 6 →
      sym.flags = some fa →
      fa.clean = true →
      CfgProof prog want tgt { sym with pfacts := ⟨kind, fa.ta, fa.va, fa.tb, fa.vb, fa.hta, fa.htb⟩ :: sym.pfacts } →
      CfgProof prog want fall { sym with pfacts := ⟨invCond kind, fa.ta, fa.va, fa.tb, fa.vb, fa.hta, fa.htb⟩ :: sym.pfacts } →
      CfgProof prog want pc sym
  | branchDeadTaken {pc kind tgt fall : Nat} {sym : SymAbs} {fa : FlagAbs} :
      prog pc = some (.branch kind tgt fall) →
      1 ≤ kind ∧ kind ≤ 6 →
      sym.flags = some fa →
      fa.clean = true →
      DeadCert sym.pfacts fa kind →
      CfgProof prog want fall { sym with pfacts := ⟨invCond kind, fa.ta, fa.va, fa.tb, fa.vb, fa.hta, fa.htb⟩ :: sym.pfacts } →
      CfgProof prog want pc sym
  | branchDeadFall {pc kind tgt fall : Nat} {sym : SymAbs} {fa : FlagAbs} :
      prog pc = some (.branch kind tgt fall) →
      1 ≤ kind ∧ kind ≤ 6 →
      sym.flags = some fa →
      fa.clean = true →
      CfgProof prog want tgt { sym with pfacts := ⟨kind, fa.ta, fa.va, fa.tb, fa.vb, fa.hta, fa.htb⟩ :: sym.pfacts } →
      DeadCert sym.pfacts fa (invCond kind) →
      CfgProof prog want pc sym
  | branchBothDead {pc kind tgt fall : Nat} {sym : SymAbs} {fa : FlagAbs} :
      prog pc = some (.branch kind tgt fall) →
      1 ≤ kind ∧ kind ≤ 6 →
      sym.flags = some fa →
      fa.clean = true →
      DeadCert sym.pfacts fa kind →
      DeadCert sym.pfacts fa (invCond kind) →
      CfgProof prog want pc sym

theorem refines_push_fact {v : Nat → Int} {sym : SymAbs} {c : CState} {fa : FlagAbs}
    (hr : Refines v sym c) (hfl : sym.flags = some fa)
    {ca cb : Nat} (hca : (ca : Int) = valOf v fa.ta fa.va) (hcb : (cb : Int) = valOf v fa.tb fa.vb)
    {ek : Nat} (hcmp : cmpHolds ek (ca : Int) (cb : Int)) (npc : Nat) (b : Bool) :
    Refines v { sym with pfacts := ⟨ek, fa.ta, fa.va, fa.tb, fa.vb, fa.hta, fa.htb⟩ :: sym.pfacts }
      { c with pc := npc, trace := c.trace ++ [(c.pc, b)] } := by
  refine ⟨hr.regsOk, hr.flagsOk, ?_, hr.freshOk, hr.flagFreshOk, ?_⟩
  · intro f hm; cases hm with
    | head => unfold CmpFact.holds; dsimp only; rw [← hca, ← hcb]; exact hcmp
    | tail _ h => exact hr.factsOk f h
  · intro f hm; cases hm with
    | head => exact hr.flagFreshOk fa hfl
    | tail _ h => exact hr.factsFreshOk f h

/-- Key Theorem 4: Total correctness + exact return-value equality (`c'.regs 0 = want`)
    for every concrete state refining a `CfgProof`-verified symbolic state. -/
theorem cfgProof_sound {prog : Prog} {want pc : Nat} {sym : SymAbs}
    (hp : CfgProof prog want pc sym) :
    ∀ v c, c.pc = pc → Refines v sym c →
      ∃ c', RunsTo prog c c' ∧ c'.regs 0 = want := by
  induction hp with
  | retOk hret htag hval _ =>
    intro v c hpc hr; subst hpc
    refine ⟨c, RunsTo.ret hret, ?_⟩
    have h0 := hr.regsOk 0; rw [htag, hval] at h0; simp only [valOf, ↓reduceIte] at h0; omega
  | stepStraight hfetch hsym _ ih =>
    intro v c hpc hr; subst hpc
    obtain ⟨v1, c1, hc1, hr1⟩ := (symStep_sound hsym).1 v c hr
    obtain ⟨c2, hrun, hres⟩ := ih v1 c1 (stepConcrete_pc hsym hc1) hr1
    exact ⟨c2, RunsTo.step hfetch hc1 hrun, hres⟩
  | @branchBothLive pc kind tgt fall sym fa hfetch hk hfl _ _ _ iht ihf =>
    intro v c hpc hr; subst hpc
    obtain ⟨ca, cb, hcf, hca, hcb⟩ := hr.flagsOk _ hfl
    cases htake : condEval kind ca cb with
    | true =>
      have hcmp := (condEval_true_iff hk).mp htake
      have hs : stepConcrete (.branch kind tgt fall) c = some { c with pc := tgt, trace := c.trace ++ [(c.pc, true)] } := by
        simp [stepConcrete, hcf, htake]
      obtain ⟨c2, hrun, hres⟩ := iht v _ rfl (refines_push_fact hr hfl hca hcb hcmp tgt true)
      exact ⟨c2, RunsTo.step hfetch hs hrun, hres⟩
    | false =>
      have hcmp := (condEval_false_iff hk).mp htake
      have hs : stepConcrete (.branch kind tgt fall) c = some { c with pc := fall, trace := c.trace ++ [(c.pc, false)] } := by
        simp [stepConcrete, hcf, htake]
      obtain ⟨c2, hrun, hres⟩ := ihf v _ rfl (refines_push_fact hr hfl hca hcb hcmp fall false)
      exact ⟨c2, RunsTo.step hfetch hs hrun, hres⟩
  | @branchDeadTaken pc kind tgt fall sym fa hfetch hk hfl _ hdt _ ihf =>
    intro v c hpc hr; subst hpc
    obtain ⟨ca, cb, hcf, hca, hcb⟩ := hr.flagsOk _ hfl
    cases htake : condEval kind ca cb with
    | true =>
      exact False.elim (branch_dead_unreachable hr hfl hdt hcf ((condEval_true_iff hk).mp htake))
    | false =>
      have hcmp := (condEval_false_iff hk).mp htake
      have hs : stepConcrete (.branch kind tgt fall) c = some { c with pc := fall, trace := c.trace ++ [(c.pc, false)] } := by
        simp [stepConcrete, hcf, htake]
      obtain ⟨c2, hrun, hres⟩ := ihf v _ rfl (refines_push_fact hr hfl hca hcb hcmp fall false)
      exact ⟨c2, RunsTo.step hfetch hs hrun, hres⟩
  | @branchDeadFall pc kind tgt fall sym fa hfetch hk hfl _ _ hdf iht =>
    intro v c hpc hr; subst hpc
    obtain ⟨ca, cb, hcf, hca, hcb⟩ := hr.flagsOk _ hfl
    cases htake : condEval kind ca cb with
    | true =>
      have hcmp := (condEval_true_iff hk).mp htake
      have hs : stepConcrete (.branch kind tgt fall) c = some { c with pc := tgt, trace := c.trace ++ [(c.pc, true)] } := by
        simp [stepConcrete, hcf, htake]
      obtain ⟨c2, hrun, hres⟩ := iht v _ rfl (refines_push_fact hr hfl hca hcb hcmp tgt true)
      exact ⟨c2, RunsTo.step hfetch hs hrun, hres⟩
    | false =>
      exact False.elim (branch_dead_unreachable hr hfl hdf hcf ((condEval_false_iff hk).mp htake))
  | @branchBothDead pc kind tgt fall sym fa _ hk hfl _ hdt hdf =>
    intro v c hpc hr; subst hpc
    obtain ⟨ca, cb, hcf, _, _⟩ := hr.flagsOk _ hfl
    cases htake : condEval kind ca cb with
    | true =>
      exact False.elim (branch_dead_unreachable hr hfl hdt hcf ((condEval_true_iff hk).mp htake))
    | false =>
      exact False.elim (branch_dead_unreachable hr hfl hdf hcf ((condEval_false_iff hk).mp htake))

theorem cleanAgree_push_fact {sym : SymAbs} {c1 c2 : CState}
    (hag : CleanAgree sym c1 c2) (f : CmpFact) (npc : Nat) (b : Bool) :
    CleanAgree { sym with pfacts := f :: sym.pfacts }
      { c1 with pc := npc, trace := c1.trace ++ [(c1.pc, b)] }
      { c2 with pc := npc, trace := c2.trace ++ [(c2.pc, b)] } :=
  ⟨rfl, by simp [hag.pcEq, hag.traceEq], hag.regsClean, hag.flagsClean⟩

/-- Key Theorem 5: Two-run trace noninterference — any two concrete states refining `sym`
    and agreeing on all trace-clean inputs terminate with identical branch traces and `want`. -/
theorem cfgProof_trace_noninterference {prog : Prog} {want pc : Nat} {sym : SymAbs}
    (hp : CfgProof prog want pc sym) :
    ∀ v1 v2 c1 c2, c1.pc = pc → Refines v1 sym c1 → Refines v2 sym c2 → CleanAgree sym c1 c2 →
      ∃ c1' c2', RunsTo prog c1 c1' ∧ RunsTo prog c2 c2' ∧
        c1'.trace = c2'.trace ∧ c1'.regs 0 = want ∧ c2'.regs 0 = want := by
  induction hp with
  | retOk hret htag hval _ =>
    intro v1 v2 c1 c2 hpc hr1 hr2 hag
    have hpc2 : c2.pc = _ := hag.pcEq.symm.trans hpc
    have h01 := hr1.regsOk 0; rw [htag, hval] at h01; simp only [valOf, ↓reduceIte] at h01
    have h02 := hr2.regsOk 0; rw [htag, hval] at h02; simp only [valOf, ↓reduceIte] at h02
    exact ⟨c1, c2, RunsTo.ret (hpc ▸ hret), RunsTo.ret (hpc2 ▸ hret), hag.traceEq, by omega, by omega⟩
  | stepStraight hfetch hsym _ ih =>
    intro v1 v2 c1 c2 hpc hr1 hr2 hag
    have hpc2 : c2.pc = _ := hag.pcEq.symm.trans hpc
    obtain ⟨v1a, c1a, hc1a, hr1a⟩ := (symStep_sound hsym).1 v1 c1 hr1
    obtain ⟨v2a, c2a, hc2a, hr2a⟩ := (symStep_sound hsym).1 v2 c2 hr2
    have hag' := (symStep_sound hsym).2 c1 c2 c1a c2a hag hc1a hc2a
    have hpc1a : c1a.pc = nextPcOf _ _ := hpc ▸ stepConcrete_pc hsym hc1a
    obtain ⟨c1', c2', hrun1, hrun2, htr, hw1, hw2⟩ := ih v1a v2a c1a c2a hpc1a hr1a hr2a hag'
    exact ⟨c1', c2', RunsTo.step (hpc ▸ hfetch) hc1a hrun1, RunsTo.step (hpc2 ▸ hfetch) hc2a hrun2, htr, hw1, hw2⟩
  | @branchBothLive pc kind tgt fall sym fa hfetch hk hfl hcl _ _ iht ihf =>
    intro v1 v2 c1 c2 hpc hr1 hr2 hag
    have hpc2 : c2.pc = _ := hag.pcEq.symm.trans hpc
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
      exact ⟨c1', c2', RunsTo.step (hpc ▸ hfetch) hs1 hrun1, RunsTo.step (hpc2 ▸ hfetch) hs2 hrun2, htr, hw1, hw2⟩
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
      exact ⟨c1', c2', RunsTo.step (hpc ▸ hfetch) hs1 hrun1, RunsTo.step (hpc2 ▸ hfetch) hs2 hrun2, htr, hw1, hw2⟩
  | @branchDeadTaken pc kind tgt fall sym fa hfetch hk hfl hcl hdt _ ihf =>
    intro v1 v2 c1 c2 hpc hr1 hr2 hag
    have hpc2 : c2.pc = _ := hag.pcEq.symm.trans hpc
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
      exact ⟨c1', c2', RunsTo.step (hpc ▸ hfetch) hs1 hrun1, RunsTo.step (hpc2 ▸ hfetch) hs2 hrun2, htr, hw1, hw2⟩
  | @branchDeadFall pc kind tgt fall sym fa hfetch hk hfl hcl _ hdf iht =>
    intro v1 v2 c1 c2 hpc hr1 hr2 hag
    have hpc2 : c2.pc = _ := hag.pcEq.symm.trans hpc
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
      exact ⟨c1', c2', RunsTo.step (hpc ▸ hfetch) hs1 hrun1, RunsTo.step (hpc2 ▸ hfetch) hs2 hrun2, htr, hw1, hw2⟩
    | false =>
      exact False.elim (branch_dead_unreachable hr1 hfl hdf hcf1 ((condEval_false_iff hk).mp htake))
  | @branchBothDead pc kind tgt fall sym fa _ hk hfl _ hdt hdf =>
    intro v1 v2 c1 c2 _ hr1 _ _
    obtain ⟨ca, cb, hcf1, _, _⟩ := hr1.flagsOk _ hfl
    cases htake : condEval kind ca cb with
    | true =>
      exact False.elim (branch_dead_unreachable hr1 hfl hdt hcf1 ((condEval_true_iff hk).mp htake))
    | false =>
      exact False.elim (branch_dead_unreachable hr1 hfl hdf hcf1 ((condEval_false_iff hk).mp htake))

/-- Iterated partial step function for well-founded loop termination. -/
def iterStep {S : Type} (step : S → Option S) : Nat → Option S → Option S
  | 0, o => o
  | n + 1, o => iterStep step n (o.bind step)

/-- Key Theorem 6: Well-founded loop termination under strict `Nat` measure decrease
    (mirroring `cfg_verify_spec.ode::step_place` `rval < prev`). -/
theorem loop_terminates_of_decrease
    {S : Type} (step : S → Option S) (meas : S → Nat) (done : S → Prop)
    (hstep : ∀ s, done s ∨ ∃ s', step s = some s' ∧ meas s' < meas s) :
    ∀ s, ∃ n s', iterStep step n (some s) = some s' ∧ done s' := by
  have go : ∀ m : Nat, ∀ s : S, meas s = m → ∃ n s', iterStep step n (some s) = some s' ∧ done s' :=
    Nat.lt_wfRel.wf.fix (fun k ih s hm => by
      rcases hstep s with hdone | ⟨s', hs', hlt⟩
      · exact ⟨0, s, rfl, hdone⟩
      · rw [hm] at hlt
        obtain ⟨n, s'', hn, hdone''⟩ := ih (meas s') hlt s' rfl
        exact ⟨n + 1, s'', by simp [iterStep, hs', hn], hdone''⟩)
  intro s
  exact go (meas s) s rfl

/-- Single bound-tightening step mirroring `cfg_verify_spec.ode::scan_bnd_step`
    for variable `vid` over a recorded `CmpFact`. -/
def scanBndStep (vid : Nat) (f : CmpFact) (cur : Nat × Nat) : Nat × Nat :=
  let (lo, hi) := cur
  if f.ta = 1 ∧ f.va = vid ∧ f.tb = 0 then
    match f.kind with
    | 1 => (max lo f.vb, min hi f.vb)
    | 3 => if f.vb = 0 then (1, 0) else (lo, min hi (f.vb - 1))
    | 4 => (lo, min hi f.vb)
    | 5 => if f.vb ≥ M32 - 1 then (1, 0) else (max lo (f.vb + 1), hi)
    | 6 => (max lo f.vb, hi)
    | _ => (lo, hi)
  else if f.ta = 0 ∧ f.tb = 1 ∧ f.vb = vid then
    match f.kind with
    | 1 => (max lo f.va, min hi f.va)
    | 3 => if f.va ≥ M32 - 1 then (1, 0) else (max lo (f.va + 1), hi)
    | 4 => (max lo f.va, hi)
    | 5 => if f.va = 0 then (1, 0) else (lo, min hi (f.va - 1))
    | 6 => (lo, min hi f.va)
    | _ => (lo, hi)
  else (lo, hi)

/-- Sound interval `[lo, hi]` inferred from `pfacts` for `vid`
    (mirroring `cfg_verify_spec.ode::scan_var_bounds`). -/
def scanVarBounds (vid : Nat) (pfacts : List CmpFact) : Nat × Nat :=
  pfacts.foldl (fun cur f => scanBndStep vid f cur) (0, M32 - 1)

private theorem scanBndStep_sound {v : Nat → Int} {vid : Nat} {f : CmpFact} {lo hi : Nat}
    (hrng : 0 ≤ v vid ∧ v vid < (M32 : Int))
    (hcur : (lo : Int) ≤ v vid ∧ v vid ≤ (hi : Int))
    (hf : f.holds v) :
    let (lo', hi') := scanBndStep vid f (lo, hi)
    (lo' : Int) ≤ v vid ∧ v vid ≤ (hi' : Int) := by
  have hM : (M32 : Int) = 4294967296 := rfl
  unfold scanBndStep
  by_cases h1 : f.ta = 1 ∧ f.va = vid ∧ f.tb = 0
  · simp only [h1, and_self, ↓reduceIte]
    have hf' : cmpHolds f.kind (v vid) (f.vb : Int) := by
      unfold CmpFact.holds at hf
      simp only [valOf, h1.1, h1.2.1, h1.2.2, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hf
      exact hf
    cases hk : f.kind with
    | zero => exact hcur
    | succ k =>
      cases k with
      | zero => simp [hk, cmpHolds] at hf' ⊢; omega
      | succ k =>
        cases k with
        | zero => exact hcur
        | succ k =>
          cases k with
          | zero =>
            simp [hk, cmpHolds] at hf' ⊢
            split <;> omega
          | succ k =>
            cases k with
            | zero => simp [hk, cmpHolds] at hf' ⊢; omega
            | succ k =>
              cases k with
              | zero =>
                simp [hk, cmpHolds] at hf' ⊢
                split <;> (unfold M32 at *; omega)
              | succ k =>
                cases k with
                | zero => simp [hk, cmpHolds] at hf' ⊢; omega
                | succ _ => exact hcur
  · simp only [h1, ↓reduceIte]
    by_cases h2 : f.ta = 0 ∧ f.tb = 1 ∧ f.vb = vid
    · simp only [h2, and_self, ↓reduceIte]
      have hf' : cmpHolds f.kind (f.va : Int) (v vid) := by
        unfold CmpFact.holds at hf
        simp only [valOf, h2.1, h2.2.1, h2.2.2, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hf
        exact hf
      cases hk : f.kind with
      | zero => exact hcur
      | succ k =>
        cases k with
        | zero => simp [hk, cmpHolds] at hf' ⊢; omega
        | succ k =>
          cases k with
          | zero => exact hcur
          | succ k =>
            cases k with
            | zero =>
              simp [hk, cmpHolds] at hf' ⊢
              split <;> (unfold M32 at *; omega)
            | succ k =>
              cases k with
              | zero => simp [hk, cmpHolds] at hf' ⊢; omega
              | succ k =>
                cases k with
                | zero =>
                  simp [hk, cmpHolds] at hf' ⊢
                  split <;> omega
                | succ k =>
                  cases k with
                  | zero => simp [hk, cmpHolds] at hf' ⊢; omega
                  | succ _ => exact hcur
    · simp only [h2, ↓reduceIte]; exact hcur

/-- Key Theorem 7: Soundness of `scanVarBounds`: whenever all recorded `pfacts` hold
    under `v` and `0 ≤ v vid < 2^32`, the scanned interval `[lo, hi]` genuinely brackets `v vid`,
    justifying non-wrapping `ADD`/`SUB` equality emission (`hiA + hiB < 2^32` / `loA ≥ hiB`). -/
theorem scanVarBounds_sound {v : Nat → Int} {vid : Nat} {pfacts : List CmpFact}
    (hrng : 0 ≤ v vid ∧ v vid < (M32 : Int))
    (hfacts : ∀ f ∈ pfacts, f.holds v) :
    let (lo, hi) := scanVarBounds vid pfacts
    (lo : Int) ≤ v vid ∧ v vid ≤ (hi : Int) := by
  unfold scanVarBounds
  have go : ∀ (fs : List CmpFact) (cur : Nat × Nat),
      ((cur.1 : Int) ≤ v vid ∧ v vid ≤ (cur.2 : Int)) →
      (∀ f ∈ fs, f.holds v) →
      let r := fs.foldl (fun c f => scanBndStep vid f c) cur
      (r.1 : Int) ≤ v vid ∧ v vid ≤ (r.2 : Int) := by
    intro fs
    induction fs with
    | nil => intro cur hcur _; exact hcur
    | cons f rest ih =>
      intro cur hcur hf
      exact ih (scanBndStep vid f cur)
        (scanBndStep_sound hrng hcur (hf f (List.mem_cons_self ..)))
        (fun g hg => hf g (List.mem_cons_of_mem _ hg))
  exact go pfacts (0, M32 - 1) ⟨hrng.1, by unfold M32 at *; omega⟩ hfacts

/-- Key Theorem 8: Soundness of `cfg_verify_spec.ode::step_cmp_ri` inline offset folding:
    for all 6 comparison kinds `1..6`, all `x < 2^32`, `im < 2^32`, and non-wrapping offsets `om`,
    folding `(x + om) cmp im` and `(x - om) cmp im` preserves `condEval kind` identically. -/
theorem cmpRiOffset_sound {kind x om im : Nat} (hk : 1 ≤ kind ∧ kind ≤ 6)
    (hx : x < M32) :
    (condEval kind (x + om) im =
      if im ≥ om then condEval kind x (im - om) else condEval kind 1 0) ∧
    (x ≥ om → condEval kind (x - om) im =
      if im + om < M32 then condEval kind x (im + om) else condEval kind 0 1) := by
  constructor
  · by_cases hge : im ≥ om
    · simp only [hge, ↓reduceIte]
      match kind with
      | 1 | 2 | 3 | 4 | 5 | 6 => simp [condEval]; try omega
      | 0 | _ + 7 => omega
    · simp only [hge, ↓reduceIte]
      match kind with
      | 1 | 2 | 3 | 4 | 5 | 6 => simp [condEval]; try omega
      | 0 | _ + 7 => omega
  · intro hxge
    by_cases hlt : im + om < M32
    · simp only [hlt, ↓reduceIte]
      match kind with
      | 1 | 2 | 3 | 4 | 5 | 6 => simp [condEval]; try omega
      | 0 | _ + 7 => omega
    · simp only [hlt, ↓reduceIte]
      match kind with
      | 1 | 2 | 3 | 4 | 5 | 6 => simp [condEval]; try omega
      | 0 | _ + 7 => omega

/-- Key Theorem 9: Soundness of inductive loop-head verification
    (`cfg_verify_spec.ode::step_loop_enter` + `step_loop_back`):
    given a loop-head invariant `Inv : CState → Prop`, a loop continuation guard `cond : CState → Bool`,
    a single-iteration body transition `body : CState → CState`, and a natural measure `meas : CState → Nat`:
    if `Inv c0` holds at loop entry and every continuing iteration (`Inv c ∧ cond c = true`) preserves
    `Inv (body c)` while strictly decreasing `meas (body c) < meas c`, then executing `body` from `c0`
    terminates in `k ≤ meas c0` iterations at an exit state `cExit` satisfying `Inv cExit ∧ cond cExit = false`. -/
def iterBody (body : CState → CState) : Nat → CState → CState
  | 0, c => c
  | k + 1, c => iterBody body k (body c)

theorem loopInvariant_sound
    (Inv : CState → Prop) (cond : CState → Bool) (body : CState → CState) (meas : CState → Nat)
    (hstep : ∀ c, Inv c → cond c = true → Inv (body c) ∧ meas (body c) < meas c) :
    ∀ c0, Inv c0 → ∃ k ≤ meas c0,
      Inv (iterBody body k c0) ∧ cond (iterBody body k c0) = false := by
  have hgo : ∀ m c, meas c ≤ m → Inv c →
      ∃ k ≤ meas c, Inv (iterBody body k c) ∧ cond (iterBody body k c) = false := by
    intro m
    induction m with
    | zero =>
      intro c hm hi
      cases hc : cond c with
      | false => exact ⟨0, Nat.zero_le _, hi, hc⟩
      | true =>
        have hlt := (hstep c hi hc).2
        omega
    | succ m ih =>
      intro c hm hi
      cases hc : cond c with
      | false => exact ⟨0, Nat.zero_le _, hi, hc⟩
      | true =>
        obtain ⟨hi', hlt⟩ := hstep c hi hc
        obtain ⟨k, hkle, hex, hcf⟩ := ih (body c) (by omega) hi'
        exact ⟨k + 1, by omega, hex, hcf⟩
  intro c0 hi0
  exact hgo (meas c0) c0 (Nat.le_refl _) hi0

end CfgModel
