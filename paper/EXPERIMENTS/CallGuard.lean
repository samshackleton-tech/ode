import SoundTop

/-! The guard of a scalar promise. A common symbolic state can describe
both zero and a value greater than one. Can the verifier use a return
expression beginning with a test of this argument against zero? -/
namespace CallGuard
open Ode Arithmetic

/-- Witness the facts used by the comparison. -/
def Admits (s : Sym) (x : Row) (n : Nat) : Prop :=
  ∃ ctx st ρ, (∀ f ∈ s.facts, f.holds ρ) ∧ (∀ f ∈ s.spec, f.holds ctx st ρ) ∧ ev ρ x = n

variable {s : Sym} {x : Row} {n : Nat} {items : Items}

/-- With zero and a positive input still possible, equality is available
exactly when the verifier can already see both bit bounds. It then
represents the truth value by a row instead of choosing one ordering. -/
theorem mixed (a : Admits s x 0) (b : Admits s x n) (pos : 0 < n) {out} :
    sbin "==" s x (Lin.const 0) items = .ok out ↔
      isBit s.facts x = true ∧ out = ((.bit (Lin.sub (Lin.const 1) x), s), items) := by
  obtain ⟨_, _, α, left, spec, zero⟩ := a
  obtain ⟨_, _, β, right, _, high⟩ := b
  have ne : hasNeq s.spec x (Lin.const 0) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact hasNeq_sound h spec (by rw [ev_const, zero]; rfl)
  have varies : constOf s.facts x = none := by
    cases k : constOf s.facts x with
    | none => rfl
    | some v =>
      have := constOf_sound k α left
      have := constOf_sound k β right
      omega
  have test : bitCmp s.facts "==" x (Lin.const 0) =
      if isBit s.facts x then some (Lin.sub (Lin.const 1) x) else none := by
    simp [bitCmp, show Lin.isConst (Lin.const 0) = some 0 from rfl, varies]
  cases bit : isBit s.facts x with
  | true =>
    simp [sbin, ne, test, bit]
    exact ⟨V.pure_ok, fun eq => by subst out; rfl⟩
  | false =>
    simp only [Bool.false_eq_true, false_and, iff_false]
    intro ok
    simp [sbin, ne, test, bit] at ok
    obtain ⟨order, _, cmp, _⟩ := V.bind_ok ok
    have l := compare_sound cmp α left
    have r := compare_sound cmp β right
    simp only [zero, high, ev_const] at l r
    cases order with
    | lt => have := l.1 rfl; omega
    | eq => have := r.2.1 rfl; omega
    | gt => have := l.2.2 rfl; omega

theorem guard (a : Admits s x 0) (b : Admits s x n) (large : 1 < n)
    {out} (ok : sbin "==" s x (Lin.const 0) items = .ok out) : False := by
  have bit := ((mixed a b (by omega)).mp ok).1
  obtain ⟨_, _, β, facts, _, high⟩ := b
  have := isBit_sound bit facts
  omega

variable {ctx : Ctx} {arm : Bool} {stack : Nat} {yes no : SExpr}

def choose (yes no : SExpr) : SExpr :=
  .ifx (.bin "==" (.name "a0") (.num 0)) yes no

/-- Neither branch matters. It is the guard itself that stops the proof. -/
theorem expression (a : Admits s x 0) (b : Admits s x n) (large : 1 < n)
    {env out} (ok : sevalAssume ctx env s (choose yes no) items = .ok out)
    (binding : env.lookup "a0" = some (.lin x)) : False := by
  simp only [choose, sevalAssume, sevalWith, binding] at ok
  obtain ⟨_, _, condition, _⟩ := V.bind_ok ok
  change withMeta ctx s (sbin "==" s x (Lin.const 0)) items = .ok _ at condition
  exact guard a b large (withMeta_ok condition)

/-- Fresh columns for scratch registers need only word values here.
Copy the old values to witness consistency, not as a claim about what
the supplier preserves. -/
theorem fresh {origin st : State} {ρ : Nat → Int} {r : Nat}
    (h : Holds ctx origin ρ s st) (wf : WF ctx s) (bound : r < ctx.nreg)
    (c : Contract) (sp : Int) : Admits (s.afterCall c sp) (s.reg r) (st.reg r) := by
  have h' := h.agree wf (afterRho_agree c.regs s.nvars ρ st)
  refine ⟨ctx, origin, _, ?_, h'.spec, (h'.reg r bound).symm⟩
  intro f mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨l, hl, hf⟩ := List.mem_flatten.mp mem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    have val := afterRho_new c.regs s.nvars ρ st (scratch_lt hj)
    have small := h.small j
    unfold M64 at small
    simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with rfl | rfl
    · rw [holds_iff, ev_var, val]; omega
    · rw [holds_iff, ev_sub, ev_const, ev_var, val]; simp only [top]; omega
  · exact h'.facts f mem

def arg (arm : Bool) : Nat := if arm then 0 else 7

def scalar (arm : Bool) (stack : Nat) (e : SExpr) : Contract :=
  { args := [("a0", .number)], arm64 := arm, returns := some e,
    stack := stack, hidden := ["a0"] }

/-- The verifier's own interpretation admits a state with this argument. -/
def Input (ctx : Ctx) (s : Sym) (arm : Bool) (n : Nat) : Prop :=
  ∃ origin ρ st, Holds ctx origin ρ s st ∧ WF ctx s ∧ st.reg (arg arm) = n

theorem Input.keep {s' : Sym} {advice fuel rest} (a : Input ctx s arm n)
    (ok : symKnow advice fuel s items = .ok (s', rest)) : Input ctx s' arm n := by
  obtain ⟨o, ρ, st, h, wf, value⟩ := a
  have k := symKnow_sound fuel ok h wf
  exact ⟨o, ρ, st, k.holds, k.wf, value⟩

theorem Input.after (a : Input ctx s arm n) (c : Contract) (sp : Int) :
    Admits (s.afterCall c sp) (s.reg (arg arm)) n := by
  obtain ⟨o, ρ, st, h, wf, rfl⟩ := a
  have bound : arg arm < ctx.nreg := by
    unfold arg Ctx.nreg Contract.regs; split <;> split <;> decide
  exact fresh h wf bound c sp

theorem invoke (a : Input ctx s arm 0) (b : Input ctx s arm n) (large : 1 < n)
    {out} {name : String}
    (ok : symCall ctx s name (scalar arm stack (choose yes no)) items = .ok out) : False := by
  let c := scalar arm stack (choose yes no)
  have plain : symCall' ctx s c = symCallPlain ctx s c := by cases arm <;> rfl
  have env : calleeEnv ctx c s c.args c.argRegs = some [("a0", .lin (s.reg (arg arm)))] := by
    cases arm <;> rfl
  have ret : c.returns = some (choose yes no) := rfl
  unfold symCall at ok
  obtain ⟨_, _, _, ok⟩ := V.bind_ok ok
  obtain ⟨_, _, step, _⟩ := V.bind_ok ok
  rw [plain] at step
  cases pos : s.sp with
  | none => simp only [symCallPlain, pos] at step; exact refuse_ok step
  | some sp =>
    simp only [symCallPlain, pos, env] at step
    split at step
    · exact refuse_ok step
    obtain ⟨_, _, _, retOk⟩ := V.bind_ok step
    have wide : c.retBelow = none := rfl
    simp only [assumeCallRet, ret, env, retBoundFacts, wide, List.nil_append] at retOk
    obtain ⟨_, _, evOk, _⟩ := V.bind_ok retOk
    with_reducible
      apply expression (yes := yes) (no := no) (a.after c sp) (b.after c sp) large evOk
    rfl

private theorem direct {i : Instr} {dep : String} {c : Contract} {out}
    (hit : callTarget i = some dep) (known : ctx.callees.lookup dep = some c)
    (ok : symNext ctx s i items = .ok out) :
    ∃ it t next result, symKnow (ctx.advice.call · c) KNOWN s it = .ok (t, next) ∧
      symCall ctx t dep c next = .ok result := by
  have step := symNext_body ok
  simp only [symNextBody, hit, known] at step
  split at step
  · exact (refuse_ok step).elim
  obtain ⟨_, _, _, step⟩ := V.bind_ok step
  obtain ⟨_, _, extra, step⟩ := V.bind_ok step
  obtain ⟨_, _, call, _⟩ := V.bind_ok step
  exact ⟨_, _, _, _, extra, call⟩

/-- No proof suffix can get through this ordinary call, even with
extra facts supplied and proved at the call itself. -/
theorem stop (a : Input ctx s arm 0) (b : Input ctx s arm n) (large : 1 < n)
    {i : Instr} {dep : String} (site : callTarget i = some dep)
    (find : ctx.callees.lookup dep = some (scalar arm stack (choose yes no)))
    {out} (ok : symNext ctx s i items = .ok out) : False := by
  obtain ⟨_, _, _, _, extra, call⟩ := direct site find ok
  with_reducible
    exact invoke (stack := stack) (yes := yes) (no := no)
      (a.keep extra) (b.keep extra) large call

end CallGuard

#print axioms CallGuard.mixed
#print axioms CallGuard.guard
#print axioms CallGuard.expression
#print axioms CallGuard.fresh
#print axioms CallGuard.Input.keep
#print axioms CallGuard.Input.after
#print axioms CallGuard.invoke
#print axioms CallGuard.stop
