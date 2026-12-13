import DelayStack
import LengthCases

/-! What a successful local judgment must exclude. -/
namespace DelayCases
open Ode CallRuns DelayCode DelayCaller DelayStack CallPath LengthCases
open HelperDelivery (start)

variable {p : Program} {arm : Bool} {dep : String} {x y : State}

private def straight (p : Program) (dep : String) : Nat → List Instr → Prop
  | pc, [] => ∃ i, p.code.lookup pc = some i ∧ callTarget i = some dep
  | pc, i :: rows => p.code.lookup pc = some i ∧ callTarget i = none ∧
    tailTarget i = none ∧ shape i.effect = .plain ∧ pc < i.next ∧ straight p dep i.next rows

private def run (p : Program) (rows : List Instr) (x : State) :=
  line p Perm.all rows x (fun _ _ => 0)

private theorem next {rows : List Instr} {i : Instr} (h : run p (i :: rows) x = some y) :
    ∃ z : State, execP Perm.all p i (fun _ => 0) x.plain = some (.next z.plain) ∧ run p rows z = some y := by
  simp only [run, line] at h
  obtain ⟨z,step,more⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨z,?_,more⟩
  unfold advance at step
  split at step
  next v did =>
    split at step
    · cases step
      rw [exec_plain] at did ⊢
      cases h : exec Perm.all p i (fun _ => 0) x with
      | none => rw [h] at did; cases did
      | some out =>
        rw [h, Option.map_some] at did
        obtain ⟨_, rfl, rfl⟩ := outcome_next (Option.some.inj did)
        rfl
    · cases step
  next => cases step

private theorem pair {rows : List Instr} {pc : Nat} {a b : State}
    (path : straight p dep pc rows) (left : run p rows x = some a) (right : run p rows y = some b)
    (zero : a.reg (CallGuard.arg arm) = 0) (big : 1 < b.reg (CallGuard.arg arm)) :
    Pair p arm dep pc x.plain y.plain := by
  induction rows generalizing pc x y with
  | nil =>
    obtain ⟨i, hit, call⟩ := path
    cases Option.some.inj left
    cases Option.some.inj right
    exact .site hit call zero big
  | cons i rows ih =>
    obtain ⟨hit,nc,nt,kind,grow,rest⟩ := path
    obtain ⟨_,one,l⟩ := next left
    obtain ⟨_,two,r⟩ := next right
    exact .next hit nc nt kind grow one two (ih rest l r)

theorem arguments {n : Nat} (body : p.code = code arm dep) (fit : p.fits)
    (big : 1 < n) (small : n < M64) :
    Pair p arm dep 0 (start arm p 0).plain (start arm p n).plain := by
  have path : straight p dep 0 (front arm) := by
    cases arm <;> simp only [front, ↓reduceIte, Bool.false_eq_true, straight,body]
    · repeat' apply And.intro
      all_goals first | rfl | decide | exact ⟨transfer false dep,rfl,DelayCode.target⟩
    · repeat' apply And.intro
      all_goals first | rfl | decide | exact ⟨transfer true dep,rfl,DelayCode.target⟩
  have visit (k : Nat) (h : k < M64) :
      run p (front arm) (start arm p k) = some (before p arm (start arm p k)) :=
    opening (domain fit h) (fun _ _ _ => rfl) _
  apply pair path (visit 0 (by decide)) (visit n small)
  · cases arm <;> rfl
  · cases arm <;> exact big

/-- To rule out a local deduction it suffices to consider one particular
start per length. We ask only that the deduction admit these starts. -/
def Covers (arm : Bool) (dep : String) (a : Nat → Prop) :=
  ∃ (ctx : Ctx) (items : List Item) (p : Program),
    ctx.code = code arm dep ∧ ctx.pieces = [] ∧ ctx.contract.valArrays = [] ∧
    ctx.callees.lookup dep = some (count arm) ∧ p.code = ctx.code ∧ p.fits ∧
    (∀ n, n < M64 → a n → ctx.contract.pre p (start arm p n)) ∧ verdict ctx items = none

theorem excludes {a : Nat → Prop} (h : Covers arm dep a) (zero : a 0)
    (n : Nat) (hn : n < M64) (yes : a n) : n ≤ 1 := by
  obtain ⟨ctx, items, p, shape, pieces, arrays, find, code, fit, pre, ok⟩ := h
  apply Nat.le_of_not_gt
  intro big
  exact CallPath.denied code pieces arrays find (pre 0 (by decide) zero) (pre n hn yes)
    (arguments (code.trans shape) fit big hn) items ok

/-- No interval assumption. Each deduction can have its own proof items,
annotations, other imports and definitions. The two sets may be smaller
than the domains their deductions admit. -/
theorem forced {a : Bool → Nat → Prop} (localProofs : ∀ i, Covers arm dep (a i))
    (connected : TraceCover.Connected (lengths M64 a)) : ∃ i, Exact M64 a i :=
  LengthCases.unique (by decide) (fun i => excludes (localProofs i)) connected

end DelayCases

#print axioms DelayCases.arguments
#print axioms DelayCases.excludes
#print axioms DelayCases.forced
