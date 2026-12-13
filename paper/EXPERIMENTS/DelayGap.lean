import DelayService

/-! Use the same prologue proof twice: first to enter the supplier, then
to identify the two inputs the verifier has to handle together. -/

namespace DelayGap
open Ode CallRuns DelayCode DelayStack DelayCaller

variable {p : Program} {arm : Bool} {dep : String} {x y a : State}

private def plainTo (last : Nat) : Nat → List Instr → Prop
  | pc, [] => pc = last
  | pc, i :: more => callTarget i = none ∧ tailTarget i = none ∧
      shape i.effect = .plain ∧ pc < i.next ∧ plainTo last i.next more

private theorem first {perm : Perm} {us : Choices} {i : Instr} {more : List Instr}
    (pass : line p perm (i :: more) x us = some a) :
    ∃ t, execP perm p i (us 0) x.plain = some (.next t) ∧ t.rip = p.base + i.next ∧
      line p perm more t (fun j => us (j+1)) = some a := by
  rw [line] at pass
  obtain ⟨t, withPc, rest⟩ := Option.bind_eq_some_iff.mp pass
  unfold advance at withPc
  split at withPc
  next v did =>
    split at withPc
    next pc => cases withPc; exact ⟨_, did, pc, rest⟩
    next => cases withPc
  next => cases withPc

private theorem lookup {pc : Nat} {i : Instr}
    (hit : p.fetch (p.base+pc) = some i) : p.code.lookup pc = some i := by
  simpa [Program.fetch, show ¬ p.base+pc < p.base by omega] using hit

private theorem forward {rows : List Instr} {pc : Nat} {px py : Perm}
    (haveRows : Has p (p.base + pc) rows) (straight : plainTo (site arm) pc rows)
    (pa : x.rip = p.base+pc) (pb : y.rip = p.base+pc)
    (both : ∃ a b, line p px rows x (fun _ _ => 0) = some a ∧
      line p py rows y (fun _ i => i+1) = some b ∧ point p arm dep px py 0 (site arm) a b = true) :
    point p arm dep px py rows.length pc x y = true := by
  obtain ⟨a, b, left, right, stop⟩ := both
  induction rows generalizing pc x y with
  | nil =>
    have loc : pc = site arm := straight
    cases Option.some.inj left
    cases Option.some.inj right
    rw [loc]; exact stop
  | cons i rest ih =>
    obtain ⟨nc, nt, kind, grow, tail⟩ := straight
    obtain ⟨u, xa, nowA, moreA⟩ := first left
    obtain ⟨v, yb, nowB, moreB⟩ := first right
    have all := ih haveRows.2 tail nowA nowB moreA moreB
    simp only [List.length_cons, point, lookup haveRows.1, kind, pa, pb, nc, nt, xa, yb]
    simp [grow, all]

open HelperDelivery (start)

theorem witnessed (code : Parts p arm dep) (fit : p.fits) : witness arm dep p = true := by
  have openingAt (n : Nat) (small : n < M64) (us : Choices) :=
    opening (domain (arm := arm) fit small) (access arm (start arm p n)).2 us
  have plain : plainTo (site arm) 0 (front arm) := by
    cases arm <;> simp only [plainTo, front, ↓reduceIte, Bool.false_eq_true] <;>
      repeat' first | apply And.intro | rfl | decide
  simp only [witness, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr (fun i m => decide_eq_true (fit i m)), ?_⟩
  rw [show (if arm then 5 else 3) = (front arm).length by cases arm <;> rfl]
  apply forward code.opening plain rfl rfl
  rw [openingAt 0 (by decide), openingAt 2 (by decide)]
  refine ⟨_, _, rfl, rfl, ?_⟩
  simp only [point, lookup code.call, DelayCode.target]
  cases arm <;> simp [before, site, DelayMiddle.saved, CallGuard.arg, start, RSP, LINK]

theorem two {f : Fn} (shape : f.code = code arm dep) :
    witness arm dep (Substitution.place f 0) = true := by
  have bound : (code arm dep).all (fun i => 4096 + i.2.next < M64) = true := by cases arm <;> rfl
  apply witnessed (parts shape)
  intro i member
  change i ∈ f.code at member
  rw [shape] at member
  exact of_decide_eq_true (List.all_eq_true.mp bound i member)

/-- The supplier premise suffices for both functional and trace claims. -/
def Serves (body : List (Nat × Instr)) (offer : Contract) (symbol : String) (need : Contract) :=
  ∀ (w : List Program) (p : Program), p.code = body → Selected.Entry w [] [] symbol need →
    Meets w [] offer [] p ∧ TraceOk w [] offer [] p

/-- Allow any candidate annotations, checks and proof, and even other
functions and definitions, keeping the import binding at this call. -/
def Provable (body : List (Nat × Instr)) (offer : Contract) (symbol : String) (need : Contract) :=
  ∃ (f : Fn) (done : List (String × Contract)) (ds : List Def) (rest : List Fn),
    f.code = body ∧ f.contract = offer ∧ done.lookup symbol = some need ∧
    verdictFrom [] ds done (f :: rest) = none

theorem separation (arm : Bool) (dep : String) :
    Serves (code arm dep) (wait arm) dep (count arm) ∧
    ¬ Provable (code arm dep) (wait arm) dep (count arm) := by
  constructor
  · intro w p shape supply
    exact DelayService.service (parts shape) supply
  · rintro ⟨f, done, ds, rest, shape, goal, binding, ok⟩
    exact excludes (two shape) rfl goal binding ds rest ok

theorem assembly {f : Fn} (shape : f.code = code arm dep) (goal : f.contract = wait arm)
    {before : List Fn} (binding : (Substitution.exportsOf before []).lookup dep = some (count arm))
    (ds : List Def) (rest : List Fn) : verdictAll [] ds (before ++ f :: rest) ≠ none :=
  assembled (two shape) rfl goal binding ds rest

private def report (arch : String) (a b : Fn)
    (_ : Serves b.code b.contract a.name a.contract ∧ ¬ Provable b.code b.contract a.name a.contract) :
    IO Unit := IO.println s!"{arch} {b.code.length} conditional service; no caller certificate"

/-- Read only a statement. There is no proof file and no audit verdict. -/
private def inspect (dir arch : String) (arm : Bool) (table dep name : String) : IO Unit := do
  let tab ← IO.ofExcept (readTable (← IO.FS.readFile table))
  let job ← IO.ofExcept (← Job.readFile tab false {} (dir ++ "/" ++ arch ++ "/caller.statement"))
  let j ← IO.ofExcept job.finishChecked
  let [a,b] := j.fns | throw (IO.userError "expected one declaration and one caller")
  unless j.defs.isEmpty && j.pieces.isEmpty && a.code.isEmpty &&
      a.piece.isNone && b.piece.isNone && b.name == name && dep != name do
    throw (IO.userError "different job")
  let ⟨symbol, need, goal⟩ := (← HelperDelivery.confirm
    (a.name = dep ∧ a.contract = count arm ∧ b.contract = wait arm) "different contract").down
  let shape := (← HelperDelivery.confirm (b.code = code arm dep) "different code").down
  report arch a b (by rw [shape, goal, symbol, need]; exact separation arm dep)

def replay (args : List String) : IO Unit := do
  let [dir, dep, name] := args | throw (IO.userError "expected DIRECTORY IMPORT CALLER")
  inspect dir "x86_64" false "../core/x86.tab" dep name
  inspect dir "arm64" true "../arm64/arm64.tab" dep name

end DelayGap

#print axioms DelayGap.witnessed
#print axioms DelayGap.two
#print axioms DelayGap.separation
#print axioms DelayGap.assembly
