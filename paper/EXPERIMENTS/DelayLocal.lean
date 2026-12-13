import DelayProofs

/-! Use two ordinary verifier calls as premises in Lean. Neither call
is a verdict for the original contract. -/
namespace DelayLocal
open Ode DelayCaller DelayCover DelayProofs

variable {arm hi : Bool} {dep : String} {p : Program} {w : List Program}

def context (arm hi : Bool) (dep : String) : Ctx :=
  { code := DelayCode.code arm dep, contract := slice arm hi, defs := [],
    callees := [(dep, count arm)] }

/-- No name or identity is assigned to a local obligation. -/
def check (arm hi : Bool) (dep : String) :=
  verdict (context arm hi dep) (items arm hi)

theorem localService (body : p.code = DelayCode.code arm dep)
    (counter : Selected.Entry w [] [] dep (count arm))
    (ok : check arm hi dep = none) : Service w p (slice arm hi) := by
  let ctx := context arm hi dep
  have pass : verdictOne ctx (items arm hi) = none := by
    change verdict ctx _ = none at ok
    cases h : verdictOne ctx (items arm hi) with
    | none => rfl
    | some why => simp [verdict, h] at ok
  have lookup (name : String) (c : Contract) (hit : ctx.callees.lookup name = some c) :
      Selected.Entry w [] [] name c := by
    change [(dep, count arm)].lookup name = some c at hit
    simp [List.lookup] at hit
    split at hit
    next eq =>
      cases beq_iff_eq.mp eq
      cases Option.some.inj hit
      exact counter
    next => cases hit
  have meet : CalleesMeet w ctx := by
    intro name c hit
    obtain ⟨q,atQ,fit,_,M,_⟩ := lookup name c hit
    exact ⟨q,atQ,fit,M⟩
  have trace (a : State) : CalleesTrace w ctx a := by
    intro name c hit
    obtain ⟨q,atQ,fit,stack,M,T,R⟩ := lookup name c hit
    refine ⟨q,atQ,fit,stack,(by intro h; cases h),M.below _,T.below _,?_⟩
    intro rh ret
    exact ⟨(R rh ret).1,(R rh ret).2.below _⟩
  exact ⟨verifyOne_sound w ctx p _ body meet pass,
    fun a b => verifyOne_trace_unified w ctx p _ body pass a b (trace a)⟩

theorem service (body : p.code = DelayCode.code arm dep)
    (counter : Selected.Entry w [] [] dep (count arm))
    (low : check arm false dep = none) (high : check arm true dep = none) :
    Service w p (wait arm) := by
  apply liftCases
  intro i
  exact localService body counter (by cases i; exact low; exact high)

def Claim (body : List (Nat × Instr)) (offer : Contract) (name : String) (need : Contract) :=
  ∀ (w : List Program) (p : Program), p.code = body → Selected.Entry w [] [] name need →
    Service w p offer

private def report (arch : String) (a b : Fn) (_ : Claim b.code b.contract a.name a.contract) : IO Unit :=
  IO.println s!"{arch} {b.code.length} conditional service by cases"

private def inspect (dir arch : String) (arm : Bool) (table dep name : String) : IO Unit := do
  let tab ← IO.ofExcept (readTable (← IO.FS.readFile table))
  let job ← IO.ofExcept (← Job.readFile tab false {} (dir ++ "/" ++ arch ++ "/caller.statement"))
  let j ← IO.ofExcept job.finishChecked
  let [a,b] := j.fns | throw (IO.userError "expected one declaration and one caller")
  unless j.defs.isEmpty && j.pieces.isEmpty && a.code.isEmpty && a.piece.isNone &&
      b.piece.isNone && b.name == name && dep != name && b.places.isEmpty && b.checks.isEmpty do
    throw (IO.userError "different job")
  let ⟨symbol, need, goal⟩ := (← HelperDelivery.confirm
    (a.name = dep ∧ a.contract = count arm ∧ b.contract = wait arm) "different contract").down
  let shape := (← HelperDelivery.confirm (b.code = DelayCode.code arm dep) "different code").down
  let low := (← HelperDelivery.confirm (check arm false dep = none) "low case failed").down
  let high := (← HelperDelivery.confirm (check arm true dep = none) "high case failed").down
  report arch a b (by
    rw [shape, goal, symbol, need]
    exact fun _ _ body supply => service body supply low high)

def replay (args : List String) : IO Unit := do
  let [dir, dep, name] := args | throw (IO.userError "expected DIRECTORY IMPORT CALLER")
  inspect dir "x86_64" false "../core/x86.tab" dep name
  inspect dir "arm64" true "../arm64/arm64.tab" dep name

end DelayLocal

#print axioms DelayLocal.localService
#print axioms DelayLocal.service
