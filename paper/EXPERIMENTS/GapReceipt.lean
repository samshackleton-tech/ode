import StateGap
import StateReceipt

/-! A separate argument about the library in wide/gap.ode. A receipt
can lack remainder evidence for two reasons: nobody supplied it, or
no such evidence can work. Here we can prove the latter about the
actual operations, even if a later proof uses other definitions. -/
namespace GapReceipt
open Ode SessionOrder OneAnswer LawCalls
open SessionImage (physical)
open Reduction (Slot imageAt)
open WideOrder (width)
open WideReceipt (inspect)

variable {job : Job} {slots : List Slot} {arm : Bool} {f : Features} {r : Bool}

def calls (job : Job) (slots : List Slot) (arm : Bool) :=
  actual (imageAt (physical job) slots) arm width

/-- For any delivery under this order, recover the actual operation
results. A positive remainder decision would also give a reading on
an initial segment of those very operations. -/
theorem table (pass : inspect job slots arm f = .ok r) :
    let p := calls job slots arm
    (∀ d, job.defs = dictionary d → p = LawReading.ops d width) ∧
    (r = true → ∃ k, Law p (WideFacts.Below p k)) := by
  obtain ⟨⟨_,ok,d,a,b,c,door,shape,reported⟩,_,link,_⟩ := WideReceipt.justified pass
  obtain ⟨empty,terms,fns,roles,_⟩ := shape
  rw [empty,terms,fns] at ok
  have library := ((Substitution.cut [] (dictionary d) [] [a,b,c] [client arm f,door]).mp ok).1
  let w := imageAt (physical job) slots
  have linked : Linked w [a,b,c] := by
    intro g mem; apply link; rw [fns]; exact List.mem_append_left [client arm f,door] mem
  have high := HelperDelivery.above (physical job) slots
  have word : width ≤ M64 := by decide
  constructor
  · intro defs same
    have eq : dictionary d = dictionary defs := terms.symm.trans same
    rw [eq] at library
    exact (tables high word (WideProof.supply linked library (List.Subset.refl _) roles)).2
  · intro yes
    obtain ⟨_,_,k,_,_,_,law⟩ := WideProof.direct high word linked library (List.Subset.refl _)
      roles (reported.symm.trans yes)
    exact ⟨k,law⟩

/-- A job with these calls cannot pass the remainder test, even with
a different dictionary or different proof records. -/
theorem impossible (same : calls job slots arm = StateGap.steps) (f : Features) :
    inspect job slots arm f ≠ .ok true := by
  intro yes
  obtain ⟨k,law⟩ := (table yes).2 rfl
  rw [same] at law
  exact StateGap.noSegment k law

/-- Identify the actual expression in the four entry checks. -/
local instance (a b : Fn) (t : SExpr) : Decidable (StateEntries.Marks a b t) := by
  unfold StateEntries.Marks; infer_instance

def given (job : Job) (narrow : Bool) :=
  match job.fns with
  | a :: b :: _ => decide (StateEntries.Marks a b (StateGap.project narrow))
  | _ => false

theorem identifies {narrow : Bool} : given job narrow = true ↔
    ∃ a b rest, job.fns = a :: b :: rest ∧
      StateEntries.Marks a b (StateGap.project narrow) := by
  unfold given
  split
  · rename_i a b rest eq
    rw [decide_eq_true_eq]
    constructor
    · exact fun h => ⟨a,b,rest,eq,h⟩
    · rintro ⟨u,v,r,shape,h⟩
      cases eq.symm.trans shape
      exact h
  · rename_i other
    constructor
    · intro; contradiction
    · rintro ⟨a,b,t,h,_⟩; exact False.elim (other a b t h)

/-- This implication uses no knowledge of how the three operations
are computed. The four facts alone suffice with their proofs. -/
theorem agreement (pass : inspect job slots arm f = .ok r) {narrow : Bool}
    (supplied : given job narrow = true) :
    let w := imageAt (physical job) slots
    WideProof.Agreement w arm width ∧ Selected.Entry w [] [goal] "client" (order arm) := by
  apply (StateReceipt.justified pass).2.2
  apply StateReceipt.exactTest.mpr
  obtain ⟨a,b,rest,eq,marks⟩ := identifies.mp supplied
  exact ⟨a,b,rest,_,eq,marks⟩

/-- Only the identification of the two extremes and the impossibility
argument use this particular supplier's definitions. -/
def Result (job : Job) (slots : List Slot) (arm : Bool) :=
  let w := imageAt (physical job) slots
  let p := actual w arm width
  p = StateGap.steps ∧
  (∀ other sites f, imageAt (physical other) sites = w → inspect other sites arm f ≠ .ok true) ∧
  ∀ narrow, given job narrow = true →
    WideProof.Agreement w arm width ∧ Selected.Entry w [] [goal] "client" (order arm) ∧
    StateFacts.Reading StateGap.bodies (StateGap.project narrow) =
      if narrow then LiveStates.Reached p else LiveStates.Future p

theorem delivered (pass : inspect job slots arm f = .ok r)
    (defs : job.defs = dictionary StateGap.bodies) : Result job slots arm := by
  have same : calls job slots arm = StateGap.steps := (table pass).1 _ defs
  refine ⟨same,?_,?_⟩
  · intro other sites tf eq
    apply impossible _ tf
    unfold calls; rw [eq]; exact same
  · intro narrow marked
    obtain ⟨law,client⟩ := agreement pass marked
    refine ⟨law,client,?_⟩
    unfold calls at same
    rw [same]; exact StateGap.meanings narrow

/-! The lab makes one private input pair per complete object. Compare
the placements of all three versions, including every instruction.
The labels name the files. They do not select the conclusions. -/
local instance : DecidableEq Program := by
  intro a b
  cases a; cases b; simp only [Program.mk.injEq]; infer_instance

private def report (label : String) (job : Job) (slots : List Slot) (arm : Bool)
    (_ : Result job slots arm) : IO Unit := do
  let which := match given job false, given job true with
    | false, false => "neither"
    | true, false => "future"
    | false, true => "reached"
    | true, true => "both"
  IO.println s!"{label}: no remainder possible; extreme sets supplied: {which}"

def replay (dir : String) : IO Unit := do
  for (arm,arch,path,a,b,c) in
      [(false,"x86_64","../core/x86.tab",4,14,16),(true,"arm64","../arm64/arm64.tab",4,20,28)] do
    let t ← IO.ofExcept (readTable (← IO.FS.readFile path))
    let slots := WideReceipt.positions arm a b c
    let mut base : Option (List Program) := none
    for tag in ["base","future","reached"] do
      let label := arch ++ "-" ++ tag
      let src := dir ++ "/" ++ label
      let job ← IO.ofExcept (← Job.readPair t (src ++ ".statement") (src ++ ".proof"))
      let w := imageAt (physical job) slots
      if let some original := base then
        unless w = original do throw (IO.userError s!"{label}: different programs")
      else base := some w
      match pass : inspect job slots arm t.features with
      | .error why => throw (IO.userError s!"{label}: {why}")
      | .ok _ =>
        if defs : job.defs = dictionary StateGap.bodies then
          report label job slots arm (delivered pass defs)
        else throw (IO.userError s!"{label}: different definitions")

end GapReceipt

#print axioms GapReceipt.table
#print axioms GapReceipt.impossible
#print axioms GapReceipt.identifies
#print axioms GapReceipt.agreement
#print axioms GapReceipt.delivered
