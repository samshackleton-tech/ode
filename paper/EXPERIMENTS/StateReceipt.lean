import StateEntries
import WideSound

/-! A separate question on the job of a successful receipt. It can
recover Bob's agreement even when the fixed procedure found no common
remainder. It changes neither procedure nor application verdict. -/
namespace StateReceipt
open Ode SessionOrder WideOrder
open SessionImage (physical)
open Reduction (Slot imageAt)
open WideReceipt (inspect)

variable {job : Job} {slots : List Slot} {arm : Bool} {f : Features} {r : Bool}

def seen (job : Job) :=
  match job.fns with
  | a :: b :: _ => StateEntries.present a b
  | _ => false

def Supplied (job : Job) :=
  ∃ a b rest e, job.fns = a :: b :: rest ∧ StateEntries.Marks a b e

theorem exactTest : seen job = true ↔ Supplied job := by
  unfold seen Supplied
  split
  · rename_i a b rest eq
    rw [StateEntries.common]
    constructor
    · rintro ⟨t,h⟩; exact ⟨a,b,rest,t,eq,h⟩
    · rintro ⟨u,v,r,t,shape,h⟩
      cases eq.symm.trans shape
      exact ⟨t,h⟩
  · rename_i other
    constructor
    · intro; contradiction
    · rintro ⟨a,b,t,_,h,_⟩; exact False.elim (other a b t h)

def Result (job : Job) (slots : List Slot) (arm r yes : Bool) :=
  let w := imageAt (physical job) slots
  (r = true → yes = true) ∧ (yes = true ↔ Supplied job) ∧
  (yes = true → WideProof.Agreement w arm width ∧ Selected.Entry w [] [goal] "client" (order arm))

/-- An earlier positive result is preserved. The converse conclusion
about a missing set of facts is syntactic, not a claim of a bad reply. -/
theorem justified (pass : inspect job slots arm f = .ok r) :
    Result job slots arm r (seen job) := by
  obtain ⟨⟨_,ok,d,a,b,c,door,shape,answer⟩,_,link,_⟩ := WideReceipt.justified pass
  obtain ⟨empty,terms,fns,roles,_⟩ := shape
  have eq : seen job = StateEntries.present a b := by simp [seen,fns]
  refine ⟨fun earlier => eq.trans (StateEntries.remainder (answer.symm.trans earlier)),exactTest,?_⟩
  intro yes
  rw [empty,terms,fns] at ok
  have library := ((Substitution.cut [] (dictionary d) [] [a,b,c] [client arm f,door]).mp ok).1
  let w := imageAt (physical job) slots
  have linked : Linked w [a,b,c] := by
    intro g mem; apply link; rw [fns]; exact List.mem_append_left [client arm f,door] mem
  have law := StateEntries.direct (HelperDelivery.above _ _) (by decide : width ≤ M64)
    linked library roles (eq.symm.trans yes)
  refine ⟨law,law.close (f := f) ?_⟩
  intro g mem; apply link; rw [fns,List.mem_singleton.mp mem]; simp

/-! The lab stages temporary jobs from complete objects after the fixed
receipt. Print both answers, with no expected result as input. -/
private def report (label : String) (job : Job) (slots : List Slot) (arm r yes : Bool)
    (_ : Result job slots arm r yes) : IO Unit := do
  let verdict := fun b : Bool => if b then "shown" else "no proof found"
  IO.println s!"{label}: remainder {verdict r}; expression {verdict yes}"

def observe (dir label : String) (table : MachineTable) (arm : Bool) (slots : List Slot) : IO Unit := do
  let path := dir ++ "/" ++ label
  let job ← IO.ofExcept (← Job.readPair table (path ++ ".statement") (path ++ ".proof"))
  match pass : inspect job slots arm table.features with
  | .error why => throw (IO.userError s!"{label}: {why}")
  | .ok r => report label job slots arm r (seen job) (justified pass)

/-- Only the original examples and their prescribed placements. -/
def replay (dir : String) : IO Unit := do
  for (arm,arch,path) in
      [(false,"x86_64","../core/x86.tab"),(true,"arm64","../arm64/arm64.tab")] do
    let table ← IO.ofExcept (readTable (← IO.FS.readFile path))
    let ordinary := ["base","laws","diff"]
    let size := if arm then 12 else 10
    for (name,a,b,c,labels) in [("low",4,if arm then 16 else 13,size,ordinary),
        ("stamp",4,if arm then 20 else 19,if arm then 20 else 17,ordinary),
        ("toggle",20,if arm then 32 else 27,size,["bounds","complete"])] do
      for item in labels do
        observe dir (arch ++ "-" ++ name ++ "-" ++ item) table arm (WideReceipt.positions arm a b c)

end StateReceipt

#print axioms StateReceipt.exactTest
#print axioms StateReceipt.justified
