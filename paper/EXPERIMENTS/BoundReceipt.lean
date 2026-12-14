import WideSound
import BoundEntries

/-! Consequences of the original decision on a decoded job. The
bounds used in this experiment are fixed before receipt. Nothing
here selects a library or searches for a proof. -/
namespace BoundReceipt
open Ode SessionOrder WideOrder BoundEntries LawCalls
open WideFacts (Fits)
open SessionImage (physical)
open Reduction (Slot imageAt)
open WideReceipt (inspect)

variable {w : List Program} {job : Job} {slots : List Slot} {arm : Bool} {f : Features}
variable {r : Bool} {j k : Nat}

/-- The ordinary receipt fixes the order of the operations. -/
def marked (job : Job) (j k : Nat) : Bool :=
  match job.fns with
  | a :: b :: _ => decide (Marks a b j k)
  | _ => false

structure Claims (job : Job) (w : List Program) (arm : Bool) (f : Features)
    (J : Fits width j) (K : Fits width k) : Prop where
  service : ∃ d, job.defs = dictionary d ∧ Supplied w d arm width ∧
    actual w arm width = LawReading.ops d width
  facts : TwoBounds.Given (actual w arm width) J K
  caller : Linked w [client arm f]

/-- Apply the entry theorem just to the three operations, with no
use of the result of the caller or the export. The answer r to the
common-divisor question may be either true or false. -/
theorem recover (J : Fits width j) (K : Fits width k)
    (pass : inspect job slots arm f = .ok r) (seen : marked job j k = true) :
    Claims job (imageAt (physical job) slots) arm f J K := by
  obtain ⟨⟨_,ok,d,a,b,c,door,shape,_⟩,_,link,_⟩ := WideReceipt.justified pass
  obtain ⟨empty,terms,fns,roles,_⟩ := shape
  rw [empty,terms,fns] at ok
  have library := ((Substitution.cut [] (dictionary d) [] [a,b,c] [client arm f,door]).mp ok).1
  let w := imageAt (physical job) slots
  have localLink : Linked w [a,b,c] := by
    intro g mem; apply link; rw [fns]; exact List.mem_append_left [client arm f,door] mem
  have here : Marks a b j k := by simpa [marked,fns] using seen
  obtain ⟨service,same,parts⟩ := operations J K (HelperDelivery.above _ _) (by decide : width ≤ M64)
    localLink library roles here
  refine ⟨⟨d,terms,service,same⟩,parts,?_⟩
  intro g mem; apply link; rw [fns,List.mem_singleton.mp mem]; simp

def Closed (w : List Program) (arm : Bool) :=
  WideProof.Agreement w arm width ∧ Selected.Entry w [] [goal] "client" (order arm)

/-- Supply exactly the premise of the earlier caller proof. The
statement of the result contains no supplier definitions. -/
theorem close {J : Fits width j} {K : Fits width k}
    (claims : Claims job w arm f J K) (le : j ≤ k) : Closed w arm := by
  obtain ⟨_,_,service,_⟩ := claims.service
  have ready := grant service claims.facts le
  exact ⟨ready,ready.close claims.caller⟩

/-! The lab uses only fixed choices from the earlier trial. All
proof inputs are temporary records taken from the application files.
The receipt procedure itself stays fixed. -/
private def shown (w : List Program) (arm : Bool) (name : String) (_ : Closed w arm) : IO Unit :=
  IO.println (name ++ ": agreement and caller shown")

private def test (table : MachineTable) (arm : Bool) (stem label : String)
    (slots : List Slot) (j k : Nat) : IO Unit := do
  let path := stem ++ label
  let job ← IO.ofExcept (← Job.readPair table (path ++ ".statement") (path ++ ".proof"))
  let name := s!"{label} {j} {k}"
  match pass : inspect job slots arm table.features with
  | .error why => throw (IO.userError s!"{name}: {why}")
  | .ok r =>
    unless r == (label == "laws") do throw (IO.userError "different common-divisor decision")
    if picked : marked job j k = true then
      if label == "base" || marked job (j+1) k || marked job j (k+1) then
        throw (IO.userError "extra evidence")
      let first ← HelperDelivery.confirm (0 < j ∧ j ≤ width) "start bound"
      let second ← HelperDelivery.confirm (0 < k ∧ k ≤ width) "feed bound"
      let claims := recover first.down second.down pass picked
      if le : j ≤ k then shown _ arm name (close claims le)
      else IO.println (name ++ ": no inclusion")
    else
      unless label == "base" do throw (IO.userError "different entry obligations")
      IO.println (name ++ ": no four facts")

def replay (dir : String) : IO Unit := do
  for (arm,arch,path) in
      [(false,"x86_64","../core/x86.tab"),(true,"arm64","../arm64/arm64.tab")] do
    let table ← IO.ofExcept (readTable (← IO.FS.readFile path))
    for (name,j,k,b,c) in [("low",257,256,if arm then 16 else 13,if arm then 12 else 10),
                           ("stamp",511,512,if arm then 20 else 19,if arm then 20 else 17)] do
      let slots := WideReceipt.positions arm 4 b c
      let stem := arch ++ "-" ++ name ++ "-"
      IO.println (arch ++ " " ++ name)
      for label in ["base","laws","diff"] do
        test table arm (dir ++ "/" ++ stem) label slots (if label == "diff" then j else k) k

end BoundReceipt

#print axioms BoundReceipt.recover
#print axioms BoundReceipt.close
