import WideOrder
import ReductionMeaning
import Substitution

/-! One object has an ordinary application verdict. Ask as well which
obligations its supplier has proved about the three roles together. -/
namespace WideReceipt
open Ode SessionOrder WideOrder
open SessionOffer (symbol hop)
open SessionImage (physical)
open Reduction (Slot placedOK)

private def following (off size : Nat) := ((off + size + 15) / 16) * 16

/-- Match the 16-byte alignment at every symbol. The three operation
sizes come from the frontend. The caller and jump are fixed. -/
def positions (arm : Bool) (a b c : Nat) : List Slot :=
  let y := following 16 a
  let z := following y b
  [⟨symbol,0,if arm then 4 else 5⟩,⟨"start",16,a⟩,⟨"feed",y,b⟩,
   ⟨"readout",z,c⟩,⟨"client",following z c,if arm then 52 else 56⟩]

/-- Preserve both orders: verification starts with the three roles;
the code begins with the exported jump. -/
def Shape (job : Job) (slots : List Slot) (arm : Bool) (f : Features)
    (d : Bodies) (a b c door : Fn) : Prop :=
  job.pieces = [] ∧ job.defs = dictionary d ∧ job.fns = [a,b,c,client arm f,door] ∧
  Substitution.exportsOf [a,b,c] [] = LawOrder.roles arm width ∧
  door.name = symbol ∧ door.contract = order arm ∧ door.code = [(0,hop arm)] ∧
  placedOK (physical job) slots = true

instance (j slots arm f d a b c door) : Decidable (Shape j slots arm f d a b c door) := by
  unfold Shape; infer_instance

def inspect (job : Job) (slots : List Slot) (arm : Bool) (f : Features) : Except String Bool :=
  match job.defs, job.fns with
  | [_,x,y,z], [a,b,c,_,door] =>
    let d : Bodies := ⟨x.body,y.body,z.body⟩
    if Shape job slots arm f d a b c door then
      match job.checkSections none with
      | .error why => .error why
      | .ok () =>
        if verdictAll job.pieces job.defs job.fns = none then .ok (present width a b)
        else .error "proof refused"
    else .error "different declarations, caller, jump or placement"
  | _, _ => .error "expected four definitions and five routines"

/-- Called by the recipient in the private directory of the audit. -/
def run (args : List String) : IO UInt32 := do
  let [root,arch,x,y,z] := args
    | throw (IO.userError "expected a table root, target and three sizes")
  let some [a,b,c] := [x,y,z].mapM String.toNat? | throw (IO.userError "expected sizes")
  let arm := arch == "arm64"
  unless arm || arch == "x86_64" do throw (IO.userError "wrong architecture")
  let path := root ++ (if arm then "/arm64/arm64.tab" else "/core/x86.tab")
  let table ← IO.ofExcept (readTable (← IO.FS.readFile path))
  let job ← IO.ofExcept (← Job.readPair table "job.statement" "job.records")
  if ← IO.ofExcept (inspect job (positions arm a b c) arm table.features) then
    IO.println "running checksum: shown"; return 0
  IO.println "running checksum: no proof found"; return 2

end WideReceipt

def main (args : List String) : IO UInt32 := do
  try WideReceipt.run args
  catch err => IO.eprintln err.toString; return 3
