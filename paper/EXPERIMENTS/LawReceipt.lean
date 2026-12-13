import LawOrder
import ReductionMeaning
import Substitution

/-! Decide the two entry obligations in one ordinary decoded job. The
answer is about the proof supplied, not a search for other proofs. -/
namespace LawReceipt
open Ode SessionOrder
open SessionOffer (symbol hop)
open SessionImage (physical)
open Reduction (Slot placedOK)

/-- The sizes in the three variable slots come from the symbol table. -/
def positions (arm : Bool) (a b c : Nat) : List Slot :=
  [⟨symbol,0,if arm then 4 else 5⟩, ⟨"start",16,a⟩, ⟨"feed",32,b⟩,
   ⟨"readout",48,c⟩, ⟨"client",64,if arm then 52 else 56⟩]

/-- Bind the definitions, roles, caller, jump and physical placement.
Replay every section, including the caller and the export. Only then
ask whether the two designated entry checks are present. -/
def inspect (job : Job) (slots : List Slot) (arm : Bool) (f : Features) : Except String Bool :=
  match job.defs, job.fns with
  | [_,x,y,z], [a,b,c,_,door] =>
    let d : Bodies := ⟨x.body,y.body,z.body⟩
    if !job.pieces.isEmpty then .error "expected no data"
    else if job.defs ≠ dictionary d then .error "different formula or parameters"
    else if job.fns ≠ [a,b,c,client arm f,door] then .error "different caller"
    else if Substitution.exportsOf [a,b,c] [] ≠ LawOrder.roles arm 256 then .error "different roles"
    else if door.name ≠ symbol then .error "different symbol"
    else if door.contract ≠ order arm then .error "different contract"
    else if door.code ≠ [(0,hop arm)] then .error "different jump"
    else if !placedOK (physical job) slots then .error "different placement"
    else match job.checkSections none with
      | .error why => .error why
      | .ok () =>
        if verdictAll job.pieces job.defs job.fns ≠ none then .error "proof refused"
        else .ok (LawOrder.present a b)
  | _, _ => .error "expected four definitions and five routines"

/-- Use only the private job that the frontend derived from the same
object as the ordinary dual audit. -/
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
    IO.println "entry laws: shown"; return 0
  IO.println "entry laws: no proof found"; return 2

end LawReceipt

def main (args : List String) : IO UInt32 := do
  try LawReceipt.run args
  catch err => IO.eprintln err.toString; return 3
