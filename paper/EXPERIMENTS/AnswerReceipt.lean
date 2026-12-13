import SessionFrame
import HelperDelivery

/-! An internal engine for the extra question in the byte experiment.
Its inputs are the ordinary decoded job and the observed symbol sizes.
It does not find proofs or run any instructions from the library. -/
namespace AnswerReceipt
open Ode SessionOrder ExtraAnswer
open SessionOffer (symbol hop)
open SessionImage (physical)
open Reduction (Slot placedOK)

inductive Report where
  | short
  | yes
  | no (error : Int)

def report (d : Bodies) (depth : Nat) : Report :=
  match atDepth d depth with
  | some (.int n) => if n = 0 then .yes else .no n
  | _ => .short

/-- These are the premises established by the executable. The report
carries their proofs in Lean; it needs no proof payload at runtime. -/
def Checked (job : Job) (slots : List Slot) (arm : Bool) (f : Features) (depth : Nat) (r : Report) :=
  ∃ d ops door, job.pieces = [] ∧ job.defs = dictionary d ∧
    job.fns = ops ++ [client arm f,door] ∧ Substitution.exportsOf ops [] = promises arm ∧
    door.name = symbol ∧ door.contract = order arm ∧ door.code = [(0,hop arm)] ∧
    placedOK (physical job) slots = true ∧ job.checkSections none = .ok () ∧
    verdictAll job.pieces job.defs job.fns = none ∧ r = report d depth

open HelperDelivery (confirm)

def inspect (job : Job) (slots : List Slot) (arm : Bool) (f : Features) (depth : Nat) :
    IO {r // Checked job slots arm f depth r} := do
  let [_,x,y,z] := job.defs | throw (IO.userError "expected four definitions")
  let d : Bodies := ⟨x.body,y.body,z.body⟩
  let [a,b,c,_,door] := job.fns | throw (IO.userError "expected five routines")
  let ops := [a,b,c]
  let empty := (← confirm (job.pieces.isEmpty = true) "expected no data").down
  let terms := (← confirm (job.defs = dictionary d) "different formula or parameters").down
  let orderOf := (← confirm (job.fns = ops ++ [client arm f,door]) "different caller").down
  let imports := (← confirm (Substitution.exportsOf ops [] = promises arm) "different roles").down
  let name := (← confirm (door.name = symbol) "different symbol").down
  let want := (← confirm (door.contract = order arm) "different contract").down
  let jump := (← confirm (door.code = [(0,hop arm)]) "different jump").down
  let placed := (← confirm (placedOK (physical job) slots = true) "different placement").down
  match sections : job.checkSections none with
  | .error why => throw (IO.userError why)
  | .ok () =>
    let passed := (← confirm (verdictAll job.pieces job.defs job.fns = none) "proof refused").down
    return ⟨report d depth,d,ops,door,List.isEmpty_iff.mp empty,terms,orderOf,imports,name,want,
      jump,placed,sections,passed,rfl⟩

/-- Physical order. The frontend checks these offsets against the
symbol table and supplies the three sizes that may vary. -/
def positions (arm : Bool) (a b c : Nat) : List Slot :=
  [⟨symbol,0,if arm then 4 else 5⟩, ⟨"start",16,a⟩, ⟨"feed",32,b⟩,
   ⟨"readout",48,c⟩, ⟨"client",64,if arm then 52 else 56⟩]

/-- The frontend runs this engine in its private job directory. The
experiment uses the existing number 64 as an evaluation depth, not
as a completeness claim about specification expressions. -/
def run (args : List String) : IO UInt32 := do
  let [root,arch,x,y,z] := args
    | throw (IO.userError "expected a table root, target and three sizes")
  let some [a,b,c] := [x,y,z].mapM String.toNat? | throw (IO.userError "expected sizes")
  let arm := arch == "arm64"
  unless arm || arch == "x86_64" do throw (IO.userError "wrong architecture")
  let path := root ++ (if arm then "/arm64/arm64.tab" else "/core/x86.tab")
  let table ← IO.ofExcept (readTable (← IO.FS.readFile path))
  let job ← IO.ofExcept (← Job.readPair table "job.statement" "job.records")
  let checked ← inspect job (positions arm a b c) arm table.features SPEC_FUEL
  match checked.val with
  | .yes => IO.println "session law: shown (answer 0)"; return 0
  | .no n => IO.println s!"session law: refused with a proof (answer {n})"; return 1
  | .short => IO.println s!"session law: no proof found (depth {SPEC_FUEL})"; return 2

end AnswerReceipt

def main (args : List String) : IO UInt32 := do
  try AnswerReceipt.run args
  catch err => IO.eprintln err.toString; return 3
