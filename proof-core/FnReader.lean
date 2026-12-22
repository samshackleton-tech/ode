import Reader
import FnRead
/-!
# A function is verified against the contract that was chosen (`odeverify --function`)

`verifyFunctionBytes` reads the chosen contract from its own bytes, before anything that comes with the code. The
statement gives the instructions of the functions, the contracts of the private helpers, and what definitions those use.
It has no line for the contract of the function that was asked about. `SoundFn.lean` says what an acceptance means.
-/
namespace Ode

namespace FnReader

/-- The records of a file. -/
def records (what : String) (bytes : ByteArray) : Except String (List String) := do
  let some text := String.fromUTF8? bytes | throw s!"refused: expected UTF-8 in the {what}"
  return text.lines.toList.map (·.toString)

/-- The lines after the last `fn`: they say of the function asked about which instructions it has, and nothing else.
(Definitions, which belong to no function, stand there too.) -/
def ofTheLast (lines : List String) : List String :=
  lines.reverse.takeWhile fun l => (words l).head? != some "fn"

/-- The functions with this name and contract at the last. -/
def put (name : String) (c : Contract) (fns : List Fn) : List Fn :=
  fns.dropLast ++ [{ fns.getLast?.getD { name := name } with name := name, contract := c }]

/-- The verdict: about the contract that was read, whatever the lines of the statement and the proof have been, and with
its own definitions first. -/
def conclude (name : String) (defs : List Def) (c : Contract) (job : Job) : Except String (List Piece × List Fn) :=
  match verdictAll job.pieces (defs ++ job.defs.drop defs.length) (put name c job.fns) with
  | none => .ok (job.pieces, put name c job.fns)
  | some why => .error why

/-- The read-only data and the functions of the statement, with the chosen contract at the last, where every function
meets its contract. -/
def verifyFunctionBytes (table : MachineTable) (chosen : ByteArray) (name : String) (statement proof : ByteArray) :
    Except String (List Piece × List Fn) := do
  let arm64 := table.rows.any fun r => r.name == "svc0"
  let (defs, c) ← FnRead.readFunction arm64 chosen
  if let some w := c.needs.find? fun w => (table.features.lookup w).isNone then throw s!"refused: unknown processor feature `{w}`"
  let lines ← records "statement" statement
  let job ← lines.foldlM (Job.line table false) {}
  if let some l := (ofTheLast lines).find? fun l => !["i", "machine", "data", "def"].contains ((words l).head?.getD "def") then
    throw s!"refused: the contract of `{name}` is the one that was chosen, and the statement says more of it: {l}"
  if job.fns.getLast?.map Fn.name != some name then throw s!"refused: the last function of the statement is not `{name}`"
  if let some f := job.fns.find? fun f => f.code.isEmpty then throw s!"refused: `{f.name}` has no instructions"
  if let some f := job.fns.find? fun f => f.contract.arm64 != arm64 then throw s!"refused: `{f.name}` is for the other machine"
  if let some d := job.defs.find? fun d => (defs.map Def.name).contains d.name then
    throw s!"refused: the statement defines `{d.name}`, which the chosen contract defines"
  let job ← (← records "proof" proof).foldlM (Job.line table true) { job with fns := put name c job.fns, defs := defs ++ job.defs }
  let job ← job.finishChecked
  job.checkSections none
  conclude name defs c job

end FnReader

end Ode
