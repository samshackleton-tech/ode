import Reader
import FnRead
import Assumed
/-!
# A function is verified against the contract that was chosen (`odeverify --function`)

`verifyFunctionBytes` reads the chosen contract from its own bytes, before anything that comes with the code. The
statement gives the instructions of the functions, the contracts of the private helpers, and what definitions those use.
It has no line for the contract of the function that was asked about. `verifyAssuming` also reads, each from its own text,
the contracts that functions which are not there are assumed to keep. `SoundFn.lean` says what an acceptance means.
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

/-- The instruction, if it calls a function: by the name that `r` gives it. -/
def calling (r : String → String) (i : Instr) : Instr :=
  if (callTarget i).isSome || (tailTarget i).isSome then { i with bind := i.bind.map fun (l, x) => (l, r x) } else i

/-- The private functions of any object are `h0`, `h1`, and so on. Beside other objects, those of `name` are `name.h0`,
`name.h1`. -/
def privateOf (name : String) (fns : List Fn) (f : String) : String :=
  if f != name && fns.any fun g => g.name == f then s!"{name}.{f}" else f

/-- The functions, and their calls, with such names. -/
def within (r : String → String) (fns : List Fn) : List Fn :=
  fns.map fun f => { f with name := r f.name, code := f.code.map fun (k, i) => (k, calling r i) }

/-- What an acceptance is about: the functions that are assumed to keep a contract, each with its text; the read-only
data; and the functions of the statement, with the chosen contract at the last, and private names that no other object has. -/
structure Accepted where
  assumed : List (String × ByteArray)
  pieces : List Piece
  fns : List Fn

/-- The verdict: about the contract that was read, whatever the lines of the statement and the proof have been, and with
its own definitions first. -/
def conclude (table : MachineTable) (name : String) (defs : List Def) (c : Contract) (texts : List ByteArray) (job : Job) :
    Except String Accepted := do
  let all := defs ++ job.defs.drop defs.length
  let known ← Assumed.contracts table all job.assumed texts
  let fns := within (privateOf name job.fns) (put name c job.fns)
  match verdictFrom job.pieces all known fns with
  | none => return ⟨(job.assumed.map Prod.fst).zip texts, job.pieces, fns⟩
  | some why => throw (why.replace s!"{name}." "")

/-- Every function of the statement meets its contract, the last one the contract that was chosen, if the functions that
are assumed to keep the contracts in `texts` do. -/
def verifyAssuming (table : MachineTable) (chosen : ByteArray) (name : String) (statement proof : ByteArray)
    (texts : List ByteArray) : Except String Accepted := do
  let arm64 := table.rows.any fun r => r.name == "svc0"
  let (defs, c) ← FnRead.readFunction arm64 chosen
  if let some w := c.needs.find? fun w => (table.features.lookup w).isNone then throw s!"refused: unknown processor feature `{w}`"
  let lines ← records "statement" statement
  let job ← lines.foldlM (Job.line table false) {}
  if let some l := (ofTheLast lines).find? fun l => !["i", "machine", "data", "def"].contains ((words l).head?.getD "def") then
    throw s!"refused: the contract of `{name}` is the one that was chosen, and the statement says more of it: {l}"
  if job.fns.getLast?.map Fn.name != some name then throw s!"refused: the last function of the statement is not `{name}`"
  if ¬ (job.assumed.map Prod.fst ++ job.fns.map Fn.name).Nodup then throw "refused: two functions have one name"
  if let some f := job.fns.find? fun f => f.code.isEmpty then throw s!"refused: `{f.name}` has no instructions"
  if let some f := job.fns.find? fun f => f.contract.arm64 != arm64 then throw s!"refused: `{f.name}` is for the other machine"
  if let some d := job.defs.find? fun d => (defs.map Def.name).contains d.name then
    throw s!"refused: the statement defines `{d.name}`, which the chosen contract defines"
  let job ← (← records "proof" proof).foldlM (Job.line table true) { job with fns := put name c job.fns, defs := defs ++ job.defs }
  let job ← job.finishChecked
  job.checkSections none
  conclude table name defs c texts job

/-- The read-only data and the functions of the statement, with the chosen contract at the last, where every function
meets its contract, and none is assumed to. -/
def verifyFunctionBytes (table : MachineTable) (chosen : ByteArray) (name : String) (statement proof : ByteArray) :
    Except String (List Piece × List Fn) :=
  match verifyAssuming table chosen name statement proof [] with
  | .ok a => .ok (a.pieces, a.fns)
  | .error why => .error why

end FnReader

end Ode
