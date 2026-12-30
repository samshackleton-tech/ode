import Reader
import FnRead
import Assumed
import Object
import Decode
import Blake3
/-!
# The function in a file keeps the contract that was chosen

A contract is chosen by its hash, and the file has its text. `verifyObject` reads that before the proof, which may say nothing more
of it. The contracts of functions that are required and are not there are read each from its own text, which is found by its
hash too. `SoundObject.lean` says what an acceptance means.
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
def privateOf (name : String) (names : List String) (f : String) : String :=
  if f != name && names.contains f then s!"{name}.{f}" else f

/-- The functions, and their calls, with such names. -/
def within (r : String → String) (fns : List Fn) : List Fn :=
  fns.map fun f => { f with name := r f.name, code := f.code.map fun (k, i) => (k, calling r i) }

/-- What an acceptance is about: the functions that are assumed to keep a contract, each with its text; the functions of
the file, with the chosen contract at the last, and private names that no other object has; and the text of that contract. -/
structure Accepted where
  assumed : List (String × ByteArray)
  fns : List Fn
  contract : ByteArray := .empty

/-- The verdict: about the contract that was read, whatever the lines of the statement and the proof have been, and with
its own definitions first. -/
def conclude (table : MachineTable) (name : String) (defs : List Def) (c : Contract) (texts : List ByteArray) (job : Job) :
    Except String Accepted := do
  let all := defs ++ job.defs.drop defs.length
  let known ← Assumed.contracts table all job.assumed texts
  let fns := within (privateOf name (job.fns.map Fn.name)) (put name c job.fns)
  if ¬ (fns.map Fn.name).Nodup then throw "refused: two functions have one name"
  match verdictFrom all known fns with
  | none => return { assumed := (job.assumed.map Prod.fst).zip texts, fns }
  | some why => throw (why.replace s!"{name}." "")

/-- The functions `fns` of a statement with what the lines of their proof say of them. Whatever those lines are, it is these functions, with
these instructions, and no more is assumed. `defs`: the definitions of the contract that was chosen, which nothing else defines. -/
def prove (table : MachineTable) (defs : List Def) (job : Job) (fns : List Fn) (proof : List String) : Except String Job := do
  if ¬ (job.assumed.map Prod.fst ++ job.fns.map Fn.name).Nodup then throw "refused: two functions have one name"
  if let some f := job.fns.find? fun f => f.code.isEmpty then throw s!"refused: `{f.name}` has no instructions"
  if let some d := job.defs.find? fun d => (defs.map Def.name).contains d.name then
    throw s!"refused: the statement defines `{d.name}`, which the chosen contract defines"
  let done ← proof.foldlM (Job.line table true) { job with fns, defs := defs ++ job.defs }
  let done ← done.finishChecked
  if !fns.isEmpty then done.checkSections none
  else if !proof.isEmpty then throw "refused: a proof of functions that the program does not have"
  if done.fns.length != fns.length then throw "refused: a proof of more functions, or of fewer"
  return { done with assumed := job.assumed, fns := (done.fns.zip fns).map fun (f, g) => { f with name := g.name, code := g.code.reverse } }

/-- The verdict on functions that have been read, each with its instructions, given the lines of their proof. `defs`, `c`: the
contract that was chosen. -/
def settle (table : MachineTable) (name : String) (defs : List Def) (c : Contract) (texts : List ByteArray) (job : Job) (proof : List String) :
    Except String Accepted := do
  if let some w := c.needs.find? fun w => (table.features.lookup w).isNone then throw s!"refused: unknown processor feature `{w}`"
  if job.fns.getLast?.map Fn.name != some name then throw s!"refused: the last function of the statement is not `{name}`"
  conclude table name defs c texts (← prove table defs job (put name c job.fns) proof)

/-! ## The object itself -/

/-- The instructions of the functions of an object. A call goes to the function that the object says for its place; and
there is a call at every such place. -/
def instructions (table : MachineTable) (o : Object) : Except String (List (List (Nat × Instr))) := do
  let codes ← (o.fns.zip o.text.2).mapM fun ((name, code), start) =>
    (Decode.instrs table o.arm (o.calledAt start) code (code.size + 1) 0).mapError (· ++ s!"\nin {name}")
  let calls := codes.flatten.countP fun (_, i) => (callTarget i).isSome || (tailTarget i).isSome
  if calls != o.calls.length then throw "refused: a relocation of the object is no call"
  return codes

/-- The parts of a file, which has to be for the machine of the table, and to have the contract with the hash that was chosen. -/
def delivered (table : MachineTable) (id : String) (file : ByteArray) : Except String Object := do
  let o ← Object.read table file
  if (table.rows.any fun r => r.name == "svc0") != o.arm then throw "refused: the table is for another machine than the file"
  if Blake3.contractId o.contract != id then throw s!"refused: the contract in this file is {Blake3.contractId o.contract}, and not {id}"
  return o

/-- What the first lines of an object's proof section say: the inner contracts of the private functions, the names that the
definitions of a required contract have here, and what definitions there are more. They are the lines of a statement, without
instructions. -/
def inner (table : MachineTable) (o : Object) (lines : List String) : Except String Job := do
  if let some l := lines.find? fun l => ["i", "machine"].contains ((words l).head?.getD "def") then
    throw s!"refused: the code of an object is in its code, and not in its proof: {l}"
  if let some l := (ofTheLast lines).find? fun l => (words l).head?.getD "def" != "def" then
    throw s!"refused: the contract of the function is the one that was chosen, and the proof says more of it: {l}"
  let job ← lines.foldlM (Job.line table false) { arm64 := o.arm }
  if job.fns.map Fn.name != o.fns.map Prod.fst then throw "refused: the proof is of other functions than the object has"
  if job.assumed.map Prod.fst != o.needs then throw "refused: the proof relies on other contracts than the object"
  return job

/-- The texts that were given, each with the name that its hash is. -/
def byName (texts : List ByteArray) : List (String × ByteArray) := texts.map fun t => (Blake3.contractName t, t)

/-- What a file says to a verifier: its functions, each with its instructions, and the last without a contract; the texts of the
contracts that it requires, each found by its hash; and the lines of the proof. -/
def said (table : MachineTable) (o : Object) (texts : List ByteArray) : Except String (Job × List ByteArray × List String) := do
  let given ← o.needs.mapM fun n => match (byName texts).lookup n with
    | some text => .ok text
    | none => .error s!"refused: this file requires `{n}`, and that contract is not given"
  if texts.length != o.needs.length then throw "refused: a contract is given that no function is required to keep"
  let lines ← records "proof" o.proof
  let first := lines.takeWhile fun l => (words l).head? != some "for"
  let job ← inner table o first
  let codes ← instructions table o
  return ({ job with fns := (job.fns.zip codes).map fun (f, code) => { f with code := code.reverse } }, given, lines.drop first.length)

/-- The function in this file keeps the contract with the hash `id`, whose text is there, if those that it requires keep the
contracts in `texts`. -/
def verifyObject (table : MachineTable) (id : String) (file : ByteArray) (texts : List ByteArray) : Except String Accepted := do
  let o ← delivered table id file
  let (defs, c) ← FnRead.readFunction o.arm o.contract
  let (job, given, proof) ← said table o texts
  return { ← settle table (Blake3.contractName o.contract) defs c given job proof with contract := o.contract }

end FnReader

end Ode
