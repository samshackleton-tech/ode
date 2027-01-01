import Accord1Read
import Accord1Same
import FnReader
/-!
# Does the function in a file keep the contract of Accord 1 that was chosen?

A contract is chosen by its ID, and the file has its text (`.accord`, which `readBundle` reads). The proof (`.accord.proof`) is about a
contract in terms of its own, which it has with it. That it says what the chosen contract says is for `restates` to find, and not for
whoever wrote it. `SoundAccord1Verify.lean` says what an acceptance means.

An object that requires functions which are not in it is not read yet.
-/
namespace Accord

open Ode (MachineTable Object Fn)

/-- The name of the function that an object exports: it says which contract the function keeps. -/
def symbol (id : String) : String := "accord_" ++ id

/-- The two parts of a proof: a line `restated N` and the N lines of the contract that it is about; and the lines after them. -/
def proofParts (proof : ByteArray) : Except String (ByteArray × ByteArray) :=
  match (String.fromUTF8? proof).map (·.splitOn "\n") with
  | some (first :: rest) => match first.splitOn " " with
    | ["restated", n] => match number n with
      | some n => if n < rest.length then .ok (("\n".intercalate (rest.take n ++ [""])).toUTF8, ("\n".intercalate (rest.drop n)).toUTF8) else .error "refused: a proof that ends in its contract"
      | none => .error "refused: a proof that does not say how long its contract is"
    | _ => .error "refused: a proof that does not begin with the contract that it is about"
  | _ => .error "refused: expected UTF-8 in the proof"

/-- Is this instruction one that every processor has, or that a feature has which the contract allows? -/
def allowed (needs : List String) (i : Ode.Instr) : Bool := match i.need with | none => true | some w => needs.contains w

/-- What a refusal adds, where a promise of the chosen contract is missing in the restated one: its line in the text. -/
def unsaid (contract : ByteArray) (missing : Option Nat) : String :=
  match missing.bind fun k => (((String.fromUTF8? contract).getD "").splitOn "\n" |>.filter (·.startsWith "ensures "))[k]? with
  | some line => s!": it does not show `{line}`"
  | none => ""

/-- What an acceptance is about: the contract that was read, with its definitions, and the functions of the file with their instructions. -/
structure Accepted where
  contract : Procedure
  definitions : List Definition
  fns : List Fn

/-- The function in this file keeps the contract with this ID. -/
def verify (table : MachineTable) (id : String) (file : ByteArray) : Except String Accepted := do
  let o ← Object.read table file
  if (table.rows.any fun r => r.name == "svc0") != o.arm then throw "refused: the table is for another machine than the file"
  let (theirs, p, defs) ← readBundle o.contract
  if theirs != id then throw s!"refused: the contract in this file is {theirs}, and not {id}"
  if let n :: _ := o.needs then throw s!"refused: this file requires `{n}`, and a file that requires a contract is not read yet"
  let (restated, proof) ← proofParts o.proof
  let (olds, c) ← Ode.FnRead.readFunction o.arm restated
  if !(c.arm64 == o.arm && Same.restates p defs olds c) then
    throw ("refused: the proof is about another contract than the one that was chosen" ++ unsaid o.contract (Same.missing p defs olds c))
  let (job, given, lines) ← Ode.FnReader.said table { o with proof } []
  let a ← Ode.FnReader.settle table (symbol id) olds c given job lines
  if let some i := (a.fns.flatMap Fn.code).find? fun i => !allowed p.needs i.2 then
    throw s!"refused: an instruction needs `{i.2.need.getD ""}`, which the contract does not allow"
  return { contract := p, definitions := defs, fns := a.fns }

end Accord
