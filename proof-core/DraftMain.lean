import Reader

/- An experimental Workshop tool. A header has no code or evidence. A
   complete delivery must go through the separate Main with no premises. -/
open Ode Ode.Arithmetic

private def draft (job : Job) (names : List String) : Except String Unit := do
  let headers := job.fns.take names.length
  let bodies := job.fns.drop names.length
  unless !names.isEmpty && headers.map (·.name) == names && !bodies.isEmpty do
    throw "expected the declared headers followed by the actual functions"
  for f in headers do
    unless f.code.isEmpty && f.proof.isEmpty && f.checks.isEmpty && f.places.isEmpty &&
           !job.sections.contains f.name && f.piece.isNone do throw s!"{f.name} is not a header"
    let c := f.contract
    unless c.customArgs.isNone && c.customRet.isNone && c.customKeeps.isNone &&
           c.customKeepsVec.isNone && c.decreases.isNone && c.stackBits.isNone &&
           c.needs.isEmpty && c.needsIf.isEmpty && c.callingOk do throw s!"{f.name}: expected a fixed C boundary"
  let bodyJob := { job with fns := bodies }
  bodyJob.checkSections none
  let assumptions := headers.reverse.map fun f => (f.name, f.contract)
  if let some why := verdictFrom job.pieces job.defs assumptions bodies then throw why

def main (args : List String) : IO UInt32 := do
  let tab :: st :: proof :: names := args | return 2
  let .ok table := readTable (← IO.FS.readFile tab) | return 2
  match ← Job.readPair table st proof with
  | .error msg => IO.println msg; return 2
  | .ok job =>
    match draft job names with
    | .error msg => IO.println msg; return 1
    | .ok _ => IO.println ("requires " ++ String.intercalate " " names); return 0
