import Reader

/- Read the machine function's symbolic entry values from its statement.
This is advice to an experimental producer. No proof is read or accepted. -/
open Ode

def main (args : List String) : IO Unit := do
  let [tab, path, name] := args | throw (IO.userError "TABLE STATEMENT FUNCTION")
  let table ← IO.ofExcept (readTable (← IO.FS.readFile tab))
  let rows := (← IO.FS.readFile path).splitOn "\n"
  let job ← IO.ofExcept ((rows.foldlM (Job.line table false) {}).bind Job.finishChecked)
  let [f] := job.fns | throw (IO.userError "expected one machine function")
  unless f.name == name && f.contract.callingOk do
    throw (IO.userError "expected the named function with a valid calling convention")
  for (key, value) in symEnv f.contract do
    if let .lin v := value then
      let bit := f.contract.bounds.contains (key, 2)
      IO.println s!"{key} {bit} {showRowSparse v}"
