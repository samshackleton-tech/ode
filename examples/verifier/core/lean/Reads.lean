import Object
import FnReader
/-!
# Do both verifiers read the same in an object?

    lean --run Reads.lean FOLDER CASES

`one_object` and `two_objects` ask that the operations are what `odeverify` reads in the code (`codeOk`), and that the table is what it reads in the contract (`says`). For each object that the file CASES
names, this prints what `ode_verify` answers, by its contract, and whether the two hold. `test_lean.py` writes the folder: each object with its name and the text of the contract that it calls, and the
instructions that `odeverify` is given for it.
-/

open Ode OdeVerify

def numbers (path : System.FilePath) : IO (List Nat) := return (← IO.FS.readBinFile path).toList.map (·.toNat)

def main (args : List String) : IO UInt32 := do
  let [folder, cases] := args | return 2
  let folder : System.FilePath := folder
  let tables ← ["x86_64", "arm64"].mapM fun arch => do match readTable (← IO.FS.readFile (folder / s!"{arch}.tab")) with
    | .ok t => pure (arch, t)
    | .error e => throw (.userError e)
  for line in (← IO.FS.readFile (folder / cases)).splitOn "\n" do
    let [name, arch, callee] := line.splitOn " " | continue
    let some table := tables.lookup arch | return 2
    let obj ← numbers (folder / s!"{name}.o")
    let called ← numbers (folder / s!"{name}.called")
    let want ← numbers (folder / s!"{name}.name")
    let P := partsOf obj called
    let E := P.fn called
    let arm := arch == "arm64"
    let text ← IO.FS.readBinFile (folder / s!"{name}.code")
    let read : Except String (List (Nat × Instr) × List Def × Contract) := do
      let job ← (← FnReader.records "statement" text).foldlM (Job.line table false) {}
      let (defs, c) ← FnRead.readFunction arm ⟨(P.acc.map (·.toUInt8)).toArray⟩
      return ((job.fns.getLast?.getD { name := "" }).code.reverse, defs, c)
    match read with
    | .error e => IO.println s!"{name} {e}"
    | .ok (code, defs, c) =>
      let starts := (code.map (·.1) ++ (code.getLast?.map (·.2.next)).toList).toArray
      IO.println s!"{name} {fn_verify.verify_object obj called want} {codeOk E arm code (fun k => starts.getD k 0) callee} {says arm (told P.acc) c defs 64}"
  return 0
