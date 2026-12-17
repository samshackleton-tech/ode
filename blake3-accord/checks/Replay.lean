import AccordPlain

open AccordBlake
open AccordTree
open Ode

/-- The extra layout equations occur only in the parallel order. -/
private def extra (ds : List Def) (wide : Bool) (core : Blocks ds) :
    Except String (PLift (wide = true → Layout ds)) := do
  if h : wide = true then
    let layout ← readLayout ds core
    return ⟨fun _ => layout.down⟩
  else return ⟨fun yes => (h yes).elim⟩

/-- One check of both the complete formula and the actual decoded proof. -/
def verifyPlain (job : Job) (name : String) (arm wide : Bool) :
    Except String (PLift (Computes job name arm wide)) := do
  job.checkSections none
  match last : job.fns.getLast? with
  | none => throw "no entry"
  | some f =>
    if base : BaseShape job.defs wide then
      let more ← extra job.defs wide base.2.1.1
      have shape : Shape job.defs wide := ⟨base, more.down⟩
      if interface : f.name = name ∧ f.contract = order arm wide then
        if proof : verdictAll job.pieces job.defs job.fns = none then
          let schedule := certify shape.1.1 last interface.1 interface.2 proof
          return ⟨computes shape schedule⟩
        else throw "proof"
      else throw "entry"
    else throw (if Matches job.defs wide then "equations" else "schedule")

/-- `vectors` evaluates the independent model, not the machine or its proof. -/
def main (args : List String) : IO UInt32 := do
  if let "vectors" :: lengths := args then
    for s in lengths do
      let some n := s.toNat? | return 2
      let input := (List.range n).map fun i => i % 251
      IO.println (String.intercalate " " ((AccordBlake.digest input).map toString))
    return 0
  let [table, isa, name, statement, proof] := args | return 2
  unless ["avx", "avx512", "arm64"].contains isa do return 2
  let tab ← IO.ofExcept (Ode.readTable (← IO.FS.readFile table))
  let job ← IO.ofExcept (← Job.readPair tab statement proof)
  match verifyPlain job name (isa == "arm64") (isa == "avx512") with
  | .ok _ => IO.println "plain hash matches"; return 0
  | .error why => IO.println s!"different {why}"; return 1
