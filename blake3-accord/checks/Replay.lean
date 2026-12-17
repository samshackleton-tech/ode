import AccordSerial

/-! These inputs come from the same audited object. They are private to
this replay, not files that the producer must supply. -/
namespace AccordTree
open Ode AccordBlake

/-- Keep the schedule theorem for either case. Require the result against
`digest` as well for a serial entry. -/
def Result (job : Job) (name : String) (arm wide : Bool) : Prop :=
  Scheduled job name arm wide ∧ (wide = false → Computes job name arm)

/-- Match every serial definition before replaying the proof. The wide
case matches the tree and entry, with Parts still explicit. -/
def replay (job : Job) (name : String) (arm wide : Bool) : Except String (PLift (Result job name arm wide)) := do
  job.checkSections none
  match last : job.fns.getLast? with
  | none => throw "no entry"
  | some f =>
    if shape : Matches job.defs wide then
      if allDefs : wide = false → SerialShape job.defs then
        if interface : f.name = name ∧ f.contract = order arm wide then
          if proof : verdictAll job.pieces job.defs job.fns = none then
            have scheduled := certify shape last interface.1 interface.2 proof
            return ⟨scheduled, fun narrow => computes (allDefs narrow) (narrow ▸ scheduled)⟩
          else throw "proof"
        else throw "entry"
      else throw "equations"
    else throw "schedule"
end AccordTree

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
  match AccordTree.replay job name (isa == "arm64") (isa == "avx512") with
  | .ok _ =>
    IO.println (if isa == "avx512" then "schedule matches under Parts" else "plain hash matches")
    return 0
  | .error why => IO.println s!"different {why}"; return 1
