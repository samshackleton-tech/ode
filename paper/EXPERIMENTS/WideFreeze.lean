import WideProof

/-! This experiment takes the compiled client from the byte study.
The input declaration list is different. Bind it to the wider
judgment, not to a verdict for the earlier experiment. -/
namespace WideFreeze
open Ode SessionOrder WideOrder WideProof
open Substitution (exportsOf)

/-- The client proof before any new supplier exists. The local result
uses all three parameterized operations. The external result needs
only the agreement on machine calls. -/
def Claim (arm : Bool) (imports : List (String × Contract)) (fn : Fn)
    (defs : List Def) (wanted : Contract) :=
  (∀ d : Bodies, (defs ++ (dictionary d).tail) = dictionary d ∧
    verdictFrom [] (dictionary d) imports [fn] = none) ∧
  ∀ w : List Program, Agreement w arm width → Linked w [fn] →
    Selected.Entry w [] defs fn.name wanted

theorem freeze (arm : Bool) (f : Features) :
    Claim arm (LawOrder.roles arm width) (client arm f) [goal] (order arm) :=
  ⟨fun d => ⟨rfl,WideCaller.parametric arm d f⟩,fun _ agreement => agreement.close⟩

private def declaration (f : Features) (fn : Fn) : Bool :=
  decide (fn = { name := fn.name, contract := fn.contract, features := f })

private def report (arm : Bool) (deps : List Fn) (fn : Fn) (wanted : Contract) (defs : List Def)
    (_ : Claim arm (exportsOf deps []) fn defs wanted) : String :=
  s!"{fn.name} {fn.code.length} instructions, {deps.length} declarations, {fn.proof.length} deductions"

open HelperDelivery (confirm)

private def inspect (arm : Bool) (tab : MachineTable) (root label : String) : IO String := do
  let path := root ++ "/" ++ label
  let j ← IO.ofExcept (← Job.readPair tab (path ++ ".statement") (path ++ ".proof"))
  IO.ofExcept (j.checkSections (some "client"))
  unless j.pieces.isEmpty && j.defs.isEmpty && j.sections.size == 1 do
    throw (IO.userError "extra material")
  let [a,b,c,fn] := j.fns | throw (IO.userError "missing declaration")
  let deps := [a,b,c]
  unless deps.all (declaration tab.features) do throw (IO.userError "expected declarations")
  let roles ← confirm (exportsOf deps [] = LawOrder.roles arm width) "different promises"
  let chosen ← IO.ofExcept (← Job.readFile tab false {} (root ++ "/order.statement"))
  let chosen ← IO.ofExcept chosen.finishChecked
  let [g] := chosen.fns | throw (IO.userError "expected one order")
  unless chosen.pieces.isEmpty && g.name == SessionOffer.symbol && declaration tab.features g do
    throw (IO.userError "different order")
  let outside ← confirm (g.contract = order arm) "different contract"
  let formula ← confirm (chosen.defs = [goal]) "different formula"
  let same ← confirm (fn = client arm tab.features) "different caller"
  return report arm deps fn g.contract chosen.defs (by
    rw [roles.down,same.down,outside.down,formula.down]
    exact freeze arm tab.features)

private def expected := [
  ("old","different promises"),("swap","different caller"),
  ("route01","different caller"),("route02","different caller"),("route03","different caller"),
  ("route13","different caller"),("route23","different caller"),
  ("drop-start","missing declaration"),("drop-feed","missing declaration"),
  ("drop-readout","missing declaration"),("permute","different promises"),
  ("budget","different promises"),("compose","different caller"),
  ("extra","different caller"),("duplicate","refused: duplicate `for client`"),
  ("missing","refused: no proof section `for client`"),("wrong","refused: no proof section `for client`")]
  ++ (List.range 4).map (fun i => (s!"limit{i}","different promises"))

def replay (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected DIRECTORY")
  for (arm,arch,path) in
      [(false,"x86_64","../core/x86.tab"),(true,"arm64","../arm64/arm64.tab")] do
    let tab ← IO.ofExcept (readTable (← IO.FS.readFile path))
    let check := inspect arm tab (dir ++ "/" ++ arch)
    let ok ← check "client"
    IO.println s!"{arch} {ok}"
    for (name,why) in expected do
      let result ← try check name catch e => pure e.toString
      unless result == why do throw (IO.userError s!"{name}: {result}, expected {why}")
    unless (← check "crlf") == ok && (← check "client") == ok do
      throw (IO.userError "repeat differs")
    IO.println s!"{arch} {expected.length} changes stopped, same after CRLF and repeat"

end WideFreeze

#print axioms WideFreeze.freeze
