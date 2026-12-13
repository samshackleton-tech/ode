import DelayLocal

/-! Repeat the four judgments and change one thing at a time. -/
namespace DelayTrials
open Ode DelayProofs DelayLocal

private def require (p : Bool) (why : String) : IO Unit := do
  unless p do throw (IO.userError why)

private def expect (ctx : Ctx) (xs : List Item) (what : String) : IO Unit := do
  let some msg := verdict ctx xs | throw (IO.userError s!"expected {what}")
  let reply := String.intercalate " / " ((msg.splitOn "\n").filter fun s =>
    !s.isEmpty && !s.startsWith "fs ")
  require (reply == what) s!"expected {what}, got {reply}"

private def editCode (ctx : Ctx) (old new : String) : Ctx :=
  { ctx with code := ctx.code.map fun (pc,ins) =>
    (pc, { ins with bind := ins.bind.map fun (name,val) =>
      (name, if name == "I" && val == old then new else val) }) }

private def experiment (dep : String) (arm hi : Bool) : IO Unit := do
  let ctx := context arm hi dep
  let tape := items arm hi
  let arch := if arm then "arm64" else "x86_64"
  let side := if hi then "high" else "low"
  let arith := "refused: a proof of arithmetic does not show what is to be shown"
  let order := "refused: lt, eq or gt is expected"
  let below := "refused: lt or ge is expected"
  require (verdict ctx tape == none) "original failed"
  for goal in [false,true] do
    for isa in [false,true] do
      if goal != hi || isa != arm then
        expect (context isa goal dep) tape (if !goal then below else if hi then arith else order)
  for k in [1,2,3] do
    if k != (if hi then 1 else 2) then
      let c := if hi then {ctx.contract with atLeast := [("a0",k)]}
        else {ctx.contract with bounds := [("a0",k)]}
      expect {ctx with contract := c} tape (if hi then arith else order)
  for (a,b) in [("0x401","0x400"),("0x40","0x41"),("0x1","0x2")] do
    let changed := editCode ctx a b
    let diff := (ctx.code.zip changed.code).filter fun (x,y) => x != y
    require (diff.length == 1) "expected one changed instruction"
    expect changed tape (if !hi && a == "0x40" then
      "refused: a proof of arithmetic does not show that no input goes this way" else arith)
  if !hi then
    let stop := s!"need below / gs 0 {CallGuard.arg arm}:-1"
    expect ctx [] stop
    for k in [0,1022,1023,1024] do
      let line : Arithmetic.Row := ⟨List.replicate (CallGuard.arg arm) 0 ++ [1], k⟩
      expect ctx [.know line] (if k == 1023 then
        s!"need entail / gs -1 {if arm then 33 else 17}:1" else stop)
  let mut proofs := 0
  let mut rows := 0
  let mut steps := 0
  for j in [:tape.length] do
    require (verdict ctx (tape.eraseIdx j)).isSome s!"item {j}"
    if let some (.proof rs ss) := tape[j]? then
      proofs := proofs+1
      rows := rows+rs.length
      steps := steps+ss.length
      for k in [:ss.length] do
        require (verdict ctx (tape.set j (.proof rs (ss.eraseIdx k)))).isSome s!"step {j} {k}"
      for k in [:rs.length] do
        let changed := rs.modify k fun r => {r with constant := r.constant + 2^128}
        require (verdict ctx (tape.set j (.proof changed ss))).isSome s!"premise {j} {k}"
  IO.println s!"{arch} {side} items {tape.length} groups {proofs} rows {rows} steps {steps}"

def replay (args : List String) : IO Unit := do
  let [dep] := args | throw (IO.userError "expected IMPORT")
  for arm in [false,true] do
    for hi in [false,true] do experiment dep arm hi

end DelayTrials
