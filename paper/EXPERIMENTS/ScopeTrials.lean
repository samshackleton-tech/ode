import VerdictScope

/-! Fixed examples for verdict equality. Each list is a mathematical
input to the verifier, not a linked collection of definitions. -/
namespace ScopeTrials
open Ode DelayLocal DelayCaller DelayProofs FuturePieces

private def expect (label : String) (got want : Option String) : IO Unit := do
  unless got == want do throw (IO.userError s!"{label}: expected {want}, got {got}")

private def jump (s : String) : Instr :=
  ⟨[.jump (.name "I") none], [("I",s)], 5, none⟩

private def ask : Contract :=
  { returns := none, stack := 0, args := [("a0", .number)], hidden := ["a0"], result := some "v", resultHidden := some ["a0"] }

private def strict : Contract := { ask with resultHidden := none }

private def relay : Fn := { name := "relay", contract := ask, code := [(0,jump "other")] }

private def self : Fn :=
  { name := "again", contract := { ask with hidden := [], resultHidden := none, decreases := some "a0" },
    code := [(0,jump "again")] }

private def weak : Contract := {ask with resultHidden := some []}

private def tailTests : IO Unit := do
  let first := fun c => verdictOne
    { code := relay.code, contract := ask, defs := [], callees := [("other",c)] } []
  let test := fun xs => verdictFrom [] [] xs [relay]
  let strong := ("other",strict)
  let loose := ("other",weak)
  let extra := ("third",ask)
  let missing := some "refused: a tail call of other, which is not a function shown before this one\nin relay"
  let duplicate := some "refused: two functions are named relay"
  let second := some "for `result depends on`: refused: at a tail call, the returned value may depend on data kept out of the trace\nin relay"
  expect "first strict" (first strict) none
  expect "first weak" (first weak) none
  expect "both strict" (test [strong]) none
  expect "different answer also suffices" (test [("other",ask)]) none
  expect "second weak" (test [loose]) second
  expect "absent" (test []) missing
  expect "other name" (test [extra]) missing
  expect "first strong" (test [strong,loose]) none
  expect "first weak in list" (test [loose,strong]) second
  expect "different name first" (test [extra,loose]) second
  expect "new name conflicts" (test [("relay",ask),strong]) duplicate
  expect "before missing" (test [("relay",weak)]) duplicate
  expect "after definition" (verdictFrom [] [] [strong] [relay, relay]) duplicate
  let later := {relay with name := "later", code := [(0,jump "relay")]}
  expect "earlier definition" (verdictFrom [] [] [strong] [relay,later]) none
  expect "later name conflicts" (verdictFrom [] [] [("later",weak),strong] [relay,later])
    (some "refused: two functions are named later")
  IO.println "tail, second pass, first match and duplicate guards"

private def selfTests : IO Unit := do
  let extra := ("third",weak)
  let collision := some "refused: two functions are named again"
  let missing := some "refused: a tail call of again, which is not a function shown before this one\nin again"
  let tail := some "refused: a tail call requires the same machine, sp at entry, preserved registers and link restored and kept by the callee, and no stack-frame operand\nin again"
  expect "no self binding" (verdictFrom [] [] [] [{self with contract := strict}]) missing
  expect "self binding" (verdictFrom [] [] [] [self]) tail
  expect "self and extra" (verdictFrom [] [] [extra] [self]) tail
  expect "duplicate before self binding" (verdictFrom [] [] [("again",strict)] [self]) collision
  let regular := {self with
    code := [(0,DelayCode.transfer true "again")],
    contract := {self.contract with arm64 := true}}
  let msg := verdictFrom [] [] [] [regular]
  unless msg.any (fun s => s.startsWith "need entail\n" && s.endsWith "gs -1\n\nin again") do
    throw (IO.userError "expected the strict decrease obligation")
  expect "same decrease" (verdictFrom [] [] [extra] [regular]) msg
  expect "duplicate before ordinary call" (verdictFrom [] [] [("again",weak)] [regular]) collision
  IO.println "tail and ordinary self calls"

private def delayTests (arm hi : Bool) : IO Unit := do
  let name := "ode_kevlcaqifccouqank7jshn44jgfddrdmaozpvpgem6rvlp7nhlhq"
  let ctx := context arm hi name
  let tape := items arm hi
  let chosen := (name,count arm)
  let more := (name,{count arm with stack := 17})
  let extra := ("third",weak)
  let test := fun xs => verdict {ctx with callees := xs} tape
  let stack := some "refused: a call needs more stack than this function's contract allows"
  expect "chosen" (test [chosen]) none
  expect "extra first" (test [extra,chosen]) none
  expect "extra last" (test [chosen,extra]) none
  expect "shadow" (test [chosen,more]) none
  expect "changed first" (test [more,chosen]) stack
  expect "only changed" (test [more]) stack
  expect "machine" (test [(name,count (!arm))])
    (some "refused: caller and callee must agree on the machine and return link")
  expect "missing" (test [extra])
    (some s!"refused: a call of {name}, which is not a function shown before this one")
  for n in [:tape.length] do
    let front := tape.take n
    let why := verdict ctx front
    unless why.isSome do throw (IO.userError "expected a further obligation")
    expect "front" (verdict {ctx with callees := [extra,chosen,more]} front) why
  IO.println s!"{if arm then "arm64" else "x86_64"} {if hi then "high" else "low"} {tape.length} prefixes"

#eval tailTests
#eval selfTests
#eval do
  for arm in [false,true] do
    for hi in [false,true] do delayTests arm hi

end ScopeTrials
