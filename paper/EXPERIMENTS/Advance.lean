import Reader
import Advice

/- Author-side experiment. Give a name to a *formal*, not a call number.
The only product is a proposed `open` item for the ordinary proof language. -/
open Ode

namespace Advance

/-- Among the calls related to the left operand, look for the predecessor
of the right operand at argument j. Do not use the order of the candidates. -/
def predecessors (facts : List SFact) (lhs rhs : SCall) (j : Nat) : List SCall :=
  match rhs.args[j]? with
  | some (.lin goal) =>
    (reach facts (facts.length + 1) [lhs]).filter fun c =>
      c.f == rhs.f && match c.args[j]? with
        | some (.lin old) => Lin.same (Lin.add old (Lin.const 1)) goal
        | _ => false
  | _ => []

/-- This prototype handles a direct wrapper over one recursive definition.
The wrapper's formal names and the actual equalities come from replay. -/
def suggest (ctx : Ctx) (formal : String) (s : Sym) (goal : SFact) (calls : List SCall) : String := Id.run do
  let .same lhs rhs := goal | return "stop expected an equality of calls"
  let some d := findDef ctx.defs rhs.f | return "stop missing definition"
  let [(_, j)] := d.params.zipIdx.filter (fun (x, _) => x == formal)
    | return "stop expected one matching formal"
  let choices := predecessors s.spec lhs rhs j
  let [old] := choices | return s!"stop {choices.length} predecessors"
  let .call name _ := d.body | return "stop expected a direct wrapper"
  let some inner := findDef ctx.defs name | return "stop missing inner definition"
  if !exprCallsFn name inner.body then return "stop expected recursion"
  -- An equal call is not necessarily the expansion. Evaluate the wrapper
  -- itself to recover its exact arguments. Do not add that fact to s.
  let slot (c : SCall) := match calls.zipIdx.filter (fun (other, _) => c == other) with
    | [(_, k)] => toString k
    | _ => "-"
  let step := match openCall ctx s old (Items.ofList []) with
    | .ok (expanded, _) => match expanded.spec with
      | .same a b :: _ => if a == old && b.f == name then slot b else "-"
      | _ => "-"
    | _ => "-"
  return s!"plan {slot old} {step} {slot rhs}"

/-- A specification question gets advice. This neither assumes a row nor
answers the question in either verifier. -/
def advise (ctx : Ctx) (formal : String) (s : Sym) (g : SFact) (cs : List SCall) : String :=
  specMetaFor ctx s g cs ++ "choice " ++ suggest ctx formal s g cs ++ "\n"

def atIndex (k : Int) (x : Int) : SCall := ⟨"walk", [.lin (Lin.const k), .lin (Lin.const x)]⟩

def testAmbiguity : Bool :=
  let l : SCall := ⟨"initial", []⟩
  let a := atIndex 4 7
  let b := atIndex 4 9
  let r := atIndex 5 1
  let facts := [SFact.same l a, SFact.same l b]
  let ctx := { (default : Ctx) with defs := [⟨"walk", ["i", "x"], .num 0⟩] }
  let refuses (fs : List SFact) :=
    suggest ctx "i" { (default : Sym) with spec := fs } (.same l r) [l, a, b, r] == "stop 2 predecessors"
  refuses facts && refuses facts.reverse &&
    (predecessors [.same l b] l r 0) == [b] && (predecessors facts l r 1).isEmpty

#guard testAmbiguity

-- wrap(4) == iter(2) is a fact here. Its definition still says iter(4).
def testExpansion : Bool :=
  let l : SCall := ⟨"initial", []⟩
  let app (f : String) (k : Int) : SCall := ⟨f, [.lin (Lin.const k)]⟩
  let old := app "wrap" 4
  let rhs := app "wrap" 5
  let other := app "iter" 2
  let actual := app "iter" 4
  let wrapper : Def := ⟨"wrap", ["i"], .call "iter" (.cons (.name "i") .nil)⟩
  let step : Def := ⟨"iter", ["i"], .ifx (.bin ">=" (.name "i") (.num 5)) (.num 0)
    (.call "iter" (.cons (.bin "+" (.name "i") (.num 1)) .nil))⟩
  let ctx := { (default : Ctx) with defs := [wrapper, step] }
  let s := { (default : Sym) with spec := [.same l old, .same old other] }
  let cs := [l, old, other, rhs]
  suggest ctx "i" s (.same l rhs) cs == "plan 1 - 3" &&
    suggest ctx "i" { s with spec := .same actual old :: s.spec } (.same l rhs) (cs ++ [actual]) == "plan 1 4 3"

#guard testExpansion

end Advance

/-- Read the frozen declaration prefix once. A blank line asks for the
next ordinary obligation. The client only appends; it cannot remove premises. -/
def main (args : List String) : IO Unit := do
  let [tab, st, header, sym, formal] := args | throw (IO.userError "TABLE STATEMENT HEAD FUNCTION FORMAL")
  let table ← IO.ofExcept (readTable (← IO.FS.readFile tab))
  let readLines (path : String) : IO (List String) := do
    return ((← IO.FS.readFile path).replace "\r" "").splitOn "\n"
  let program ← IO.ofExcept ((← readLines st).foldlM (Job.line table false) {})
  let initial ← IO.ofExcept ((← readLines header).foldlM (Job.line table true) program)
  if initial.cur != some sym then throw (IO.userError "head ends in another function")
  let job ← IO.ofExcept initial.finishChecked
  let some f := job.fns.find? (·.name == sym) | throw (IO.userError "missing function")
  let prior := (job.fns.takeWhile (·.name != sym)).reverse.map fun g => (g.name, g.contract)
  if f.contract.decreases.isSome then throw (IO.userError "expected a loop, not a recursive function")
  let ctx : Ctx := {
    code := f.code, contract := f.contract, defs := job.defs,
    places := f.places, checks := f.checks, callees := prior, pieces := job.pieces,
    piece := f.piece, features := f.features }
  let ctx := { ctx with advice := { specMeta := Advance.advise ctx formal } }
  let mut state := { initial with fns := initial.fns.filter (·.name == sym) }
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let record := if line.endsWith "\r\n" then (line.dropEnd 2).toString
      else if line.endsWith "\n" then (line.dropEnd 1).toString else line
    if !record.isEmpty then
      if !["t", "r", "s", "q"].contains ((words record).headD "") then
        throw (IO.userError "expected a proof decision or arithmetic record")
      state ← IO.ofExcept (Job.line table true state record)
    else
      IO.ofExcept state.checkEnd
      let [target] := state.fns | throw (IO.userError "expected one target")
      let msg := (locateRefusal ctx target.proof.reverse).getD "complete"
      output.putStr (msg ++ "\n.end\n")
      output.flush
  IO.ofExcept state.checkEnd
