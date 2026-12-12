import Reader
/-!
Inspect the straight prefix through the first select. This uses the
verifier's own symbolic transitions and the supplied items, not proof
search. It is not a verdict on a job or an audit of an object.
-/
open Ode

private def inspectPack (ctx : Ctx) (s t : Sym) (c : Contract) (pc : Nat) : IO Unit := do
  let some sp := s.sp | throw (IO.userError "stack")
  let input := callFrameTouchB (callTouch ctx s c) c
  let .frame cw _ _ [key] plan ← IO.ofExcept (callB ctx input sp c)
    | throw (IO.userError "packing call shape")
  let value := keyToSVal ctx input key
  let retained := coversFrameRun t cw 8
  match key with
  | .wbytes ids =>
    let [(_, r, count)] := c.bytesConsts | throw (IO.userError "input signature")
    let some cf := frameAt s r | throw (IO.userError "local input")
    let some fr := input.frameRuns.find? (fun fr => fr.off == cf) | throw (IO.userError "producer")
    let prefixOK := frameRunIds input cf ids.length 0 == some ids
    let some row := t.frame.lookup cw | throw (IO.userError "first packed word")
    IO.println s!"local {pc} {count} {fr.len} {fr.elemBytes} {ids.length} {prefixOK} {value.isSome} {plan.isSome} {retained} {showRowSparse row}"
  | .span .. => IO.println s!"input {pc} {value.isSome} {plan.isSome} {retained}"
  | _ => throw (IO.userError "packing input")

private def inspect (job : Job) : IO Unit := do
  let [a, b, f] := job.fns | throw (IO.userError "expected two helpers and an export")
  if a.name != "h0" || b.name != "h1" || !f.places.isEmpty || !f.checks.isEmpty || f.contract.decreases.isSome then
    throw (IO.userError "component shape")
  -- There are no clears, checks, places or extra facts before the calls.
  if f.proof.any (fun | .clear .. | .know .. | .tag "next" _ => true | _ => false) then
    throw (IO.userError "additional proof action")
  let ctx : Ctx :=
    { code := f.code, contract := f.contract, defs := job.defs,
      callees := [(b.name, b.contract), (a.name, a.contract)],
      pieces := job.pieces, piece := f.piece, features := f.features }
  let mut s := entrySym ctx
  let mut pc := 0
  let mut items := Items.ofList f.proof
  for (atPc, i) in f.code do
    if atPc != pc then throw (IO.userError "not a straight prefix")
    let (ways, rest) ← IO.ofExcept (symNext ctx s i items)
    let (t, .at endPc) :: tail := ways | throw (IO.userError "no continuation")
    if callTarget i == some b.name then inspectPack ctx s t b.contract pc
    if let .select dst .. := shape i.effect then
      let some reg := ctx.regOf i.bind dst | throw (IO.userError "destination")
      let row := t.reg reg
      let named := t.spec.any fun | .value _ x => Lin.same x row | _ => false
      IO.println s!"select {pc} {endPc} {rest.next} {named} {plain t.facts row} {showRowSparse row}"
      return
    if !tail.isEmpty then throw (IO.userError "split before select")
    pc := endPc
    s := t
    items := rest
  throw (IO.userError "no select")

def main (args : List String) : IO Unit := do
  let [table, st, pf] := args | throw (IO.userError "expected TABLE STATEMENT RAW_PROOF")
  let tab ← IO.ofExcept (readTable (← IO.FS.readFile table))
  let read (job : Job) (path : String) (proof : Bool) : IO Job := do
    let lines := ((← IO.FS.readFile path).splitOn "\n").map fun s => s.replace "\r" ""
    IO.ofExcept (lines.foldlM (Job.line tab proof) job)
  let decls ← read {} st false
  let job ← read decls pf true
  inspect (← IO.ofExcept job.finishChecked)
