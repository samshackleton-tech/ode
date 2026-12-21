import Core
/-!
Advice for a PROVER's helper. Nobody relies on this file, and `odeverify` is built without it.

Before an `ensures` of a run of words, and before a call, the proof file may give rows for the verifier
to show from the facts and then keep among them (`know` items; `symKnow` in Core.lean). Which rows are
worth giving is found here, for `odeprove` to print where a proof that is still being written has run
out at such a point (`need know`): the prover then tries to show one of them.

- Before an `ensures` of a run of words: the first comparison of two numbers that stops the working out
  of the specification's words, because no one fact says how the two compare (`wask`, which goes the way
  `weval` goes). Two rows are proposed: the first number is below the second, or it is not.
- Before a call: the bounds of the parts of runs handed over that the call's rules will look for among
  the facts and that no one fact says (`callNeeds`).
-/
namespace Ode
open Arithmetic (Row Step)

/-- Among numbers gone through in order, of each of which something is worked out: where it is not
followed of one of them (and, with `first`, was not followed and true of one before): that number; or,
with `middle`, the middle one of the run of numbers from there on of which it is not followed.
(Where the thing is a comparison that turns once along the numbers, as `1024 * k < len` does along the
powers of two, a row about the middle one says it of half the run at once: six rows for sixty-four
powers. Where it does not turn once, the row about the middle one may be one that cannot be shown,
though a search from the first would have ended before it: the prover then finds no proof.) -/
def askAt (first middle : Bool) (followed : Int → Option WVal) (l : List Int) : Option Int :=
  let rest := l.dropWhile fun n =>
    match followed n with
    | some (.bool true) => !first
    | some _ => true
    | none => false
  match rest with
  | [] => none
  | n :: more =>
    if (followed n).isSome then none
    else if !middle then some n
    else
      let run := n :: more.takeWhile fun m => (followed m).isNone
      run[run.length / 2]?

mutual
  /-- Where `weval` does not follow the expression because two numbers are compared (or one taken from
  the other, or a part of a run of bytes is to end within it) and the facts do not say at once how they
  compare: those two numbers, the first such in `weval`'s order. -/
  def wask (ctx : Ctx) (look : Node → Option Nat) (s : Sym) : Nat → List (String × WVal) → SExpr → Option (Row × Row)
    | 0, _, _ => none
    | fuel + 1, env, e =>
      if (weval ctx look s (fuel + 1) env e).isSome then none
      else
        match e with
        | .bin op a b =>
          match weval ctx look s fuel env a, weval ctx look s fuel env b with
          | some x, some y =>
            let pair := fun (p q : Row) =>
              -- (only where `wnum` turns on how the two compare)
              if !(op == "-" || op == "==" || op == "<" || op == ">=" || op == "<=" || op == ">") then none
              -- `==`, where the first is known to be no less than the second: is the second below the first?
              else if op == "==" && plain s.facts (Lin.sub p q) then some (q, p)
              else if op == "<=" || op == ">" then some (q, p)
              else some (p, q)
            (match x, y with
             | .num p, .num q => pair p q
             | .num p, .int m => pair p (Lin.const m)
             | .int m, .num q => pair (Lin.const m) q
             | _, _ => none)
          | none, _ => wask ctx look s fuel env a
          | some _, none => wask ctx look s fuel env b
        | .ifx c a b =>
          match weval ctx look s fuel env c with
          | some (.bool true) => wask ctx look s fuel env a
          | some (.bool false) => wask ctx look s fuel env b
          | some _ => none
          | none => wask ctx look s fuel env c
        | .index a i => (wask ctx look s fuel env a).orElse fun _ => wask ctx look s fuel env i
        | .call f args =>
          match wevalList (weval ctx look s fuel env) args with
          | none => waskList ctx look s fuel env args
          | some vs =>
            if f == "len" || own.contains f then none
            else
              match findDef ctx.defs f with
              | some d => if d.params.length == vs.length then wask ctx look s fuel (d.params.zip vs) d.body else none
              | none => none
        | .list items => waskList ctx look s fuel env items
        | .letx x e1 rest =>
          match weval ctx look s fuel env e1 with
          | some v => wask ctx look s fuel ((x, v) :: env) rest
          | none => wask ctx look s fuel env e1
        | .each e1 x a b =>
          match weval ctx look s fuel env a, weval ctx look s fuel env b with
          | some (.int lo), some (.int hi) =>
            match askAt false false (fun n => weval ctx look s fuel ((x, .int n) :: env) e1) ((List.range (hi - lo).toNat).map fun (k : Nat) => lo + (k : Int)) with
            | some n => wask ctx look s fuel ((x, .int n) :: env) e1
            | none => none
          | none, _ => wask ctx look s fuel env a
          | _, _ => wask ctx look s fuel env b
        | .withx a puts => (wask ctx look s fuel env a).orElse fun _ => waskList ctx look s fuel env puts
        | .slice a lo hi =>
          match weval ctx look s fuel env a, weval ctx look s fuel env lo, weval ctx look s fuel env hi with
          | some (.region _ l), some (.int i), some (.int j) =>
            if 0 ≤ i ∧ i ≤ j then some (Lin.var l, Lin.const j) else none        -- is the run shorter than the part's end?
          | some (.region _ l), some (.int i), some (.num j) =>
            if 0 ≤ i then (if plain s.facts (Lin.sub j (Lin.const i)) then some (Lin.var l, j) else some (j, Lin.const i)) else none
          | none, _, _ => wask ctx look s fuel env a
          | some _, none, _ => wask ctx look s fuel env lo
          | some _, some _, none => wask ctx look s fuel env hi
          | _, _, _ => none
        | .record _ items => waskList ctx look s fuel env items
        | .field e1 _ => wask ctx look s fuel env e1
        | .theNumber greatest x a b cond =>
          match weval ctx look s fuel env a, weval ctx look s fuel env b with
          | some (.int lo), some (.int hi) =>
            let among := (List.range (hi - lo).toNat).map fun (k : Nat) => lo + (k : Int)
            match askAt true false (fun n => weval ctx look s fuel ((x, .int n) :: env) cond) (if greatest then among.reverse else among) with
            | some n => wask ctx look s fuel ((x, .int n) :: env) cond
            | none => none
          | none, _ => wask ctx look s fuel env a
          | _, _ => wask ctx look s fuel env b
        | .thePower greatest x cond =>
          let among := (List.range 64).map fun (k : Nat) => (2 : Int) ^ k
          match askAt true true (fun n => weval ctx look s fuel ((x, .int n) :: env) cond) (if greatest then among.reverse else among) with
          | some n => wask ctx look s fuel ((x, .int n) :: env) cond
          | none => none
        | _ => none
  /-- The first of the things of a list that `weval` does not follow: what is proposed there. -/
  def waskList (ctx : Ctx) (look : Node → Option Nat) (s : Sym) : Nat → List (String × WVal) → SExpr → Option (Row × Row)
    | fuel, env, .cons a rest =>
      if (weval ctx look s fuel env a).isSome then waskList ctx look s fuel env rest else wask ctx look s fuel env a
    | _, _, _ => none
end

/-- Before an `ensures` of a run of words: where a comparison stops the working out of the
specification's words, the two rows of which one is to be shown: the first number is below the second;
or it is not. (None where a number speaks of an unknown that is not in use.) -/
def ensureRows (ctx : Ctx) (s : Sym) (e : EnsureW) : List Row :=
  match e.value with
  | .call _ (.cons x .nil) =>
    match wask ctx s.tab.find s WFUEL (wenv ctx.contract) x with
    | some (a, b) =>
      if a.coeff.length ≤ s.nvars ∧ b.coeff.length ≤ s.nvars then [Lin.sub (Lin.sub b a) (Lin.const 1), Lin.sub a b] else []
    | none => []
  | _ => []

/-- The rows a call's rules look for among the facts: that each part of a run of bytes with a length
that the called function is given ends within the run, and does not begin before it. -/
def callNeeds (ctx : Ctx) (s : Sym) (c : Contract) : List (String × Kind) → List Nat → List Row
  | (_, .fixed n) :: args, r :: regs =>
    (match findOut (s.reg r) ctx.contract.fixeds 0 with
     | some _ => []
     | none =>
       match findRegion (s.reg r) ctx.contract.regions 0 with
       | some (.region k off) =>
         match Lin.isConst off, ctx.contract.regions[k]? with
         | some c0, some (_, l) => [Lin.sub l.row (Lin.const (c0 + n))]
         | _, _ => []
       | _ => []) ++ callNeeds ctx s c args regs
  | (_, .bytes len) :: args, r :: regs =>
    (match c.regOf len with
     | some l =>
       match findRegion (s.reg r) ctx.contract.regions 0 with
       | some (.region k off) =>
         match ctx.contract.regions[k]? with
         | some (_, lb) => [off, s.reg l, Lin.sub lb.row (Lin.add off (s.reg l))]
         | none => []
       | _ => []
     | none => []) ++ callNeeds ctx s c args regs
  | (_, .bytesConst cnt) :: args, r :: regs =>
    (match findRegion (s.reg r) ctx.contract.regions 0 with
     | some (.region k off) =>
       match ctx.contract.regions[k]? with
       | some (_, lb) => [off, Lin.sub lb.row (Lin.add off (Lin.const cnt))]
       | none => []
     | _ => []) ++ callNeeds ctx s c args regs
  | _ :: args, _ :: regs => callNeeds ctx s c args regs
  | _, _ => []

/-- Before a call: the rows its rules will look for that no one fact says (region bounds, lane region bounds,
and conditional `needsIf` equalities). -/
def laneRegionNeeds (ctx : Ctx) (s : Sym) (ct : Int) (nb : Nat) : Nat → Nat → List Row
  | 0, _ => []
  | count + 1, i =>
    (match s.frame.find? (fun cell => cell.1 == ct + 8 * (i : Int)) with
     | some (_, a) =>
       match findRegion a ctx.contract.regions 0 with
       | some (.region k off) =>
         match Lin.isConst off, ctx.contract.regions[k]? with
         | some c0, some (_, l) => [Lin.sub l.row (Lin.const (c0 + 64 * (nb : Int)))]
         | _, _ => []
       | _ => []
     | none => []) ++ laneRegionNeeds ctx s ct nb count (i + 1)

def callRows (ctx : Ctx) (s : Sym) (c : Contract) : List Row :=
  let laneRows := match c.tables with
    | [(_, tr, count, l)] =>
      match Lin.isConst (s.reg l), frameAt s tr with
      | some nb, some ct => if 0 ≤ nb then laneRegionNeeds ctx s ct nb.toNat count 0 else []
      | _, _ => []
    | _ => []
  let needRows := (c.needs.map fun what =>
    if ctx.contract.needs.any (fun h => featureCovers ctx.features h what) then []
    else (ctx.contract.needsIf.filter fun x => featureCovers ctx.features x.1 what).flatMap fun (_, arg0, k0) =>
      match ctx.contract.regOf arg0 with
      | some r0 => [Lin.sub (Lin.var r0) (Lin.const k0), Lin.sub (Lin.const k0) (Lin.var r0)]
      | none => []).flatten
  (callNeeds ctx s c c.args c.argRegs ++ laneRows ++ needRows).filter fun g =>
    decide (g.coeff.length ≤ s.nvars) && !plain s.facts g

/-- True if specification expression `e` invokes definition `fnName`. -/
def exprCallsFn (fnName : String) : SExpr → Bool
  | .num _ | .name _ | .nil => false
  | .bin _ a b => exprCallsFn fnName a || exprCallsFn fnName b
  | .ifx c a b => exprCallsFn fnName c || exprCallsFn fnName a || exprCallsFn fnName b
  | .index a i => exprCallsFn fnName a || exprCallsFn fnName i
  | .call f args => f == fnName || exprCallsFn fnName args
  | .list xs => exprCallsFn fnName xs
  | .cons a rest => exprCallsFn fnName a || exprCallsFn fnName rest
  | .letx _ e rest => exprCallsFn fnName e || exprCallsFn fnName rest
  | .each e _ a b => exprCallsFn fnName e || exprCallsFn fnName a || exprCallsFn fnName b
  | .slice a lo hi => exprCallsFn fnName a || exprCallsFn fnName lo || exprCallsFn fnName hi
  | .withx a puts => exprCallsFn fnName a || exprCallsFn fnName puts
  | .record _ items => exprCallsFn fnName items
  | .field e _ => exprCallsFn fnName e
  | .theNumber _ _ a b cond => exprCallsFn fnName a || exprCallsFn fnName b || exprCallsFn fnName cond
  | .thePower _ _ cond => exprCallsFn fnName cond

/-- Only a tail call can add a call equality without adding a scalar value. -/
def canForward : SExpr → Bool
  | .call .. | .index .. => true
  | .ifx _ a b => canForward a || canForward b
  | .letx _ _ rest => canForward rest
  | _ => false

/-- Structural call-graph metadata emitted by `odeprove` on `need spec` so `prove.py` can prioritize
frontier calls in the goal's connected component and report exact specification names on refusal.
Never called by `odeverify` (Bob's reliance set is unchanged). -/
def specMetaFor (ctx : Ctx) (s : Sym) (goal : SFact) (calls : List SCall) : String :=
  let goalComp := reach s.spec (s.spec.length + 1) (callsIn goal)
  let rVars (r : Row) : List Nat :=
    r.coeff.zipIdx.filterMap fun (c, i) => if i ≥ 16 && c != 0 then some i else none
  let goalVars0 : List Nat := match goal with
    | .value _ g => rVars g
    | _ => []
  let goalVars : List Nat :=
    if goalVars0.isEmpty then []
    else
      s.facts.foldl (fun acc r =>
        let vs := rVars r
        if vs.length >= 2 && vs.length <= 24 && vs.any goalVars0.contains then
          vs.foldl (fun a v => if a.contains v then a else v :: a) acc
        else acc) goalVars0
  let idxOf (c : SCall) : Int :=
    match calls.zipIdx.find? (fun (c', _) => c' == c) with
    | some (_, i) => i
    | none => -1
  let goalLine := match goal with
    | .value c _ => s!"m goal value {c.f} {idxOf c}\n"
    | .same a b => s!"m goal same {a.f} {idxOf a} {b.f} {idxOf b}\n"
    | .neq _ => ""
    | .definedNat _ _ => ""
  let callLines := calls.zipIdx.map fun (c, idx) =>
    let inGoal := if goalComp.contains c then 1 else 0
    let hasVal := if s.spec.any (fun | .value c' _ => c' == c | _ => false) then 1 else 0
    let deg := s.spec.foldl (fun acc f => match f with
      | .same a b => acc + (if a == c || b == c then 1 else 0)
      | _ => acc) 0
    let (isRec, forward) := match findDef ctx.defs c.f with
      | some d => (if exprCallsFn c.f d.body then 1 else 0, if canForward d.body then 1 else 0)
      | none => (0, 0)
    let nearGoal := if goalVars.isEmpty then 0 else
      if s.spec.any (fun | .value c' v => c' == c && (rVars v).any goalVars.contains | _ => false)
      then 1 else 0
    s!"d {idx} {c.f} {inGoal} {hasVal} {deg} {isRec} {nearGoal} {forward}\n"
  goalLine ++ String.join callLines

/-- During diagnostic replay only, keep symbolic rows distinct from names.
The source tool can then label entry registers with the caller's vocabulary. -/
private def heldRow (r : Row) : String := s!"[{showRowSparse r}]"

private def heldRegion (ctx : Ctx) (i : Nat) : String :=
  match ctx.contract.regions[i]? with
  | some (r, _) => heldRow (Lin.var r)
  | none => s!"region#{i}"

mutual
  private def heldArg (ctx : Ctx) : SVal → String
    | .lin r => heldRow r
    | .bool b => toString b
    | .region i => heldRegion ctx i
    | .slice i off len => s!"slice({heldRegion ctx i}, {heldRow off}, {heldRow len})"
    | .seq n f args eb => s!"seq({n}, {eb}, {f}({String.intercalate ", " (heldArgs ctx args)}))"
    | .inRun w => s!"inRun#{w}"
    | .put base o v _ => s!"put({heldArg ctx base}, {heldRow o}, {heldRow v})"
    | .mutCall _ f args => s!"{f}({String.intercalate ", " (heldList ctx args)})"

  private def heldArgs (ctx : Ctx) : List (Option SVal) → List String
    | [] => []
    | none :: rest => "_" :: heldArgs ctx rest
    | some a :: rest => heldArg ctx a :: heldArgs ctx rest

  private def heldList (ctx : Ctx) : List SVal → List String
    | [] => []
    | a :: rest => heldArg ctx a :: heldList ctx rest
end

private def showCall (ctx : Ctx) (c : SCall) : String :=
  s!"{c.f}({String.intercalate ", " (c.args.map (heldArg ctx))})"

/-- Show arguments and values only on diagnostic replay, not during search. -/
def specMetaAtStop (ctx : Ctx) (s : Sym) (goal : SFact) (calls : List SCall) : String :=
  let detail := match goal with
    | .value c v => s!"equation {showCall ctx c} == {heldRow v}\n"
    | .same a b => s!"equation {showCall ctx a} == {showCall ctx b}\n"
    | _ => ""
  specMetaFor ctx s goal calls ++ detail

/-- Show the call at the stopping point and the actual values in `t held` order. -/
def heldMetaFor (ctx : Ctx) (s : Sym) (needed : SCall) : String :=
  let held := (heldValues s.spec).zipIdx.map fun ((c, v), i) =>
    let opened := s.spec.any fun | .same a _ => a == c | _ => false
    let tag := if opened then "held_eq" else "held"
    s!"{tag} {i} {showCall ctx c} = {heldRow v}\n"
  s!"wanted {showCall ctx needed}\n" ++ String.join held

/-- The frame range is in bounds. Report the first gap in the same order as
`frameRunIds`, relative to this input rather than the caller's stack. -/
private def frameInputError (s : Sym) (off : Int) (n : Nat) : String := Id.run do
  for k in [:n / 4] do
    if (frameWordId s (off + 4 * (k : Int))).isNone then
      return s!"cannot recover every 4-byte word of the local input; first missing word at byte offset {4 * k}"
  return "local input overlaps the call output"

/-- On a failed byte-output call, ask the same rule about each input in
isolation. Use the state at the call, after interning frame words. -/
def inputMetaFor (ctx : Ctx) (s : Sym) (c : Contract) (outFrame : Option (Int × Nat)) : String :=
  String.join ((c.args.zip c.argRegs).zipIdx.filterMap fun ((arg, r), i) =>
    if (calleeB ctx c s outFrame [arg] [r]).isSome then none
    else
      let detail := match arg.2 with
        | .bytes _ => "slice length and address do not identify part of an entry buffer"
        | .bytesConst n =>
          let why := match frameAt s r, s.sp with
            | some off, some sp =>
              if n == 0 || n % 8 != 0 then "local input must cover whole 8-byte cells"
              else if off < sp ∨ off + (n : Int) > 0 then "input extends past the live frame"
              else frameInputError s off n
            | _, _ => "neither an entry buffer range nor a known frame address"
          s!"{n} bytes: {why}"
        | _ => "argument kind not supported by the byte-output call rule"
      some s!"\ninput {i} {detail}")

/-- The advice `odeprove` gives the verifier's rules to print. -/
def adviceFor (ctx : Ctx) : Advice :=
  { ensures := ensureRows ctx, call := callRows ctx,
    sameByte := fun s r o =>
      s.bytes.any fun (_, r', o') =>
        r' == r && !Lin.sameCoeff o.coeff o'.coeff,
    specMeta := specMetaFor ctx,
    heldMeta := heldMetaFor ctx }

/-- Extract variable indices (`>= 16`) mentioned in `gs ...` goal lines of a `need ...` refusal. -/
private def goalVarsOf (msg : String) : List Nat := Id.run do
  let mut out : List Nat := []
  for ln in msg.splitOn "\n" do
    if out.length >= 32 then break
    if ln.startsWith "gs " then
      for tok in (ln.splitOn " ").drop 2 do
        if out.length >= 32 then break
        match tok.splitOn ":" with
        | [iS, cS] =>
          match iS.toNat?, cS.toInt? with
          | some i, some c =>
            if i ≥ 16 && c != 0 && !out.contains i then out := out ++ [i]
          | _, _ => pure ()
        | _ => pure ()
  return out

private def rowVars (r : Row) : List Nat :=
  r.coeff.zipIdx.filterMap fun (c, i) => if i ≥ 16 && c != 0 then some i else none

private def originOfVar (ctx : Ctx) (s : Sym) (v : Nat) : Option (String × List Nat) :=
  let fromKnown := s.known.findSome? fun
    | .xor v' x y => if v' == v then some (s!"vo {v} xor {showRowSparse x} | {showRowSparse y}\n", rowVars x ++ rowVars y) else none
    | .mul64 v' x y => if v' == v then some (s!"vo {v} mul64 {showRowSparse x} | {showRowSparse y}\n", rowVars x ++ rowVars y) else none
    | .and v' x y => if v' == v then some (s!"vo {v} and {showRowSparse x} | {showRowSparse y}\n", rowVars x ++ rowVars y) else none
    | .or v' x y => if v' == v then some (s!"vo {v} or {showRowSparse x} | {showRowSparse y}\n", rowVars x ++ rowVars y) else none
    | .div x m q =>
      if q == v then some (s!"vo {v} div {m} | {showRowSparse x}\n", rowVars x)
      else if q + 1 == v then some (s!"vo {v} mod {m} | {showRowSparse x}\n", rowVars x)
      else none
    | .load v' j c =>
      if v' == v then
        let rbase := match ctx.contract.fixeds[j]? with | some (_, r, _) => r | none => j
        some (s!"vo {v} load64 {rbase} {c}\n", [])
      else none
    | .termVal v' id => if v' == v then some (s!"vo {v} word32 {id}\n", []) else none
    | _ => none
  match fromKnown with
  | some hit => some hit
  | none =>
    match s.bytes.find? fun (v', _, _) => v' == v with
    | some (_, runIdx, off) =>
      let rbase := match ctx.contract.regions[runIdx]? with | some (r, _) => r | none => runIdx
      some (s!"vo {v} byte {rbase} | {showRowSparse off}\n", rowVars off)
    | none =>
      s.spec.findSome? fun
        | .value c row =>
          if row.constant == 0 && varIdx row.coeff 0 == some v then
            some (s!"vo {v} call {showCall ctx c}\n", [])
          else none
        | _ => none

/-- Emit compact `vo ...` variable provenance lines for opaque `vN` unknowns in a `need ...` refusal.
Only called by `odeprove --locate` (`Advice.needMeta`); never used by `odeverify`. -/
def varOrigins (ctx : Ctx) (s : Sym) (msg : String) : String := Id.run do
  if !msg.startsWith "need " || (msg.splitOn "\nvo ").length > 1 then return ""
  let seeds := goalVarsOf msg
  if seeds.isEmpty then return ""
  let mut queue : List (Nat × Nat) := seeds.map fun v => (v, 0)
  let mut seen : List Nat := []
  let mut lines : List String := []
  while !queue.isEmpty && lines.length < 10 && seen.length < 64 do
    match queue with
    | [] => break
    | (v, depth) :: rest =>
      queue := rest
      if !seen.contains v then
        seen := v :: seen
        match originOfVar ctx s v with
        | some (ln, deps) =>
          lines := lines ++ [ln]
          if depth < 2 then
            for d in deps do
              if !seen.contains d && queue.length < 64 then queue := queue ++ [(d, depth + 1)]
        | none => pure ()
  return String.join lines

/-- A control-flow step recorded along the active symbolic path by `odeprove --locate`
(never used by `odeverify` or `verify2`). -/
inductive PathStep where
  | place (pc : Nat) (isJoin : Bool)
  | branch (fromPc toPc : Nat) (taken isSelect : Bool) (facts : List Row) (neqs : List Row)

private def isBranchShape (i : Instr) : Option Bool :=
  match shape i.effect with
  | .jump _ (some _) => some false
  | .select .. => some true
  | _ => none

private def formatPathStep : PathStep → String
  | .place pc isJoin => s!"path-place {pc} {if isJoin then "join" else "loop"}\n"
  | .branch fromPc toPc taken isSelect facts neqs =>
    let dir := if isSelect then (if taken then "sel-t" else "sel-f") else (if taken then "taken" else "fall")
    let fPart := if facts.isEmpty then "" else " ; ".intercalate (facts.map showRowSparse)
    let nPart := if neqs.isEmpty then "" else " ; ".intercalate (neqs.map showRowSparse)
    if !facts.isEmpty then s!"path-branch {fromPc} {toPc} {dir} {fPart}\n"
    else if !neqs.isEmpty then s!"path-neq {fromPc} {toPc} {dir} {nPart}\n"
    else s!"path-branch {fromPc} {toPc} {dir}\n"

/-- Format the active branch trail since the most recent generalized `place` (or function entry),
chronologically, capped at the last 16 branch steps so huge unrolled functions stay compact. -/
private def formatPath (trail : List PathStep) : String :=
  if trail.isEmpty then ""
  else
    let chrono := trail.reverse
    let (origin, branches) := match chrono with
      | .place pc isJoin :: rest => (some (PathStep.place pc isJoin), rest)
      | rest => (none, rest)
    let maxSteps := 16
    let (truncLine, kept) :=
      if branches.length > maxSteps then
        (s!"path-truncated {branches.length - maxSteps}\n", branches.drop (branches.length - maxSteps))
      else ("", branches)
    let hdr := match origin with | some p => formatPathStep p | none => ""
    hdr ++ truncLine ++ String.join (kept.map formatPathStep)

private def appendPath (body : String) (trail : List PathStep) : String :=
  let p := formatPath trail
  if p.isEmpty then body
  else if body.endsWith "\n" then body ++ p else body ++ "\n" ++ p

private def tagPc (pc : Nat) (trail : List PathStep) (m : V α) : V α := fun st =>
  match m st with
  | .ok v => .ok v
  | .error why =>
    if why.startsWith "at +" then .error why
    else .error s!"at +{pc}\n{appendPath why trail}"

private def tagPcSym (ctx : Ctx) (pc : Nat) (s : Sym) (trail : List PathStep) (m : V α) : V α := fun st =>
  match m st with
  | .ok v => .ok v
  | .error why =>
    if why.startsWith "at +" then .error why
    else
      let extra := varOrigins ctx s why
      let body := if extra.isEmpty then why else (if why.endsWith "\n" then why ++ extra else why ++ "\n" ++ extra)
      .error s!"at +{pc}\n{appendPath body trail}"

/-- Mirror of `Core.onward` that records the exact `pc` of any refusal and reports a loop with no `place`
as soon as a path returns to an instruction it already visited without passing a `place`.
`visited` maps each `pc` on the current active path to `(visitCount, firstLiveCount)` in O(1) so
completed sibling branches never count toward a later loop's budget. -/
def onwardAt (ctx : Ctx) (livePrefix : Array Nat) (trunk : Bool) (base : Sym) (seen : List Seen) (jstack : List Nat)
    (visited : Std.HashMap Nat (Nat × Nat)) (trail : List PathStep)
    (go : Bool → Sym → List Seen → List Nat → List JoinEntry → Std.HashMap Nat (Nat × Nat) → List PathStep → Sym → Nat → V (List JoinEntry))
    (jdone : List JoinEntry) (next : Sym × Next) : V (List JoinEntry) :=
  match next.2 with
  | .returned => pure jdone
  | .at pc' =>
    match ctx.places.find? (fun p => p.pc == pc') with
    | none => fun st =>
      let curLives := livePrefix.getD st.next (livePrefix.getD (livePrefix.size - 1) 0)
      let (vc, firstLives) := visited.getD pc' (0, curLives)
      let loopLives := curLives - firstLives
      if vc ≥ 65 ∨ (vc ≥ 4 ∧ loopLives ≥ 150) then
        .error s!"at +{pc'}\n{appendPath s!"refused: path returned to +{pc'} with no place" trail}"
      else go trunk base seen jstack jdone (visited.insert pc' (vc + 1, firstLives)) trail next.1 pc' st
    | some p =>
      if p.isJoin then
        if jstack.contains pc' then
          tagPc pc' trail (refuse s!"at the join place {pc'} a path returns to it (add `decreases` for a loop)")
        else
          match jdone.find? (fun e => e.place.pc == pc') with
          | some e => do tagPc pc' trail (arriveJoin ctx e.place e.first next.1); pure jdone
          | none =>
            match joinFirst ctx base next.1 p with
            | none => tagPc pc' trail (refuse (p.joinRefusal ctx.nreg base.nvars next.1))
            | some first => do
              if p.facts.any (fun e => e.hasOr && !e.namesOk (placeCleanName ctx p first.q) []) then
                tagPc pc' trail (refuse s!"at the join place {pc'} a disjunctive invariant may only depend on values allowed in the trace")
              else do
                tagPc pc' trail (arriveJoin ctx p first next.1)
                let gs ← tagPc pc' trail (generalizeJoin ctx p first)
                let jdone' ← fold (fun jd g =>
                  go false base seen (pc' :: jstack) jd (({} : Std.HashMap Nat (Nat × Nat)).insert pc' (1, 0)) [.place pc' true] { g with q := { regq := first.q.regq, fq := first.q.fq, frq := first.q.frq } } pc'
                ) jdone gs
                pure (⟨p, first⟩ :: jdone')
      else
        match seen.find? (fun e => e.place.pc == pc') with
        | some e => do tagPc pc' trail (arrive ctx e.place e.first e.d next.1); pure jdone
        | none => do
          let q0 : SMarks := { regq := placeQuiet ctx p next.1.q.regq, fq := placeQuietFrame ctx p next.1.q.fq, frq := placeQuietFrq p next.1.q.frq }
          if p.facts.any (fun e => e.hasOr && !e.namesOk (placeCleanName ctx p q0) []) then
            tagPc pc' trail (refuse s!"at the place {pc'} a disjunctive invariant may only depend on values allowed in the trace")
          else do
            let (gds, first) ← tagPc pc' trail (generalize ctx p next.1)
            each (fun gd => do
              let g' := { gd.1 with q := q0 }
              let _ ← go true g' (⟨p, gd.2, { first with q := q0 }⟩ :: seen)
                           [] [] (({} : Std.HashMap Nat (Nat × Nat)).insert pc' (1, 0)) [.place pc' false] g' pc'
              pure ()
            ) gds
            pure jdone

def exploreNextsAt (ctx : Ctx) (livePrefix : Array Nat)
    (go : Bool → Sym → List Seen → List Nat → List JoinEntry → Std.HashMap Nat (Nat × Nat) → List PathStep → Sym → Nat → V (List JoinEntry))
    (trunk : Bool) (base : Sym) (seen : List Seen) (jstack : List Nat) (visited : Std.HashMap Nat (Nat × Nat))
    (trail : List PathStep) (fromPc fallPc : Nat) (sBefore : Sym) (branchKind : Option Bool) :
    List JoinEntry → List (Sym × Next) → V (List JoinEntry)
  | jdone, [] => pure jdone
  | jdone, [nx] =>
    let trail' := match branchKind with
      | none => trail
      | some isSel =>
        let addedFacts := nx.1.facts.take (nx.1.facts.length - sBefore.facts.length)
        let addedNeqs := (nx.1.spec.take (nx.1.spec.length - sBefore.spec.length)).filterMap fun
          | .neq r => some r | _ => none
        let toPc := match nx.2 with | .at p => p | .returned => fromPc
        let taken := !isSel && toPc != fallPc
        .branch fromPc toPc taken isSel addedFacts addedNeqs :: trail
    if trunk && jdone.isEmpty then onwardAt ctx livePrefix true nx.1 seen jstack visited trail' go [] nx
    else onwardAt ctx livePrefix trunk base seen jstack visited trail' go jdone nx
  | jdone, nx :: more => do
    let trail' := match branchKind with
      | none => trail
      | some isSel =>
        let addedFacts := nx.1.facts.take (nx.1.facts.length - sBefore.facts.length)
        let addedNeqs := (nx.1.spec.take (nx.1.spec.length - sBefore.spec.length)).filterMap fun
          | .neq r => some r | _ => none
        let toPc := match nx.2 with | .at p => p | .returned => fromPc
        let taken := if isSel then true else toPc != fallPc
        .branch fromPc toPc taken isSel addedFacts addedNeqs :: trail
    let jdone1 ← onwardAt ctx livePrefix false base seen jstack visited trail' go jdone nx
    exploreNextsAt ctx livePrefix go trunk base seen jstack visited trail fromPc fallPc sBefore branchKind jdone1 more

def exploreAt (ctx : Ctx) (codeMap : Std.HashMap Nat Instr) (livePrefix : Array Nat) : Nat → Bool → Sym → List Seen → List Nat → List JoinEntry → Std.HashMap Nat (Nat × Nat) → List PathStep → Sym → Nat → V (List JoinEntry)
  | 0, _, _, _, _, _, _, trail, _, pc => fun _ => .error s!"at +{pc}\n{appendPath "refused: a path longer than the verifier goes" trail}"
  | fuel + 1, trunk, base, seen, jstack, jdone, visited, trail, s, pc =>
    match codeMap.get? pc with
    | none => fun _ => .error s!"at +{pc}\n{appendPath s!"refused: no instruction at {pc}" trail}"
    | some i => do
      let s ← tagPcSym ctx pc s trail (symClears ctx pc CLEARS s)
      tagPcSym ctx pc s trail (runChecks ctx pc s)
      let base' := if trunk && jdone.isEmpty then s else base
      let nexts ← tagPcSym ctx pc s trail (symNext ctx s i)
      exploreNextsAt ctx livePrefix (exploreAt ctx codeMap livePrefix fuel) trunk base' seen jstack visited trail pc i.next s (isBranchShape i) jdone nexts

/-- Diagnostic run of `verify` on one function: `none` if shown, else `at +PC\nWHY`. -/
def locateRefusal (ctx : Ctx) (proof : List Item) : Option String :=
  let codeMap : Std.HashMap Nat Instr := ctx.code.foldl (fun m (pc, i) => m.insert pc i) {}
  let livePrefix := Id.run do
    let mut arr := Array.mkEmpty (proof.length + 1)
    let mut acc : Nat := 0
    arr := arr.push 0
    for it in proof do
      if let .tag "live" _ := it then acc := acc + 1
      arr := arr.push acc
    pure arr
  let run (c : Ctx) : Option String :=
    if let some why := passIssue c then some why else
    let s0 := entrySym c
    let act : V Unit := do
      let _ ← exploreAt c codeMap livePrefix PATH true s0 [] [] [] (({} : Std.HashMap Nat (Nat × Nat)).insert 0 (1, 0)) [] s0 0
      if ← finished then pure () else refuse "the proof says more than is asked of it"
    match act (Items.ofList proof) with
    | .ok _ => none
    | .error why => some why
  match run ctx with
  | some why => some why
  | none => checkResult ctx run

end Ode
