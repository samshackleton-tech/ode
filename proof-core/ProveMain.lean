import Reader
import Advice
/-!
The verifier as the PROVER's helper:  `odeprove TABLE STATEMENT HEAD NAME`

Nobody relies on this program. It says what `accord-verify-lean` would say of a proof that is still being written,
without going through the proof from its first line each time a line is added. A finished proof is given
to `accord-verify-lean`, which alone says `shown` to a reader.

HEAD holds the proof's lines before those to be found: the parts of the functions before NAME, then
`for NAME`, its places and checks, and as many items as the prover likes to begin with. On standard
input a `lines N` command gives exactly N more records of proof items, not new declarations.

Instead of POSIX `fork()` (which copies process page tables on every query), this driver runs `Core`'s
exact pure functions step-by-step on an explicit continuation stack and keeps an in-memory array of pure
checkpoints `(next, jdone, stack)`. A checkpoint is committed only when `next` strictly advances and stays
strictly below the current proof length (`next < items.size`), guaranteeing that every `items.line` read
before that checkpoint hit an already-present item and never observed end-of-proof. Rolling back (`back`)
shrinks two arrays in O(1) time with zero syscalls.
-/
open Ode Ode.Arithmetic

def say (text : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStr text
  out.flush

/-- What to do after establishing all `facts` of a place `p`. -/
inductive PlaceCont where
  | arriveJoin (p : Place)
  | genJoin (fuel : Nat) (base : Sym) (seen : List Seen) (jstack : List Nat) (p : Place) (first : Sym)
  | arriveLoop (p : Place) (d : Row)
  | genLoop (fuel : Nat) (seen : List Seen) (p : Place) (origNext : Sym)
  | checkDone
  | promisesDone
  | callAsksDone (fuel : Nat) (trunk : Bool) (base : Sym) (seen : List Seen) (jstack : List Nat) (s : Sym) (pc : Nat) (i : Instr) (c : Contract)
  | tailAsksDone (s : Sym) (pc : Nat) (c : Contract)
  | nextFact (promised : Bool) (taken : List Nat) (env : List (String × SVal)) (rest : List (SExpr × Nat)) (cont : PlaceCont)

/-- One pure continuation frame of the incremental verifier driver. -/
inductive StepTask where
  | entryAsks (s : Sym) (rem : List SExpr)
  | instr (fuel : Nat) (trunk : Bool) (base : Sym) (seen : List Seen) (jstack : List Nat) (s : Sym) (pc : Nat)
  | afterClears (fuel : Nat) (trunk : Bool) (base : Sym) (seen : List Seen) (jstack : List Nat) (s : Sym) (pc : Nat) (i : Instr)
  | onward (fuel : Nat) (trunk : Bool) (base : Sym) (seen : List Seen) (jstack : List Nat) (next : Sym × Next) (isLast : Bool)
  | factsCases (depth : Nat) (p : Place) (env : List (String × SVal)) (s : Sym) (facts : List SExpr) (cont : PlaceCont)
  | placeFacts (p : Place) (env : List (String × SVal)) (s : Sym) (rem : List (SExpr × Nat)) (cont : PlaceCont)
  | specFacts (p : Place) (env : List (String × SVal)) (s : Sym) (remFacts : List SFact) (remExprs : List (SExpr × Nat)) (cont : PlaceCont)
  | specOne (fuel : Nat) (s : Sym) (goal : SFact) (p : Place) (env : List (String × SVal)) (remFacts : List SFact) (remExprs : List (SExpr × Nat)) (cont : PlaceCont) (unfoldStack : List String := [])
  | specGoalTask (fuel : Nat) (s : Sym) (goal : SFact) (pc : Nat) (site : Option String) (after : Sym → Option StepTask) (unfoldStack : List String := []) (retBoundary : Option (Nat × Nat) := none)
  | owed (m : Listed) (owed : List Owed) (s : Sym) (phase : String) (pc : Nat) (after : Sym → StepTask) (fuel : Nat)
  | ownFact (depth : Nat) (s : Sym) (goal : SFact) (pc : Nat) (site : String)                   -- a fact about an element, in a state of its own (`showOwn`)
  | ownEnd (began : Nat) (thing : Option (Nat × Nat))                                            -- the end of such a fact, or of a case of it: where it began
  | retSplit (depth : Nat) (s : Sym) (pc : Nat) (inSplit : Bool)
  | supposed (promised : Bool) (env : List (String × SVal)) (side : SExpr) (s : Sym) (here : Sym → StepTask)     -- one side of a choice: what is to be shown there
  | within (taken : List Nat)                                                                   -- the choices that are taken apart from here on
  | markSplit (lo : Nat)
  | retMarks (s : Sym) (tailCall : Bool := false)
  | retEnsures (env : List (String × SVal)) (s : Sym) (rem : List Ensure) (pc : Nat) (inSplit : Bool)
  | afterRetEnsures (s : Sym) (pc : Nat) (inSplit : Bool)
  | promises (s : Sym) (pc : Nat)
  | finishPlace (p : Place) (env : List (String × SVal)) (s : Sym) (cont : PlaceCont)
  | written (p : Place) (env : List (String × SVal)) (s : Sym) (rem : List PlaceArray) (cont : PlaceCont)
  | pushJoin (p : Place) (first : Sym)
  | restoreJdone (saved : List JoinEntry)
  | checkFinished

structure DriverState where
  next : Nat
  jdone : List JoinEntry
  stack : List StepTask
  -- Item interval of the last whole return proved by cases in this prefix.
  lastSplit : Option (Nat × Nat) := none
  -- The item at which something to be shown began, and how many choices are known there; and of the instruction the same, after its place.
  thing : Option (Nat × Nat) := none
  before : Option (Nat × Nat × Nat) := none
  -- The choices that the cases around it take apart.
  taken : List Nat := []
  -- The current return's `retSplit` item boundary and `nvars` (so splits on variables already in scope there go to the return, not inside `showOwn`).
  retAt : Option (Nat × Nat) := none

instance : Inhabited DriverState := ⟨{ next := 0, jdone := [], stack := [] }⟩

inductive StepOut where
  | next (st : DriverState)
  | done
  | err (msg : String) (site : Option String := none)

def itemsAt (arr : Array Item) (pos : Nat) : Items :=
  { line := fun n => if h : n < arr.size then some arr[n] else none, next := pos }

/-- Human-readable phase tag for a place continuation (used by `stepFinishPlace` and `odeprove --locate`). -/
def contPhase : PlaceCont → String
  | .genLoop .. => "loop-entry"
  | .arriveLoop .. => "loop-back-edge"
  | .genJoin .. => "join-entry"
  | .arriveJoin .. => "join-merge"
  | .checkDone => "check"
  | .promisesDone => "promise"
  | .callAsksDone .. | .tailAsksDone .. => "call-asks"
  | .nextFact promised _ _ _ c => if promised then "promise" else contPhase c

private def finishTailCall (ctx : Ctx) (st : DriverState) (it : Items) (s : Sym) (pc : Nat) (c : Contract) (tail : List StepTask) : StepOut :=
  let step : V Sym := do
    let (given, s') ← symCall' ctx s c (callWritesClean ctx s c)
    callDisjointOk ctx s c
    if !callQuiet ctx s c then refuse s!"at a tail call, {callTraceRefusal s c}"
    let g ← promisesKnown ctx c s given s'
    pure { g with q := afterCallQ (callReturnsClean ctx s c) c s }
  match step it with
  | .error msg => .err msg
  | .ok (g, it') =>
    let post := (if match it'.line it'.next with | some (.tag "split" _) => true | _ => false then [.markSplit it'.next] else [])
      ++ (if ctx.contract.resultFollowsTrace && !g.q.regq.contains ctx.contract.retReg then [.retMarks g true] else []) ++ tail
    if ctx.contract.resultFollowsTrace && !g.q.regq.contains ctx.contract.retReg then
      .err "at a tail call, the returned value may depend on data kept out of the trace"
    else .next { st with next := it'.next, stack := .retSplit CASES_DEPTH g pc false :: post }

private def finishNormalCall (ctx : Ctx) (st : DriverState) (it : Items) (fuel : Nat) (trunk : Bool) (base : Sym)
    (seen : List Seen) (jstack : List Nat) (s : Sym) (i : Instr) (c : Contract) (tail : List StepTask) : StepOut :=
  let step : V (Sym × Next) := do
    let (given, s') ← symCall' ctx s c (callWritesClean ctx s c)
    callDisjointOk ctx s c
    if !callQuiet ctx s c then refuse s!"at a call, {callTraceRefusal s c}"
    let g ← promisesKnown ctx c s given s'
    pure ({ g with q := afterCallQ (callReturnsClean ctx s c) c s }, .at i.next)
  match step it with
  | .error msg => .err msg
  | .ok (nx, it') => .next { st with next := it'.next, stack := StepTask.onward fuel trunk base seen jstack nx true :: tail }

/-- Finish a place check after all `p.facts` have been established: check lanes/cells, then go through what the
place says is written. -/
def stepFinishPlace (ctx : Ctx) (st : DriverState) (it : Items) (p : Place) (env : List (String × SVal)) (s : Sym) (cont : PlaceCont)
    (tail : List StepTask) : StepOut :=
  match cont with
  | .checkDone | .promisesDone => .next { st with stack := tail }
  | .callAsksDone fuel trunk base seen jstack s0 _ i c => finishNormalCall ctx st it fuel trunk base seen jstack s0 i c tail
  | .tailAsksDone s0 pc c => finishTailCall ctx st it s0 pc c tail
  | .nextFact _ taken env' rest cont => .next { st with stack := .placeFacts p env' s rest cont :: tail, taken }
  | _ =>
  .next { st with stack := .written p env s p.arrays cont :: tail }

/-- What a message calls the array that a list stands in: a run given to write by its name, one in the frame by where it begins. -/
def _root_.Ode.Listed.array (ctx : Ctx) (m : Listed) : String :=
  match m.a with
  | .out w => ((ctx.contract.outs[w]?).map (·.1)).getD ""
  | .frame => toString m.o

/-- What a place says an array holds (`arrayShown`). -/
def stepArray (ctx : Ctx) (st : DriverState) (it : Items) (p : Place) (env : List (String × SVal)) (s : Sym)
    (clause : PlaceArray) (more : List PlaceArray) (cont : PlaceCont) (tail : List StepTask) : StepOut :=
  match arrayStart ctx p env s clause it with
  | .error msg => .err msg
  | .ok ((none, s'), it') => .next { st with next := it'.next, stack := .written p env s' more cont :: tail }
  | .ok ((some (m, owed), s'), it') =>
    .next { st with next := it'.next, stack := .owed m owed s' (contPhase cont) p.pc (fun s'' => .written p env s'' more cont) (s'.mem.length + 3) :: tail }

/-- The slots of the frame, eight bytes each and at multiples of eight, where something else may stand now than this piece. Where its ends are no numbers,
the numbers that they are seen to lie between. -/
private def _root_.Ode.Piece.slotsLost (s : Sym) (p : Piece) : List Int :=
  let most (r : Row) := constOf s.facts r <|> rowUpperBound s.facts r
  match (most (Lin.scale (-1) p.lo)).map (- ·), most p.hi with
  | some lo, some hi => (List.range (((hi - lo / 8 * 8).toNat + 7) / 8)).filterMap fun (k : Nat) =>
      let a := (lo / 8 + k) * 8
      if (stretches s.facts .frame s.mem (Lin.const (max a lo)) (Lin.const (min (a + 8) hi))).all fun t => t.piece.any (p.saidBy s.facts) then none else some a
  | _, _ => []

/-- Check place arrival invariants (kept registers, trace-clean registers/slots, kept frame slots,
initialized frame vars, callee-saved vectors). Emits all failing registers, slots or outputs on a second
advice line (`all-unkept`, `all-marked`, `all-marked-frame`, `all-unkept-frame`, `all-changed`) so `prove.py`
updates a place in one restart instead of one register per restart. -/
private def checkPlaceArrival (ctx : Ctx) (kind : String) (p : Place) (first s : Sym) (vecMsg : String) : Option String :=
  let badKeep := p.keep.filter fun r => s.reg r != first.reg r
  if let r :: _ := badKeep then
    let rs := String.intercalate " " (badKeep.map toString)
    some s!"at the {kind} {p.pc} register {r} does not hold what it held on first coming there\nall-unkept {rs}"
  else
    let badMark := first.q.regq.filter fun r => !s.q.regq.contains r
    if let r :: _ := badMark then
      let rs := String.intercalate " " (badMark.map toString)
      some s!"at the {kind} {p.pc} register {r} may depend on values kept out of the trace, which it did not on first coming there\nall-marked {rs}"
    else
      let bad := fallen s.facts s.mem first.mem ++ (if p.isJoin then unsaid s.facts s.mem first.mem else [])
      let slots (ps : List Piece) : String := String.intercalate " " ((ps.flatMap (·.slotsLost s)).eraseDups.map toString)
      let marked := (fallen s.facts s.mem first.mem).filter fun q => !(fallen s.facts s.mem (first.mem.map fun p => { p with quiet := false })).any (· == { q with quiet := false })
      let inFrame := bad.filter (·.area == .frame)
      let runs := ctx.contract.outs.zipIdx.filterMap fun ((x, _, _), w) => if bad.any (·.area == .out w) then some x else none
      if marked.any (·.area == .frame) then
        let cs := slots (marked.filter (·.area == .frame))
        some s!"at the {kind} {p.pc} stack slot {(cs.splitOn " ").headD ""} may depend on values kept out of the trace, which it did not on first coming there\nall-marked-frame {cs}"
      else if !inFrame.isEmpty then
        some s!"at the {kind} {p.pc} stack slot {((slots inFrame).splitOn " ").headD ""} does not hold what it held on first coming there\nall-unkept-frame {slots inFrame}"
      else if !runs.isEmpty then
        some s!"at the {kind} {p.pc} an output written before the {kind} was modified\nall-changed {String.intercalate " " runs}"
      else
        if !frameVarsPresent p.frameVars s then
          some s!"at the {kind} {p.pc} a stack slot is not initialized"
        else if !(first.vecIntact.all s.vecIntact.contains) then
          some vecMsg
        else
          let badVec := first.vec.filter fun kv => s.vec.lookup kv.1 != some kv.2
          if let kv :: _ := badVec then
            let vs := String.intercalate " " (badVec.map fun x => toString x.1)
            some s!"at the {kind} {p.pc} vector register {kv.1} does not hold what it held on first coming there\nall-unkept-vec {vs}"
          else if !tabExtCheck first.tab s.tab then
            let vs := String.intercalate " " (first.vec.map fun x => toString x.1)
            some s!"at the {kind} {p.pc} the table of words changed across arrivals\nall-unkept-vec {vs}"
          else none

/-- The steps of `buildGeneralPlace`, recording the clause being read on failure.
    The loop guard and measure come after this, as does code following a join. -/
def assumeAtHead (ctx : Ctx) (kind : String) (p : Place) (baseNvars : Nat) (g0 : Sym) (it : Items) :
    Except (String × String) (Sym × Items) := do
  if !frameVarsPresent p.frameVars g0 then
    throw (s!"refused: at the {kind} {p.pc} a stack slot is not initialized", "frame-init")
  let env := generalPlaceEnv ctx p baseNvars g0
  let mut acc : Sym × Items := (g0, it)
  for (e, i) in p.facts.zipIdx do
    acc ← (suppose false ctx env acc.1 e acc.2).mapError fun msg => (msg, s!"assume idx={i}")
  (fold (supposeArray ctx env) acc.1 p.arrays acc.2).mapError fun msg => (msg, "writes")

/-- Both sides of choice `k`, one after the other, with what is to be shown in each. -/
private def bothSides (taken : List Nat) (k : Nat) (c : Choice) (s : Sym) (here : Sym → StepTask) : List StepTask :=
  [.within (k :: taken), .supposed c.promised c.env c.left s here, .within (k :: taken), .supposed c.promised c.env c.right s here, .within taken]

/-- What is left to do for the cases that the proof makes here of `s` (`byCases`): for each of them what `here` says. And the state to go on with. -/
private def caseTasks (row : Sym → Nat → V (Row × Sym)) (taken : List Nat) (s : Sym) (here : Sym → StepTask) : Cases → V (List StepTask × Sym)
  | .either k => match s.choices[k]? with
    | none => refuse "no such choice is known"
    | some c => pure (bothSides taken k c s here, s)
  | which => do
    let (r, s) ← which.about row s
    pure ([here { s with facts := [r] ++ s.facts }, .within taken, here { s with facts := [Lin.sub (Lin.const (-1)) r] ++ s.facts }, .within taken], s)

/-- Execute one pure step of the verifier driver, calling `Core` functions directly. -/
def stepOnce (ctx : Ctx) (st : DriverState) (arr : Array Item) : StepOut :=
  match st.stack with
  | [] => .done
  | task :: tail =>
    let it := itemsAt arr st.next
    match task with
    | .entryAsks s [] =>
      .next { st with stack := .instr ctx.steps true s [] [] s 0 :: tail }
    | .entryAsks s (e :: more) =>
      match suppose true ctx (symEnv ctx.contract) s e it with
      | .error msg => .err msg (some "entry-asks")
      | .ok (s', it') => .next { st with next := it'.next, stack := .entryAsks s' more :: tail }
    | .checkFinished =>
      match finished it with
      | .error msg => .err msg
      | .ok (true, it') => .next { st with next := it'.next, stack := tail }
      | .ok (false, _) => .err "the proof says more than is asked of it"
    | .pushJoin p first =>
      .next { st with jdone := ⟨p, first⟩ :: st.jdone, stack := tail }
    | .restoreJdone saved =>
      .next { st with jdone := saved, stack := tail }
    | .instr fuel trunk base seen jstack s pc =>
      let st := { st with thing := none, before := none, taken := [] }
      if fuel == 0 then .err s!"a loop with no place, at {pc}"
      else match ctx.found[pc]? with
      | none => .err s!"no instruction at {pc}"
      | some i =>
        match symBefore ctx pc KNOWN s it with
        | .error msg => .err msg
        | .ok (s', it') =>
          let checks := ctx.checks.filter fun c => c.pc == pc
          match checks.find? fun c => !(c.names.all fun nr => nr.2 < ctx.nreg) || !frameVarsPresent c.frameVars s' with
          | some bad => .err s!"at the check {bad.pc} a register or stack slot is out of range"
          | none =>
            let checkTasks := checks.map fun c =>
              StepTask.factsCases CASES_DEPTH { pc := c.pc, names := c.names, keep := [], facts := c.facts, decreases := .num 0, frameVars := c.frameVars }
                (checkEnv ctx c s') s' c.facts .checkDone
            .next { st with
              next := it'.next, stack := checkTasks ++ (.afterClears (fuel - 1) trunk base seen jstack s' pc i :: tail)
              thing := none, before := some (pc, it'.next, s.choices.length), taken := [] }
    | .afterClears fuel trunk base seen jstack s pc i =>
      let isSplitNext := match it.line it.next with | some (.tag name _) => name == "split" || name == "either" || name == "alike" | _ => false
      let canChunkRet :=
        (!ctx.contract.ensures.isEmpty || ctx.contract.returns.isSome || !ctx.contract.postFacts.isEmpty || isSplitNext) &&
        (match i.need with | none => true | some w => ctx.contract.needs.contains w) &&
        (match shape i.effect with
          | .ret => !ctx.contract.arm64
          | .retLink r => ctx.contract.arm64 && regIndex r == some LINK && s.reg LINK == Lin.var LINK
          | _ => false)
      if canChunkRet then
        if s.sp != some 0 then .err "at the return the stack pointer is not where it was at entry"
        else if !(ctx.contract.keeps.all fun r => s.reg r == Lin.var r) then .err (keptRegRefusal ctx.contract s)
        else if !(ctx.contract.keepsVec.all fun r => s.vecIntact.contains r) then .err "at the return a callee-saved vector register was modified"
        else
          let post := (if isSplitNext then [.markSplit st.next] else []) ++ [.retMarks s] ++ tail
          .next { st with stack := .retSplit CASES_DEPTH s pc false :: post }
      else match i.need.filter (!needCovered ctx ·), (tailTarget i).bind (ctx.callees.lookup ·), ((callTarget i).bind (ctx.callees.lookup ·)).filter (!·.asks.isEmpty) with
      | none, some c, _ =>
        let pre : V (Option (List (String × SVal) × Sym) × Sym) := do
          let s := s.worked
          if !tailFits ctx s (tailTarget i).get! c then
            refuse "a tail call requires the same machine, sp at entry, and preserved registers and link restored and kept by the callee"
          needsOf ctx c
          rowsWanted s.facts (ctx.advice.call s c)
          tailPreHead ctx s c
          if c.asks.isEmpty then pure (none, s)
          else do
            let es ← callAsksEnv ctx s c
            pure (some es, s)
        match pre it with
        | .error msg => .err msg
        | .ok ((none, sW), it1) => finishTailCall ctx { st with next := it1.next } it1 sW pc c tail
        | .ok ((some (env, s1), sW), it1) =>
          let p : Place := { pc := pc, names := [], keep := [], facts := c.asks, decreases := .num 0 }
          .next { st with next := it1.next, stack := .factsCases CASES_DEPTH p env s1 c.asks (.tailAsksDone sW pc c) :: tail }
      | none, none, some c =>
        let base' := if trunk && st.jdone.isEmpty then s else base
        let pre : V ((List (String × SVal) × Sym) × Sym) := do
          let s := s.worked
          let name := (callTarget i).get!
          if !callFits ctx s i c then
            refuse (if c.arm64 != ctx.contract.arm64 || callLink i != c.link then
              "caller and callee must agree on the machine and return link"
            else s!"at a call, the stack offset from entry must be a known multiple of {if c.arm64 then 16 else 8} bytes")
          needsOf ctx c
          rowsWanted s.facts (ctx.advice.call s c)
          callPreHead ctx s name c
          let es ← callAsksEnv ctx s c
          pure (es, s)
        match pre it with
        | .error msg => .err msg
        | .ok (((env, s1), sW), it1) =>
          let p : Place := { pc := pc, names := [], keep := [], facts := c.asks, decreases := .num 0 }
          .next { st with next := it1.next, stack := .factsCases CASES_DEPTH p env s1 c.asks (.callAsksDone fuel trunk base' seen jstack sW pc i c) :: tail }
      | _, _, _ =>
      let base' := if trunk && st.jdone.isEmpty then s else base
      match symNext ctx s i it with
      | .error msg => .err msg
      | .ok (nexts, it') =>
        let rec mkTasks : List (Sym × Next) → List StepTask
          | [] => []
          | [nx] => [StepTask.onward fuel trunk base' seen jstack nx true]
          | nx :: more => StepTask.onward fuel false base' seen jstack nx false :: mkTasks more
        let lastSplit := match shape i.effect with
          | .ret | .retLink _ => if isSplitNext then some (st.next, it'.next) else st.lastSplit
          | _ => st.lastSplit
        .next { st with next := it'.next, stack := mkTasks nexts ++ tail, lastSplit }
    | .onward fuel trunk base seen jstack next isLast =>
      let st := { st with thing := none, before := none, taken := [] }
      let trunk' := if isLast && trunk && st.jdone.isEmpty then true else trunk
      let base' := if isLast && trunk && st.jdone.isEmpty then next.1 else base
      match next.2 with
      | .returned => .next { st with stack := tail }
      | .at pc' =>
        match ctx.places.find? (fun p => p.pc == pc') with
        | none => .next { st with stack := .instr fuel trunk' base' seen jstack next.1 pc' :: tail }
        | some p =>
          if p.isJoin then
            if jstack.contains pc' then
              .err s!"at the join place {pc'} a path returns to it (add `decreases` for a loop)"
            else match st.jdone.find? (fun e => e.place.pc == pc') with
            | some e =>
              let s := next.1
              match checkPlaceArrival ctx "join place" e.place e.first s "at the join place a callee-saved vector register was modified" with
              | some msg => .err msg
              | none =>
                match loadPlaceAt ctx "join place" e.place.pc e.place.places s it with
                | .error msg => .err msg
                | .ok ((left, s1), it') =>
                  .next { st with next := it'.next, stack := .factsCases CASES_DEPTH e.place (left ++ placeEnv ctx e.place s) s1 e.place.facts (.arriveJoin e.place) :: tail }
            | none =>
              match joinFirst ctx base' next.1 p with
              | none =>
                let badScope := p.keep.filter fun r => !(decide (r < ctx.nreg) && decide ((next.1.reg r).coeff.length ≤ base'.nvars))
                .err (match badScope with
                  | r :: _ =>
                    let rs := String.intercalate " " (badScope.map toString)
                    s!"at the join place {pc'} register {r} depends on a value not in scope\nall-unkept {rs}"
                  | [] =>
                    if !frameVarsPresent p.frameVars next.1 then s!"at the join place {pc'} a stack slot is not initialized"
                    else
                      let badFScope := p.frameKeep.filter fun o => !(cellAt next.1 o).any fun r => decide (r.coeff.length ≤ base'.nvars)
                      match badFScope with
                      | o :: _ =>
                        let os := String.intercalate " " (badFScope.map toString)
                        s!"at the join place {pc'} stack slot {o} depends on a value not in scope\nall-unkept-frame {os}"
                      | [] =>
                        let firstTab := if p.keepVec.isEmpty then base'.tab else tabPrefixBounded base'.nvars next.1.tab
                        let tabOk := p.keepVec.isEmpty || (tabExtCheck base'.tab firstTab && tabAllOk base'.nvars firstTab)
                        let keptVec := if p.keepVec.isEmpty then [] else keptVecOf p.keepVec firstTab.arr.size next.1.vec
                        let badVScope := if !tabOk then p.keepVec else p.keepVec.filter fun r => !(keptVec.any fun kv => kv.1 == r)
                        match badVScope with
                        | vr :: _ =>
                          let vs := String.intercalate " " (badVScope.map toString)
                          s!"at the join place {pc'} vector register {vr} depends on a value not in scope\nall-unkept-vec {vs}"
                        | [] => p.joinRefusal ctx.nreg base'.nvars next.1)
              | some first =>
                let s := next.1
                match checkPlaceArrival ctx "join place" p first s "at the join place a callee-saved vector register was modified" with
                | some msg => .err msg
                | none =>
                  match loadPlaceAt ctx "join place" p.pc p.places s it with
                  | .error msg => .err msg
                  | .ok ((left, s1), it') =>
                    .next { st with next := it'.next, stack := .factsCases CASES_DEPTH p (left ++ placeEnv ctx p s) s1 p.facts (.genJoin fuel base' seen jstack p first) :: tail }
          else
            match seen.find? (fun e => e.place.pc == pc') with
            | some e =>
              let s := next.1
              match checkPlaceArrival ctx "place" e.place e.first s "at the place a callee-saved vector register was modified in the loop" with
              | some msg => .err msg
              | none =>
                match loadPlaceAt ctx "place" e.place.pc e.place.places s it with
                | .error msg => .err msg
                | .ok ((left, s1), it') =>
                  .next { st with next := it'.next, stack := .factsCases CASES_DEPTH e.place (left ++ placeEnv ctx e.place s) s1 e.place.facts (.arriveLoop e.place e.d) :: tail }
            | none =>
              if !p.keep.contains RSP || p.names.any (fun (_, r) => decide (ctx.nreg ≤ r)) ||
                 !frameVarsPresent p.frameVars next.1 || !placesDisjoint ctx p.frameVars p.places then
                .err "a place must keep the stack pointer, name registers, and have initialized stack slots"
              else
                let s := next.1
                match loadPlaceAt ctx "place" p.pc p.places s it with
                | .error msg => .err msg
                | .ok ((left, s1), it') =>
                  .next { st with next := it'.next, stack := .factsCases CASES_DEPTH p (left ++ placeEnv ctx p s) s1 p.facts (.genLoop fuel seen p s) :: tail }
    | .factsCases depth p env s facts cont =>
      let promised := match cont with | .promisesDone | .callAsksDone .. | .tailAsksDone .. | .nextFact true .. => true | _ => false
      let branchDone : PlaceCont := if promised then .promisesDone else .checkDone
      match symAlike KNOWN s it with
      | .error msg => .err msg
      | .ok (s, it0) =>
        match if depth == 0 then .ok (none, it0) else popCases false it0 with
        | .error msg => .err msg
        | .ok (none, it1) =>
          let thing := if depth > 0 then some (it1.next, s.choices.length) else st.thing
          .next { st with next := it1.next, thing, stack := .placeFacts p env s (facts.map (·, CASES_DEPTH)) cont :: tail }
        | .ok (some which, it1) =>
          match caseTasks noRow st.taken s (.factsCases (depth - 1) p env · facts branchDone) which it1 with
          | .error msg => .err msg
          | .ok ((cases, s), it2) => .next { st with next := it2.next, stack := cases ++ .finishPlace p env s cont :: tail }
    | .placeFacts p env s rem cont =>
      let promised := match cont with | .promisesDone | .callAsksDone .. | .tailAsksDone .. | .nextFact true .. => true | _ => false
      let branchDone : PlaceCont := if promised then .promisesDone else .checkDone
      match rem with
      | [] => .next { st with stack := .finishPlace p env s cont :: tail, thing := none }
      | (e, splitDepth) :: rest =>
        match e with
        | .bin "&&" a b =>
          .next { st with stack := .placeFacts p env s ((a, splitDepth) :: (b, splitDepth) :: rest) cont :: tail }
        | .bin "||" a b =>
          match symAlike KNOWN s it with
          | .error msg => .err msg
          | .ok (s, it0) =>
            match if splitDepth == 0 then .ok (none, it0) else popCases true it0 with
            | .error msg => .err msg
            | .ok (some which, it1) =>
              match caseTasks (rowOf ctx env e) st.taken s (.placeFacts p env · [(e, splitDepth - 1)] branchDone) which it1 with
              | .error msg => .err msg
              | .ok ((cases, s), it2) => .next { st with next := it2.next, stack := cases ++ .placeFacts p env s rest cont :: tail }
            | .ok (none, it1) =>
              let st := { st with next := it1.next, thing := if splitDepth > 0 then some (it1.next, s.choices.length) else st.thing }
              match pop it1 with
              | .error msg => .err msg
              | .ok (some (.tag "left" _), it2) =>
                let next := if rest.isEmpty then cont else .nextFact promised st.taken env rest cont
                .next { st with next := it2.next, stack := .placeFacts p env s [(a, CASES_DEPTH)] next :: tail }
              | .ok (some (.tag "right" _), it2) =>
                let next := if rest.isEmpty then cont else .nextFact promised st.taken env rest cont
                .next { st with next := it2.next, stack := .placeFacts p env s [(b, CASES_DEPTH)] next :: tail }
              | .ok (some _, _) => .err "refused: left or right is expected"
              | .ok (none, _) => match need (α := Sym) s!"disj\nc {(comparisons e).length * 2}" s.facts [] it1 with | .error msg => .err msg | .ok _ => .err "need disj\n"
        | _ =>
          let stepA : V (List SFact × Sym) := do
            let (rows, facts, s1) ← assertion false false ctx env s e
            each (entailRow s1) rows
            pure (asked promised facts, s1)
          match stepA it with
          | .error msg => .err msg
          | .ok ((facts, s1), it') =>
            .next { st with next := it'.next, stack := .specFacts p env s1 facts rest cont :: tail }
    | .specFacts p env s remFacts remExprs cont =>
      match remFacts with
      | [] => .next { st with stack := .placeFacts p env s remExprs cont :: tail }
      | g :: more =>
        let initStack := match g with | .value c _ => [c.f] | _ => []
        .next { st with stack := .specOne SPEC_FUEL s g p env more remExprs cont initStack :: tail }
    | .specOne fuel s goal p env remFacts remExprs cont unfoldStack =>
      let unfoldNote := if unfoldStack.isEmpty then "" else s!" (while unfolding {String.intercalate " -> " unfoldStack})"
      if fuel == 0 then .err s!"too many definitions opened for one fact{unfoldNote}"
      else if holdsSpec s.spec goal then
        .next { st with stack := .specFacts p env s remFacts remExprs cont :: tail }
      else
        match pop it with
        | .error msg => .err msg
        | .ok (some (.tag name n), it1) =>
          if name == "open" then
            match (callsOf s.spec goal)[n]? with
            | some c =>
              let uStack' := if unfoldStack.getLast? == some c.f then unfoldStack else unfoldStack ++ [c.f]
              let suf' := s!" (while unfolding {String.intercalate " -> " uStack'})"
              match openCall ctx s c it1 with
              | .error msg => .err (if msg.startsWith "need " then msg else s!"{msg}{suf'}")
              | .ok (s', it2) =>
                .next { st with next := it2.next, stack := .specOne (fuel - 1) s' goal p env remFacts remExprs cont uStack' :: tail }
            | none => .err s!"no such use of a definition to open{unfoldNote}"
          else if name == "carry" then
            match carry ctx s goal n it1 with
            | .error msg => .err (if msg.startsWith "need " then msg else s!"{msg}{unfoldNote}")
            | .ok ((), it2) =>
              .next { st with next := it2.next, stack := .specFacts p env s remFacts remExprs cont :: tail }
          else if name == "same" then
            let calls := callsOf s.spec goal
            match calls[n / 256]?, calls[n % 256]? with
            | some ci, some cj =>
              match sameUse ctx s ci cj it1 with
              | .error msg => .err (if msg.startsWith "need " then msg else s!"{msg}{unfoldNote}")
              | .ok ((), it2) =>
                .next { st with next := it2.next, stack := .specOne (fuel - 1) { s with spec := .same ci cj :: s.spec } goal p env remFacts remExprs cont unfoldStack :: tail }
            | _, _ => .err s!"no such pair of uses of a definition{unfoldNote}"
          else .err "open, carry, or same is expected"
        | .ok (some _, _) => .err "open, carry, or same is expected"
        | .ok (none, _) =>
          let calls := callsOf s.spec goal
          let ps := samePairs s.facts s.spec calls
          let pline := if ps.isEmpty then "" else s!"p {ps}\n"
          let ys := match goal with
            | .value c _ =>
              let reachC := reach s.spec (s.spec.length + 1) [c]
              (heldValues s.spec).zipIdx.filterMap fun ((c', _), k) =>
                if reachC.contains c' || sameReachMatch reachC (reach s.spec (s.spec.length + 1) [c'])
                then some (toString k) else none
            | _ => []
          let mline := ctx.advice.specMeta s goal calls
          .err s!"need spec\nc {calls.length}\no {SPEC_FUEL - 1 - (fuel - 1)}\nh {(heldValues s.spec).length}\ny {String.intercalate " " ys}\n{pline}{mline}"
    | .specGoalTask fuel s goal pc site after unfoldStack retBnd =>
      let unfoldNote := if unfoldStack.isEmpty then "" else s!" (while unfolding {String.intercalate " -> " unfoldStack})"
      let finishWith (s' : Sym) (nextPos : Nat) : StepOut :=
        .next { st with next := nextPos, stack := match after s' with | some t => t :: tail | none => tail }
      if fuel == 0 then .err s!"too many definitions opened for one fact{unfoldNote}"
      else if holdsSpec s.spec goal then finishWith s st.next
      else
        match pop it with
        | .error msg => .err msg
        | .ok (some (.tag name n), it1) =>
          if name == "open" then
            match (callsOf s.spec goal)[n]? with
            | some c =>
              let uStack' := if unfoldStack.getLast? == some c.f then unfoldStack else unfoldStack ++ [c.f]
              let suf' := s!" (while unfolding {String.intercalate " -> " uStack'})"
              match openCall ctx s c it1 with
              | .error msg => .err (if msg.startsWith "need " then msg else s!"{msg}{suf'}")
              | .ok (s', it2) =>
                .next { st with next := it2.next, stack := .specGoalTask (fuel - 1) s' goal pc site after uStack' retBnd :: tail }
            | none => .err s!"no such use of a definition to open{unfoldNote}"
          else if name == "carry" then
            match carry ctx s goal n it1 with
            | .error msg => .err (if msg.startsWith "need " then msg else s!"{msg}{unfoldNote}")
            | .ok ((), it2) => finishWith s it2.next
          else if name == "same" then
            let calls := callsOf s.spec goal
            match calls[n / 256]?, calls[n % 256]? with
            | some ci, some cj =>
              match sameUse ctx s ci cj it1 with
              | .error msg => .err (if msg.startsWith "need " then msg else s!"{msg}{unfoldNote}")
              | .ok ((), it2) =>
                .next { st with next := it2.next, stack := .specGoalTask (fuel - 1) { s with spec := .same ci cj :: s.spec } goal pc site after unfoldStack retBnd :: tail }
            | _, _ => .err s!"no such pair of uses of a definition{unfoldNote}"
          else .err "open, carry, or same is expected"
        | .ok (some _, _) => .err "open, carry, or same is expected"
        | .ok (none, _) =>
          let calls := callsOf s.spec goal
          let ps := samePairs s.facts s.spec calls
          let pline := if ps.isEmpty then "" else s!"p {ps}\n"
          let ys := match goal with
            | .value c _ =>
              let reachC := reach s.spec (s.spec.length + 1) [c]
              (heldValues s.spec).zipIdx.filterMap fun ((c', _), k) =>
                if reachC.contains c' || sameReachMatch reachC (reach s.spec (s.spec.length + 1) [c'])
                then some (toString k) else none
            | _ => []
          let mline := ctx.advice.specMeta s goal calls
          .err s!"need spec\nc {calls.length}\no {SPEC_FUEL - 1 - (fuel - 1)}\nh {(heldValues s.spec).length}\ny {String.intercalate " " ys}\n{pline}{mline}"
    | .retSplit depth s pc inSplit =>
      match symAlike KNOWN s it with
      | .error msg => .err msg
      | .ok (s, it0) =>
        match if depth == 0 then .ok (none, it0) else popCases false it0 with
        | .error msg => .err msg
        | .ok (none, it1) =>
          .next { st with
            next := it1.next
            thing := if depth > 0 && it1.next == it0.next then some (it0.next, s.choices.length) else none
            retAt := if depth > 0 && it1.next == it0.next then some (it0.next, s.nvars) else none
            stack := .retEnsures (symEnvAfter ctx.contract s) s ctx.contract.ensures pc inSplit :: tail }
        | .ok (some which, it1) =>
          match caseTasks noRow st.taken s (.retSplit (depth - 1) · pc true) which it1 with
          | .error msg => .err msg
          | .ok ((cases, _), it2) => .next { st with next := it2.next, stack := cases ++ tail }
    | .supposed promised env side s here =>
      match suppose promised ctx env s side it with
      | .error msg => .err msg
      | .ok (s, it') => .next { st with next := it'.next, stack := here s :: tail }
    | .within taken => .next { st with stack := tail, thing := none, taken }
    | .ownFact depth s goal pc site =>
      match symAlike KNOWN s it with
      | .error msg => .err msg
      | .ok (s, it0) =>
        match if depth == 0 then .ok (none, it0) else popCases false it0 with
        | .error msg => .err msg
        | .ok (none, it1) =>
          let opened := match goal with | .value c _ => [c.f] | _ => []
          .next { st with next := it1.next, stack := .specGoalTask SPEC_FUEL s goal pc (some site) (fun _ => none) opened :: .ownEnd it0.next st.thing :: tail }
        | .ok (some which, it1) =>
          match caseTasks noRow st.taken s (.ownFact (depth - 1) · goal pc site) which it1 with
          | .error msg => .err msg
          | .ok ((cases, _), it2) => .next { st with next := it2.next, stack := cases ++ .ownEnd it2.next st.thing :: tail }
    | .ownEnd _ thing => .next { st with stack := tail, thing }
    | .markSplit lo =>
      .next { st with lastSplit := some (lo, st.next), stack := tail }
    | .retMarks s _ =>
      let marksOk := if ctx.contract.arm64
        then s.q.regq.contains RSP && s.q.regq.contains LINK && (!ctx.contract.resultFollowsTrace || s.q.regq.contains 0)
        else s.q.regq.contains RSP && (!ctx.contract.resultFollowsTrace || s.q.regq.contains 0)
      if !marksOk then .err (retMarkRefusal ctx.contract.arm64 ctx.contract.resultFollowsTrace s.q.regq)
      else .next { st with stack := tail, thing := none, taken := [], retAt := none }
    | .retEnsures env s rem pc inSplit =>
      match rem with
      | [] => .next { st with stack := .afterRetEnsures s pc inSplit :: tail }
      | e :: more =>
        match ensureOne ctx env s e it with
        | .error msg => .err msg
        | .ok ((none, s'), it') => .next { st with next := it'.next, stack := .retEnsures env s' more pc inSplit :: tail }
        | .ok ((some (m, owed), s'), it') =>
          .next { st with next := it'.next, stack := .owed m owed s' "ensures-return" pc (fun s'' => .retEnsures env s'' more pc inSplit) (s'.mem.length + 3) :: tail }
    | .owed m owed s phase pc after fuel =>
      match fuel, owed with
      | _, [] => .next { st with stack := after s :: tail }
      | 0, _ => .err "an array comes to no end"
      | fuel' + 1, .fact (some w) goal :: rest =>
        let own := if holdsSpec w.spec goal then [] else [StepTask.ownFact CASES_DEPTH w goal pc s!"{phase} byte run={m.array ctx} pc={pc}"]
        .next { st with stack := own ++ .owed m rest s phase pc after (fuel' + 1) :: tail }
      | fuel' + 1, .fact none goal :: rest =>
        let run := m.array ctx
        let opened := match goal with | .value c _ => [c.f] | _ => []
        let then_ (s' : Sym) := some (StepTask.owed m rest s' phase pc after (fuel' + 1))
        .next { st with stack := .specGoalTask SPEC_FUEL s goal pc (some s!"{phase} byte run={run} pc={pc}") then_ opened :: tail }
      | fuel' + 1, o :: rest =>
        match m.show1 ctx s o it with
        | .error msg => .err msg
        | .ok ((more, s'), it') =>
          let nextTask := if rest.isEmpty then .owed m more s' phase pc after fuel'
            else .owed m more s' phase pc (fun s'' => .owed m rest s'' phase pc after (fuel' + 1)) fuel'
          .next { st with next := it'.next, stack := nextTask :: tail }
    | .afterRetEnsures s pc inSplit =>
      let fin : V (Option SFact × Sym) := do
        symRetRange ctx s
        match ctx.contract.returns with
        | none => pure (none, s)
        | some e => if returnsWord ctx s e then pure (none, s) else do
          let (res, s1) ← seval ctx (symEnv ctx.contract) s e
          let rr := ctx.contract.retReg
          match res with
          | .val (.lin v) => do
            entail s1.facts (Lin.sub v (s1.reg rr))
            entail s1.facts (Lin.sub (s1.reg rr) v)
            pure (none, s1)
          | .tail c _ => pure (some (.value c (s1.reg rr)), s1)
          | _ => refuse "a function returns a number"
      let promises (s : Sym) : Option StepTask := if ctx.contract.postFacts.isEmpty then none else some (.promises s pc)
      match fin it with
      | .error msg => .err msg
      | .ok ((none, s1), it') =>
        .next { st with next := it'.next, stack := (promises s1).toList ++ tail }
      | .ok ((some goal, s1), it') =>
        let uStack := match goal with | .value c _ => [c.f] | _ => []
        let retBnd := if !inSplit && ctx.contract.ensures.isEmpty && ctx.contract.postFacts.isEmpty
          then some (st.next, s.nvars) else none
        .next { st with
          next := it'.next
          stack := .specGoalTask SPEC_FUEL s1 goal pc (some "returns") promises uStack retBnd :: tail }
    | .promises s pc =>
      match leftAt ctx (ownRun ctx) ctx.contract.places s it with
      | .error msg => .err msg
      | .ok ((left, s), it') =>
        let task := StepTask.placeFacts { pc := pc, names := [], keep := [], facts := ctx.contract.postFacts, decreases := .num 0 }
          (ctx.contract.withResult (.lin (s.reg ctx.contract.retReg)) (left ++ symEnv ctx.contract)) s (ctx.contract.postFacts.map (·, CASES_DEPTH)) .promisesDone
        .next { st with next := it'.next, stack := task :: tail }
    | .finishPlace p env s cont =>
      stepFinishPlace ctx st it p env s cont tail
    | .written p env s (clause :: more) cont => stepArray ctx st it p env s clause more cont tail
    | .written _ env s [] cont =>
      match cont with
      | .arriveJoin _ => .next { st with next := it.next, stack := tail }
      | .checkDone | .promisesDone | .callAsksDone .. | .tailAsksDone .. | .nextFact .. => .next { st with next := it.next, stack := tail }
      | .genJoin fuel base seen jstack p' first =>
        match assumeAtHead ctx "join place" p' first.nvars (first.general ctx p') it with
        | .error (msg, kind) => .err msg (some s!"join-entry {kind} pc={p'.pc}")
        | .ok (g, it') => .next { st with
            next := it'.next, stack := .instr fuel false base seen (p'.pc :: jstack) { g with q := first.q } p'.pc :: .pushJoin p' first :: tail }
      | .arriveLoop p' d =>
        let fin : V Unit := do
          let (d', s2) ← seval ctx env s p'.decreases
          match d' with
          | .val (.lin d') => entail s2.facts (Lin.sub (Lin.sub d d') (Lin.const 1))
          | _ => refuse "a place's number that decreases is no number"
        match fin it with
        | .error msg => .err msg
        | .ok ((), it') => .next { st with next := it'.next, stack := tail }
      | .genLoop fuel seen p' origNext =>
        let first := p'.keptOf ctx s
        let badVInit := p'.keepVec.filter fun r => !(first.vec.any fun kv => kv.1 == r)
        if let vr :: _ := badVInit then
          let vs := String.intercalate " " (badVInit.map toString)
          .err s!"at the place {p'.pc} vector register {vr} is not initialized\nall-unkept-vec {vs}"
        else
        let g0 := first.general ctx p'
        match assumeAtHead ctx "place" p' first.nvars g0 it with
        | .error (msg, kind) => .err msg (some s!"loop-entry {kind} pc={p'.pc}")
        | .ok (g, rest) =>
          match evalGeneralDecreases ctx p' first.nvars g0 g rest with
          | .error msg => .err msg
          | .ok ((g, d), it') =>
            let q0 : SMarks := { regq := placeQuiet ctx p' origNext.q.regq }
            let g := { g with q := q0 }
            .next { next := it'.next, jdone := []
                    stack := .instr fuel true g (⟨p', d, { first with q := q0 }⟩ :: seen) [] g p'.pc :: .restoreJdone st.jdone :: tail }

/-- Nearest enclosing instruction PC on the driver stack (used for exact source-line reporting). -/
def nearestPc : List StepTask → Option Nat
  | [] => none
  | .instr _ _ _ _ _ _ pc :: _ => some pc
  | .afterClears _ _ _ _ _ _ pc _ :: _ => some pc
  | _ :: more => nearestPc more

/-- The instruction at which the path that is followed stands, or the nearest. -/
def curPc (st : DriverState) : Option Nat :=
  match st.stack with
  | .onward _ _ _ _ _ (_, .at pc) _ :: _ => some pc
  | .onward _ _ _ _ _ (_, .returned) _ :: more => nearestPc more
  | .instr .. :: _ | .afterClears .. :: _ => nearestPc st.stack
  | _ => none

/-- The question may come from an instruction or from a later check of
its effects. Carry the origin through every return and place task. -/
private def questionPc (direct : Option Nat) : List StepTask → Option Nat
  | .retSplit _ _ pc _ :: _ | .retEnsures _ _ _ pc _ :: _ | .afterRetEnsures _ pc _ :: _ | .promises _ pc :: _
  | .specGoalTask _ _ _ pc _ _ _ _ :: _ | .owed _ _ _ _ pc _ _ :: _ => some pc
  | .factsCases _ p .. :: _ | .placeFacts p .. :: _ | .specFacts p .. :: _ | .specOne _ _ _ p .. :: _
  | .finishPlace p .. :: _ | .written p .. :: _ => some p.pc
  | _ => direct

/-- Where it is not seen which bytes of a part of an array a piece has, and the piece is not shown to have all of them: rows that are no less than zero where it has none,
since it begins behind them, or ends before them. -/
private def besideRows (m : Listed) (s : Sym) (lo hi : Row) : List Row :=
  match (stretches s.facts m.a s.mem lo hi).findSome? fun t => if t.piece.isSome then none else (s.mem.find? fun p => p.area == m.a && !p.apart s.facts t.lo t.hi).map (t, ·) with
  | some (t, p) => ([Lin.sub p.lo t.hi, Lin.sub t.lo p.hi].map tightenRow).filter fun r => !plain s.facts (Lin.sub (Lin.const (-1)) r)
  | none => []

private def numbers (ks : List Nat) : String := String.intercalate " " (ks.map toString)

/-- The state of what is to be shown now. -/
private def symNow : List StepTask → Option Sym
  | .specGoalTask _ s .. :: _ | .owed _ _ s .. :: _ | .retEnsures _ s .. :: _ | .afterRetEnsures s .. :: _ | .promises s _ :: _
  | .placeFacts _ _ s .. :: _ | .specFacts _ _ s .. :: _ | .specOne _ s .. :: _ => some s
  | _ => none

/-- Reads of one array that were given two unknowns, and whose places the facts now say at once to be one place: for each two of them the row that `t alike`
takes, the widest first. -/
private def alikeRows (s : Sym) : List Row :=
  let none_ (x : Row) := plain s.facts x || plain s.facts (tightenRow x)
  let rows := s.spans.flatMap fun (a, src, o, w) =>
    if (Lin.isConst o).isSome then []           -- (two places that are numbers are one only where they are one number)
    else s.spans.filterMap fun (b, src', o', w') =>
      if w' == w && (b < a || (Lin.isConst o').isSome) && o' != o && src' == src && none_ (Lin.sub o o') && none_ (Lin.sub o' o) &&
          !plainEq s.facts (Lin.var a) (Lin.var b) then some (w, Lin.sub (Lin.var a) (Lin.var b)) else none
  (rows.mergeSort fun x y => decide (y.1 ≤ x.1)).map (·.2)

/-- Where the proof runs out: these rows, and before which of its items `t alike` would stand (at the beginning of the innermost case). -/
private partial def alikeLines (ctx : Ctx) (arr : Array Item) (cur : DriverState) : String :=
  match stepOnce ctx cur arr with
  | .next cur => alikeLines ctx arr cur
  | _ =>
    let began := (cur.stack.findSome? fun | .ownEnd n _ => some n | _ => none) <|> cur.thing.map (·.1)
    match began, symNow cur.stack with
    | some n, some s => String.join ((alikeRows s).map fun r => s!"alike {n} {showRowSparse r}\n")
    | _, _ => ""

/-- Advance from the latest checkpoint as far as `.next` steps succeed, committing a checkpoint whenever
`next` strictly advances or 32 straight-line steps elapse while staying strictly below `arr.size`
(so every `items.line` read hit a present item and never observed end-of-proof). -/
partial def advance (ctx : Ctx) (arr : Array Item) (ckpts : Array DriverState)
    (withPc : Bool := false) : Except String Unit × Array DriverState :=
  let rec go (cur : DriverState) (cs : Array DriverState) (since : Nat) : Except String Unit × Array DriverState :=
    let mpc := curPc cur
    match stepOnce ctx cur arr with
    | .done => (.ok (), cs)
    | .err msg _ =>
      let msg' :=
        if withPc && msg.startsWith "need entail\n" then
          let beside := match cur.stack with
            | .owed m (.part lo hi :: _) s .. :: _ => String.join ((besideRows m s lo hi).map fun r => s!"beside {showRowSparse r}\n")
            | _ => ""
          match questionPc mpc cur.stack with
          | some pc => s!"{msg}at {pc}\n{beside}"
          | none => msg ++ beside
        else if withPc && (msg.startsWith "need below\n" || msg.startsWith "need compare\n") then
          let own := match cur.stack.findSome? fun | .ownEnd n _ => some n | _ => none with
            | some n => s!"own {n}\n" ++ match cur.retAt with | some (rn, nv) => s!"ret-at {rn} {nv}\n" | none => ""
            | none => ""
          -- A scalar return with no earlier output obligations. The driver
          -- reaches this task only before any case at this return. Give
          -- the producer its item boundary and variables in scope there.
          match cur.stack with
          | .afterRetEnsures s _ false :: _ =>
            if ctx.contract.ensures.isEmpty then
              s!"{msg}at-return {cur.next} {s.nvars}\n{own}"
            else msg ++ own
          | .specGoalTask _ _ _ _ _ _ _ (some (rNext, rNvars)) :: _ =>
            s!"{msg}at-return {rNext} {rNvars}\n{own}"
          | _ => msg ++ own
        else if msg.startsWith "need " || msg.startsWith "refused: " then msg else "refused: " ++ msg
      -- Give the producer the exact slice, never a verdict about another
      -- return. A proposed copy must pass symNext at its new site.
      let annotated := match cur.lastSplit with
        | some (lo, hi) =>
          if withPc && msg.startsWith "need " &&
              (hi == arr.size || msg.startsWith "need below\n" || msg.startsWith "need compare\n") then
            s!"{msg'}case-span {lo} {hi}\n"
          else msg'
        | none => msg'
      let choices := match cur.thing, cur.before with
        | some (item, n), _ => match (List.range n).filter (!cur.taken.contains ·) with
          | [] => ""
          | open_ => s!"thing {item} {numbers open_}\n"
        | none, some (pc, item, n) => s!"before {pc} {item} {numbers (List.range n)}\n"
        | _, _ => ""
      (.error (if withPc && msg.startsWith "need " then annotated ++ choices else annotated), cs)
    | .next cur' =>
      if cur'.next < arr.size && (cur'.next > cs.back!.next || since ≥ 32) then
        go cur' (cs.push cur') 0
      else
        go cur' cs (since + 1)
  go ckpts.back! ckpts 0

/-- For a return diagnostic, replay the existing bound checks separately.
Only the first failure consumes our attention; never infer it from a nearby call. -/
private def returnSite (ctx : Ctx) (s : Sym) (it : Items) : String := Id.run do
  let bounds := ctx.contract.retRange
  let mut cursor := it
  for (goal, i) in (bounds.rows (s.reg ctx.contract.retReg)).zipIdx do
    let .ok (_, more) := entail s.facts goal cursor
      | return if i == 0 && bounds.hi.isSome then "returns ceiling" else "returns floor"
    cursor := more
  return "returns"

/-- Last change to an indexed frame range at each offset on this path.
Only diagnostic replay carries this information. Offsets are from entry SP. -/
private abbrev FrameNotes := List (Int × Nat × String)

/-- An array of the frame that is known to hold a list made thing by thing. -/
private structure IndexedRun where
  off : Int
  list : Each
  deriving DecidableEq

private def IndexedRun.bytes (r : IndexedRun) : Nat := r.list.n * r.list.eb

private def indexedRuns (s : Sym) : List IndexedRun :=
  s.mem.filterMap fun p => match p.area, Lin.isConst p.lo with
    | .frame, some lo => p.says.findSome? fun x => match x with | .made l _ _ => some ⟨lo, l⟩ | _ => none
    | _, _ => none

private def frameChanges (ctx : Ctx) (before after : DriverState) (notes : FrameNotes) : FrameNotes :=
  let record (xs : FrameNotes) (off : Int) (pc : Nat) (why : String) :=
    (off, pc, why) :: xs.filter (fun e => e.1 != off)
  let lost (s t : Sym) (pc : Nat) (why : IndexedRun → String) :=
    (indexedRuns s).foldl (fun xs r => if (indexedRuns t).contains r then xs else record xs r.off pc (why r)) notes
  match before.stack, after.stack with
  | .onward _ _ _ _ _ (s, _) _ :: _, .factsCases _ p _ _ _ (.genJoin _ base _ _ _ first) :: _ =>
    lost s first p.pc fun r => if !svalListScoped base.nvars (r.list.env.map (·.2)) then "scope" else "join"
  | .written p _ s [] (.genLoop ..) :: _, .instr _ _ _ _ _ t _ :: _ =>
    lost s t p.pc fun _ => "loop"
  | .afterClears _ _ _ _ _ s pc i :: _, .onward _ _ _ _ _ (t, .at _) _ :: _ =>
    match (callTarget i).bind (ctx.callees.lookup ·) with
    | none => notes      -- (what an instruction writes is known)
    | some c =>
      let cells := match c.ensures with
        | [e] => match e.value with
          | .call f _ => match findDef ctx.defs f with
            | some d => match thingByThing d.body with
              | none => "indirect"
              | some (_, .call .., _) => "cells"
              | some _ => "element"
            | none => "cells"
          | _ => "cells"
        | _ => "cells"
      c.outs.foldl (fun acc (_, r, n) =>
        match frameAt s r with
        | some off =>
          let indexed := (indexedRuns t).any fun fr => fr.off == off && n.const? == some fr.bytes
          record acc off pc (if indexed then "indexed" else cells)
        | none => acc) notes
  | _, _ => notes

private def frameSite (ctx : Ctx) (s : Sym) (pc : Nat) (i : Instr) (notes : FrameNotes) : Option String := do
  let [.set _ (.call f args)] := i.effect | none
  let size ← memSize f
  let addr ← symWordAddr ctx i.bind s args
  let sp ← s.sp
  let rel := Lin.sub addr (s.reg RSP)
  guard (rel.coeff.getD RSP 0 == 0)
  let active := (indexedRuns s).map fun r => s!"{r.off - sp}:{r.bytes}:{r.list.eb}"
  let events := notes.map fun (off, atPc, why) => s!"{off - sp}:{atPc}:{why}"
  return s!"instruction read pc={pc} width={size} active={String.intercalate "," active} events={String.intercalate "," events} addr={showRowSparse rel}"

/-- The promise that is being shown at a return, `left` of them being not shown yet. -/
private def promise (p : Place) (left : Nat) : Option String :=
  p.facts[p.facts.length - left]?.map fun e => s!"promise says pc={p.pc} says={shown e}"

/-- Exact obligation from diagnostic replay, not part of the certificate. -/
def describeTask (ctx : Ctx) (it : Items) (notes : FrameNotes) (msg : String) : StepTask → Option String
  | .placeFacts p _ _ rem .promisesDone => promise p rem.length
  | .specFacts p _ _ _ rem .promisesDone | .specOne _ _ _ p _ _ rem .promisesDone _ => promise p (rem.length + 1)
  | .placeFacts p _ _ rem cont =>
    some s!"{contPhase cont} maintains idx={p.facts.length - rem.length} pc={p.pc}"
  | .specFacts p _ _ _ remExprs cont =>
    some s!"{contPhase cont} maintains idx={p.facts.length - remExprs.length - 1} pc={p.pc}"
  | .specOne _ _ _ p _ _ remExprs cont uStack =>
    let suf := if uStack.isEmpty then "" else s!" unfold={String.intercalate "->" uStack}"
    some s!"{contPhase cont} maintains idx={p.facts.length - remExprs.length - 1} pc={p.pc}{suf}"
  | .finishPlace p _ _ cont => some s!"{contPhase cont} cells pc={p.pc}"
  | .written p _ _ (_ :: _) cont =>
    let kind := if msg.contains "stack slot is not initialized" then "frame-init" else "writes"
    some s!"{contPhase cont} {kind} pc={p.pc}"
  | .written _ _ _ [] (.arriveLoop p' _) =>
    some s!"loop-back-edge decreases pc={p'.pc}"
  | .written _ _ _ [] (.genLoop _ _ p' _) =>
    let kind :=
      if (msg.splitOn "vector register").length > 1 then "vec-init"
      else "decreases"
    some s!"loop-entry {kind} pc={p'.pc}"
  | .specGoalTask _ _ _ _ site _ uStack _ =>
    let suf := if uStack.isEmpty then "" else s!" (while unfolding {String.intercalate " -> " uStack})"
    site.map fun s => s!"{s}{suf}"
  | .retEnsures _ _ (e :: _) _ _ =>
    some s!"ensures-return run={e.run}"
  | .owed m owed _ phase pc _ _ =>
    let run := m.array ctx
    let at_ := match owed with
      | .element j :: _ | .run _ j _ :: _ | .alike _ j :: _ => (Lin.isConst j).map fun k => m.o + k * (m.list.eb : Int)
      | _ => none
    some s!"{phase} byte run={run} offset={(at_.map toString).getD "symbolic"} pc={pc}"
  | .afterRetEnsures s _ _ => some (returnSite ctx s it)
  | .afterClears _ _ _ _ _ s pc i =>
    -- Context, not an inference about which rule requested a proof.
    if msg.contains "frame" || msg.startsWith "need entail" then frameSite ctx s pc i notes else none
  | _ => none

/-- Replay a failed proof once via `stepOnce` to capture the exact failing message and top `StepTask`
(used only by `odeprove --locate`; never relied on by `accord-verify-lean`). -/
partial def locateStep (ctx : Ctx) (arr : Array Item) :
    Option (String × Option String) :=
  let s0 := entrySym ctx
  let rec go (cur : DriverState) (notes : FrameNotes) (forks : List (Nat × FrameNotes)) : Option (String × Option String) :=
    match stepOnce ctx cur arr with
    | .done => none
    | .err msg site =>
      let msg' := if msg.startsWith "need " || msg.startsWith "refused: " then msg else "refused: " ++ msg
      let describe := describeTask ctx (itemsAt arr cur.next) notes msg'
      some (msg', site.orElse fun _ => cur.stack.head?.bind describe)
    | .next cur' =>
      let updated := frameChanges ctx cur cur' notes
      match cur'.stack with
      | .onward _ _ _ _ _ _ last :: tail =>
        -- A pending sibling starts with the history at the fork, not the
        -- events on the path just completed. The stack shrinks to its depth.
        let (path, rest) := match forks with
          | (depth, prior) :: older => if tail.length + 1 == depth then (prior, older) else (updated, forks)
          | [] => (updated, [])
        go cur' path (if last then rest else (tail.length, path) :: rest)
      | _ => go cur' updated forks
  go { next := 0, jdone := [], stack := [.entryAsks s0 ctx.contract.asks, .checkFinished] } [] []

/-- After `name` passes `verify`, check optional `result depends on` and any subsequent functions. -/
def finishRest (ctx : Ctx) (items : Array Item) (afterFns : List Fn) (doneAfter : List (String × Contract))
    (onlyTarget : Bool) : String :=
  -- Convert a long proof to a list only when the contract needs a second pass.
  match (if ctx.contract.resultHidden.isSome then resultVerdict ctx items.toList else none) with
  | some why => s!"{why}\nin {ctx.selfName.getD ""}"
  | none =>
    if onlyTarget then "shown"
    else
      let rec checkTail (fns : List Fn) (done : List (String × Contract)) : String :=
        match fns with
        | [] => "shown"
        | f :: more =>
          if done.any (fun d => d.1 == f.name) then s!"refused: two functions are named {f.name}\nin {f.name}"
          else
            let callees := if f.contract.decreases.isSome then (f.name, f.contract) :: done else done
            let selfName := if f.contract.decreases.isSome then some f.name else none
            let fctx : Ctx := {
              code := f.code, contract := f.contract, defs := ctx.defs, places := f.places, checks := f.checks,
              callees := callees, selfName := selfName, features := f.features
            }
            match verdict fctx f.proof with
            | some why => s!"{why}\nin {f.name}"
            | none => checkTail more ((f.name, f.contract) :: done)
      checkTail afterFns doneAfter

/-- Locate both arms of a direct return in one walk. At depth zero the
next split belongs to a sibling, even if this leaf consumes no items.
This is advice only; stepOnce separately checks the whole return. -/
private def caseSpans (ctx : Ctx) (pc fuel : Nat) (s : Sym) (it : Items) :
    Except String (Array String × Items) := do
  let (s, it) ← symAlike KNOWN s it
  match fuel, it.line it.next with
  | n + 1, some (.tag "split" _) => do
    let first := it.next
    let some (.know r) := it.line (first+1) | throw "missing split row"
    let (a, mid) ← caseSpans ctx pc n { s with facts := [r] ++ s.facts } { it with next := first+2 }
    let (b, stop) ← caseSpans ctx pc n { s with facts := [negation r] ++ s.facts } mid
    let x := Lin.scale (-1) r
    let bit := x.constant == 0 && (varIdx x.coeff 0).isSome && plain s.facts x &&
      plain s.facts (Lin.sub (Lin.const 1) x)
    let pos := plain s.facts r
    let neg := plain s.facts (negation r)
    let here := s!"case {pc} {first} {mid.next} {stop.next} {bit} {pos} {neg} {showRowSparse r}"
    return (#[here] ++ a ++ b, stop)
  | n + 1, some (.tag "either" k) => do
    let some c := s.choices[k]? | throw "no such choice is known"
    let (s1, it1) ← suppose c.promised ctx c.env s c.left { it with next := it.next + 1 }
    let (a, mid) ← caseSpans ctx pc n s1 it1
    let (s2, it2) ← suppose c.promised ctx c.env s c.right mid
    let (b, stop) ← caseSpans ctx pc n s2 it2
    return (a ++ b, stop)
  | _, _ => do
    let (_, rest) ← symReturnBody ctx s it
    return (#[], rest)

/-- Observe only a straight-line segment. Credit a row to an instruction
only when the instruction allocates a variable in it and produces that row.
Forget the segment at a branch, call, place or change of path. -/
private def rowSites (rows : List (Row × Nat)) (sites : List String)
    (before after : DriverState) : List String :=
  match before.stack, after.stack with
  | .instr .. :: _, .afterClears .. :: _ => sites
  | .onward .. :: _, .instr .. :: _ => sites
  | .afterClears _ _ _ _ _ s pc i :: _, .onward _ _ _ _ _ (t, .at _) _ :: _ =>
    if (callTarget i).isSome || (tailTarget i).isSome then [] else
    match shape i.effect with
    | .plain =>
      rows.foldl (fun acc (r, k) =>
        if s.nvars < r.coeff.length && r.coeff.length ≤ t.nvars && t.facts.list.any (· == r) then
          s!"made {k} {pc} {showRowSparse r}" :: acc
        else acc) sites
    | _ => []
  | _, _ => []

/-- Item numbers are local to this function, not physical certificate lines.
Report entry matches and machine origins for just the selected refutation. -/
private partial def proofOutline (ctx : Ctx) (arr : Array Item) (focus : Option Nat) :
    Except String (Array String) := do
  let s0 := entrySym ctx
  let rows ← match focus with
    | none => pure []
    | some k => match arr[k]? with
      | some (.proof rs _) => pure rs.zipIdx
      | _ => throw "focus is not an arithmetic item"
  let initial := rows.filterMap fun (r, k) =>
    if s0.facts.list.any (· == r) then some s!"entry {k} {showRowSparse r}" else none
  let rec go (cur : DriverState) (sites : List String) (splitEnds : List Nat) (out : Array String) : Except String (Array String) := do
    match stepOnce ctx cur arr with
    | .done => return out
    | .err msg _ => throw msg
    | .next nxt =>
      let mut lines := out
      let mut ends := splitEnds
      if let .afterClears _ _ _ _ _ s pc i :: _ := cur.stack then
        match shape i.effect with
        | .ret | .retLink _ =>
          if match arr[cur.next]? with | some (.tag name _) => name == "split" || name == "either" || name == "alike" | _ => false then
            let (cases, stop) ← caseSpans ctx pc CASES_DEPTH s (itemsAt arr cur.next)
            lines := lines ++ cases
            if let .retSplit .. :: _ := nxt.stack then
              ends := stop.next :: ends
            else if stop.next != nxt.next then
              throw "case boundaries disagree with instruction replay"
        | _ => pure ()
      else if let .markSplit _ :: _ := cur.stack then
        match ends with
        | exp :: rest =>
          if exp != cur.next then throw "case boundaries disagree with instruction replay"
          ends := rest
        | [] => pure ()
      let mut track := []
      if let some k := focus then
        if cur.next ≤ k && k < nxt.next then lines := lines ++ sites.toArray
        if nxt.next ≤ k then track := rowSites rows sites cur nxt
      go nxt track ends lines
  go { next := 0, jdone := [], stack := [.entryAsks s0 ctx.contract.asks, .checkFinished] }
    [] [] (#[s!"items {arr.size}"] ++ initial.toArray)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--outline", _, _, tablePath, statementPath, proofPath]
  | ["--locate", "--only", _, tablePath, statementPath, proofPath]
  | ["--locate", tablePath, statementPath, proofPath] =>
    let onlyOpt : Option String := match args with
      | ["--outline", nm, _, _, _, _] | ["--locate", "--only", nm, _, _, _] => some nm
      | _ => none
    let table ← match readTable (← IO.FS.readFile tablePath) with
      | .ok t => pure t
      | .error e => IO.println e; return 2
    let job ← match ← Job.readPair table statementPath proofPath with
      | .error e => IO.println e; return 2
      | .ok job => pure job
    if let .error e := job.checkSections onlyOpt then IO.println e; return 1
    let mut done : List (String × Contract) := []
    for f in job.fns do
      if done.any (fun d => d.1 == f.name) then
        IO.println s!"refused: two functions are named {f.name}\nin {f.name}"; return 1
      let callees := if f.contract.decreases.isSome then (f.name, f.contract) :: done else done
      let selfName := if f.contract.decreases.isSome then some f.name else none
      if (onlyOpt.isNone || onlyOpt == some f.name) && (job.assumed.lookup f.name).isNone then
        let baseCtx : Ctx := { code := f.code, contract := f.contract, defs := job.defs, places := f.places, checks := f.checks, callees := callees,
                               selfName := selfName, features := f.features }
        let ctx : Ctx := { baseCtx with advice := {
          specMeta := specMetaAtStop baseCtx, needMeta := varOrigins baseCtx, heldMeta := heldMetaFor baseCtx } }
        if let ["--outline", _, focus, _, _, _] := args then
          let item := recordNat focus
          if focus != "-" && item.isNone then
            IO.println "outline expects an item number or -"; return 2
          if let some why := passIssue ctx then IO.println why; return 1
          match proofOutline ctx f.proof.toArray item with
          | .ok records =>
            if let some why := resultVerdict ctx f.proof then IO.println why; return 1
            IO.println (String.intercalate "\n" records.toList); return 0
          | .error msg => IO.println s!"outline replay: {msg}"; return 1
        match locateRefusal ctx f.proof with
        | some why =>
          let stepRes := locateStep ctx f.proof.toArray
          let why' :=
            match stepRes with
            | some (w2, _) =>
              if (why.splitOn "a byte of the run is not known written").length > 1
                 || (w2.splitOn "(while unfolding ").length > 1 then
                let pcHdr := match (why.splitOn "\n") with | h :: _ => if h.startsWith "at +" then h ++ "\n" else "" | _ => ""
                let pathLines := (why.splitOn "\n").filter fun (l : String) =>
                  l.startsWith "path-place " || l.startsWith "path-branch " || l.startsWith "path-neq " || l.startsWith "path-truncated "
                let base := if w2.startsWith "at +" then w2 else pcHdr ++ w2
                if pathLines.isEmpty then base else base ++ "\n" ++ String.intercalate "\n" pathLines
              else why
            | none => why
          let obLine := match stepRes with
            | some (_, some ob) => s!"\nobligation {ob}"
            | _ => ""
          IO.println s!"{why'}{obLine}\nin {f.name}"; return 1
        | none =>
          if onlyOpt.isSome then
            IO.println "shown"
            return 0
      done := (f.name, f.contract) :: done
    if let some nm := onlyOpt then
      IO.println s!"refused: {nm} is no function of the statement\nin {nm}"
      return 1
    IO.println "shown"
    return 0
  | ["--only", "--with-pc", tablePath, statementPath, headPath, name]
  | ["--with-pc", "--only", tablePath, statementPath, headPath, name]
  | ["--with-pc", tablePath, statementPath, headPath, name]
  | ["--only", tablePath, statementPath, headPath, name]
  | [tablePath, statementPath, headPath, name] =>
    let onlyTarget := args.contains "--only"
    let withPc := args.contains "--with-pc"
    let table ← match readTable (← IO.FS.readFile tablePath) with
      | .ok t => pure t
      | .error e => say s!"{e}\n.end\n"; return 2
    let job ← match ← Job.readPair table statementPath headPath with
      | .error e => say s!"{e}\n.end\n"; return 2
      | .ok job => pure job
    if !job.fns.any (fun f => f.name == name) then say s!"refused: {name} is no function of the statement\n.end\n"; return 2

    if let .error e := job.checkSections (if onlyTarget then some name else none) then
      say s!"{e}\n.end\n"; return 1

    -- Checkpoints refer to the declarations in the head. A batch adds
    -- items only; never accept new declarations and then discard them.
    let baseJob : Job := { job with
      cur := some name
      block := .outside
      fns := job.fns.map fun f =>
        if f.name == name then { f with proof := [], places := [], checks := [] } else f }
    let batchItems (j : Job) : Except String (List Item × Array Row) := do
      if j.cur != some name then throw "refused: a batch cannot start another function"
      let some f := j.fns.find? (fun f => f.name == name) | throw "refused: missing batch target"
      unless f.places.isEmpty && f.checks.isEmpty do
        throw "refused: put places, joins and checks in the proof head, not in a batch"
      return (f.proof.reverse, j.rowDict)

    -- Verify any functions before `name` (unless `--only`), and capture `name`'s context + trailing functions.
    let mut done : List (String × Contract) := []
    let mut targetCtx : Option Ctx := none
    let mut targetFn : Option Fn := none
    let mut afterFns : List Fn := []
    let mut foundTarget := false
    for f in job.fns do
      if foundTarget then
        afterFns := afterFns ++ [f]
      else
        if done.any (fun d => d.1 == f.name) then
          say s!"refused: two functions are named {f.name}\nin {f.name}\n.end\n"; return 0
        let callees := if f.contract.decreases.isSome then (f.name, f.contract) :: done else done
        let selfName := if f.contract.decreases.isSome then some f.name else none
        let ctx : Ctx := { code := f.code, contract := f.contract, defs := job.defs, places := f.places, checks := f.checks, callees := callees,
                           selfName := selfName, features := f.features }
        if f.name == name then
          if let some why := passIssue ctx then
            say s!"{why}\nin {name}\n.end\n"; return 0
          targetCtx := some { ctx with advice := adviceFor ctx }
          targetFn := some f
          foundTarget := true
        else
          if !onlyTarget && (job.assumed.lookup f.name).isNone then     -- (one that is assumed to keep its contract has no code)
            match verdict ctx f.proof with
            | some why => say s!"{why}\nin {f.name}\n.end\n"; return 0
            | none => pure ()
          done := (f.name, f.contract) :: done

    let some ctx := targetCtx | return 2
    let some tf := targetFn | return 2
    let doneAfter := (tf.name, tf.contract) :: done

    let s0 := entrySym ctx
    let initState : DriverState := { next := 0, jdone := [], stack := [.entryAsks s0 ctx.contract.asks, .checkFinished] }
    let mut items : Array Item := tf.proof.toArray
    let mut curRowDict : Array Row := job.rowDict
    let mut ckpts : Array DriverState := #[initState]
    let mut batches : Array (Nat × Nat × Nat) := #[]

    let evalCurrent (curItems : Array Item) (curCkpts : Array DriverState) : (String × Bool × Array DriverState) :=
      let (res, ckpts') := advance ctx curItems curCkpts withPc
      match res with
      | .error why => (s!"{why}\nin {name}", true, ckpts')
      | .ok () =>
        let restMsg :=
          let raw := finishRest ctx curItems afterFns doneAfter onlyTarget
          if raw.endsWith "\nin " then s!"{raw}{name}" else raw
        (restMsg, false, ckpts')

    let (firstMsg, firstMore, ckpts0) := evalCurrent items ckpts
    ckpts := ckpts0
    say (firstMsg ++ "\n" ++ (if firstMore then ".more\n" else ".end\n"))
    if !firstMore then return 0

    let stdin ← IO.getStdin
    try
      while true do
        let some command ← nextRecord stdin | break
        match words command with
        | ["alike"] => say (alikeLines ctx items ckpts.back! ++ ".alike\n")
        | ["lines", count] =>
          let some n := recordNat count | say "refused: expected a decimal record count\n.end\n"; return 2
          let mut batch := Except.ok (ε := String) { baseJob with rowDict := curRowDict }
          for _ in [:n] do
            let some line ← nextRecord stdin | say "refused: EOF inside counted batch\n.end\n"; return 2
            batch := batch.bind fun j => Job.line table true j line
          match batch.bind batchItems with
          | .error why => say s!"{why}\n.end\n"
          | .ok ([], _) => say "refused: no line of a proof among those given\n.end\n"
          | .ok (newItems, newRowDict) =>
            let prevItemsLen := items.size
            let prevCkptsLen := ckpts.size
            let prevDictLen := curRowDict.size
            let items' := items ++ newItems.toArray
            let (msg, more, ckpts') := evalCurrent items' ckpts
            if more then
              batches := batches.push (prevItemsLen, prevCkptsLen, prevDictLen)
              items := items'
              curRowDict := newRowDict
              ckpts := ckpts'
              say (msg ++ "\n.more\n")
            else
              -- Do not retain this batch when `.end` is reported (`session.py` does not push it).
              say (msg ++ "\n.end\n")
        | ["back"] =>
          if h : 0 < batches.size then
            let (prevItemsLen, prevCkptsLen, prevDictLen) := batches[batches.size - 1]
            batches := batches.pop
            items := items.shrink prevItemsLen
            ckpts := ckpts.shrink prevCkptsLen
            curRowDict := curRowDict.shrink prevDictLen
          say ".back\n"
        | _ => say "refused: expected lines N or back\n.end\n"; return 2
      return 0
    catch e =>
      say s!"{e}\n.end\n"; return 2
  | _ => say "odeprove TABLE STATEMENT HEAD NAME | odeprove --locate TABLE STATEMENT PROOF | odeprove --outline NAME ITEM|- TABLE STATEMENT PROOF\n.end\n"; return 2
