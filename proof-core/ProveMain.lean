import Reader
import Advice
/-!
The verifier as the PROVER's helper:  `odeprove TABLE STATEMENT HEAD NAME`

Nobody relies on this program. It says what `odeverify` would say of a proof that is still being written,
without going through the proof from its first line each time a line is added. A finished proof is given
to `odeverify`, which alone says `shown` to a reader.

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

/-- One pure continuation frame of the incremental verifier driver. -/
inductive StepTask where
  | instr (fuel : Nat) (trunk : Bool) (base : Sym) (seen : List Seen) (jstack : List Nat) (s : Sym) (pc : Nat)
  | afterClears (fuel : Nat) (trunk : Bool) (base : Sym) (seen : List Seen) (jstack : List Nat) (s : Sym) (pc : Nat) (i : Instr)
  | onward (fuel : Nat) (trunk : Bool) (base : Sym) (seen : List Seen) (jstack : List Nat) (next : Sym × Next) (isLast : Bool)
  | placeFacts (p : Place) (env : List (String × SVal)) (s : Sym) (rem : List (SExpr × Nat)) (cont : PlaceCont)
  | specFacts (p : Place) (env : List (String × SVal)) (s : Sym) (remFacts : List SFact) (remExprs : List (SExpr × Nat)) (cont : PlaceCont)
  | specOne (fuel : Nat) (s : Sym) (goal : SFact) (p : Place) (env : List (String × SVal)) (remFacts : List SFact) (remExprs : List (SExpr × Nat)) (cont : PlaceCont) (unfoldStack : List String := [])
  | specGoalTask (fuel : Nat) (s : Sym) (goal : SFact) (pc : Nat) (site : Option String) (after : Sym → Option StepTask) (unfoldStack : List String := []) (retBoundary : Option (Nat × Nat) := none)
  | filledBytes (env : List (String × SVal)) (x : String) (b : SExpr) (w : Nat) (lo : Row) (eb : Nat) (useSpec : Bool) (k : Nat) (count : Nat) (s : Sym) (runName : String) (phase : String) (pc : Nat) (after : Sym → StepTask)
  | rangePoints (paramsR : List String) (xR : String) (bR : SExpr) (rgArgs : List SVal) (paramsE : List String) (xE : String) (bE : SExpr) (vs : List SVal) (eb : Nat) (s : Sym) (k : Nat) (count : Nat) (runName : String) (pc : Nat) (after : Unit → StepTask)
  | retSplit (depth : Nat) (s : Sym) (pc : Nat) (inSplit : Bool)
  | markSplit (lo : Nat)
  | retMarks (s : Sym)
  | retEnsures (env : List (String × SVal)) (s : Sym) (rem : List Ensure) (pc : Nat) (inSplit : Bool)
  | afterRetEnsures (s : Sym) (pc : Nat) (inSplit : Bool)
  | finishPlace (p : Place) (s : Sym) (cont : PlaceCont)
  | afterRange (p : Place) (s : Sym) (cont : PlaceCont)
  | pushJoin (p : Place) (first : Sym)
  | restoreJdone (saved : List JoinEntry)
  | checkFinished

structure DriverState where
  next : Nat
  jdone : List JoinEntry
  stack : List StepTask
  -- Item interval of the last whole return proved by cases in this prefix.
  lastSplit : Option (Nat × Nat) := none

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

/-- Finish a place check after all `p.facts` have been established: check lanes/cells, then run
`rangeShown` (byte-by-byte via `filledBytes` so each output byte checkpoints independently). -/
def stepFinishPlace (ctx : Ctx) (st : DriverState) (arr : Array Item) (p : Place) (s : Sym) (cont : PlaceCont)
    (tail : List StepTask) : StepOut :=
  match cont with
  | .checkDone => .next { st with stack := tail }
  | _ =>
  let laneErr := match cont with
    | .arriveJoin _ | .genJoin .. => s!"at the join place {p.pc} the vector registers are not shown to hold what the place says"
    | .arriveLoop .. => s!"at the place {p.pc} the vector registers are not shown to hold what the place says, on coming there again"
    | .genLoop .. => s!"at the place {p.pc} the vector registers are not shown to hold what the place says"
    | .checkDone => ""
  let cellErr := match cont with
    | .arriveJoin _ | .genJoin .. => s!"at the join place {p.pc} a cell of the frame is not shown to hold what the place says"
    | .arriveLoop .. => s!"at the place {p.pc} a cell of the frame is not shown to hold what the place says, on coming there again"
    | .genLoop .. => s!"at the place {p.pc} a cell of the frame is not shown to hold what the place says"
    | .checkDone => ""
  if !(p.lanes.all (lanesShown ctx p s)) then .err laneErr
  else if !(p.cells.all (cellShown ctx p s)) then .err cellErr
  else
    match p.wrote with
    | none => .next { st with stack := .afterRange p s cont :: tail }
    | some (run, loExpr, f, argsExpr, fromStart) =>
      if !frameVarsPresent p.frameVars s then .err s!"at the place {p.pc} a stack slot is not initialized"
      else
      match findOutNamed run ctx.contract.outs 0 with
      | none => .err "a place says what is written of what is no run given to write"
      | some (w, n) =>
        let env := placeEnv ctx p s
        let prep : V (List (String × SVal) × String × SExpr × Row × Nat × Nat × Sym) := do
          let (lo0, s1) ← seval ctx env s loExpr
          let (lo, s2) ← numberV ctx (opener ctx DEEP) s1 lo0
          let (f', vs, s3) ← resolveEachCall ctx "a place says what is written by what is no list made thing by thing from 0 on" DEEP env s2 (.call f argsExpr)
          match eachOfStrided ctx f' vs.length with
          | none => refuse "a place says what is written by what is no list made thing by thing from 0 on"
          | some (params, x, b, hi, eb) =>
            if n < hi * eb then refuse "a place says more is written than the run has places"
            else do
              entail s3.facts lo
              let base := rangeBase s3 w f' vs hi fromStart eb
              let diff := if fromStart then Lin.sub lo base else Lin.sub base lo
              let start := if fromStart then base else lo
              match constOf s3.facts diff with
              | some k =>
                if k < 0 || GROW < k then refuse s!"a place: what is written does not reach from where the place says (run {run}, change {k} elements; expected 0 through {GROW})"
                else pure (params.zip vs, x, b, start, eb, k.toNat, s3)
              | none => refuse s!"a place: where the written places begin is not known by a number from where they began before (run {run}, prev={showRowSparse base}, now={showRowSparse lo})"
        match prep (itemsAt arr st.next) with
        | .error msg => .err msg
        | .ok ((fenv, x, b, start, eb, cnt, s3), it') =>
          .next { st with
            next := it'.next
            stack := .filledBytes fenv x b w start eb false 0 cnt s3 run (contPhase cont) p.pc (fun s' => .afterRange p s' cont) :: tail }

/-- Check place arrival invariants (kept registers, trace-clean registers/slots, kept frame slots,
initialized frame vars, callee-saved vectors). Emits all failing registers or slots on a second
advice line (`all-unkept`, `all-marked`, `all-marked-frame`, `all-unkept-frame`) so `prove.py`
updates a place in one restart instead of one register per restart. -/
private def checkPlaceArrival (kind : String) (p : Place) (first s : Sym) (vecMsg : String) : Option String :=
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
      let badMarkF := first.q.fq.filter fun c => !s.q.fq.contains c
      if let c :: _ := badMarkF then
        let cs := String.intercalate " " (badMarkF.map toString)
        some s!"at the {kind} {p.pc} stack slot {c} may depend on values kept out of the trace, which it did not on first coming there\nall-marked-frame {cs}"
      else if !(first.q.frq.all s.q.frq.contains) then
        some s!"at the {kind} {p.pc} a local buffer may depend on values kept out of the trace, which it did not on first coming there"
      else
        let badFrame := first.frame.filter fun cell => !s.frame.contains cell
        if let cell :: _ := badFrame then
          let cs := String.intercalate " " (badFrame.map fun c => toString c.1)
          some s!"at the {kind} {p.pc} stack slot {cell.1} does not hold what it held on first coming there\nall-unkept-frame {cs}"
        else if !(first.frameRuns.all fun fr => s.frameRuns.contains fr) then
          some s!"at the {kind} {p.pc} a local buffer written before the {kind} was modified"
        else if p.carriesOutput && !wroteMatches s.facts first.wrote s.wrote then
          some s!"at the {kind} {p.pc} an output byte written before the {kind} was modified"
        else if p.carriesOutput && !rangeMatches s.facts first.range s.range then
          some s!"at the {kind} {p.pc} an output range written before the {kind} was modified"
        else if !frameVarsPresent p.frameVars s then
          some s!"at the {kind} {p.pc} a stack slot is not initialized"
        else if !(first.vecIntact.all s.vecIntact.contains) then
          some vecMsg
        else
          let badVec := first.vec.filter fun kv => s.vec.lookup kv.1 != some kv.2
          if let kv :: _ := badVec then
            let vs := String.intercalate " " (badVec.map fun x => toString x.1)
            some s!"at the {kind} {p.pc} vector register {kv.1} does not hold what it held on first coming there\nall-unkept-vec {vs}"
          else if !first.vec.isEmpty && !tabExtCheck first.tab s.tab then
            let vs := String.intercalate " " (first.vec.map fun x => toString x.1)
            some s!"at the {kind} {p.pc} vector word table changed across arrivals\nall-unkept-vec {vs}"
          else none

/-- Diagnostic wrapper around `specGoal` that tracks the outer-to-inner unfolded `def` stack
and annotates non-`need` refusals with `(while unfolding outer -> inner)`. Lives in `ProveMain`
only (zero verifier lines). -/
private def proveSpecGoal (ctx : Ctx) : Nat → Sym → SFact → List String → V Sym
  | 0, _, _, uStack =>
    let suf := if uStack.isEmpty then "" else s!" (while unfolding {String.intercalate " -> " uStack})"
    refuse s!"too many definitions opened for one fact{suf}"
  | fuel + 1, s, goal, uStack => fun it =>
    let suf := if uStack.isEmpty then "" else s!" (while unfolding {String.intercalate " -> " uStack})"
    let tagErr (msg : String) : String :=
      if msg.startsWith "need " || suf.isEmpty then msg else s!"{msg}{suf}"
    if holdsSpec s.spec goal then .ok (s, it)
    else match pop it with
      | .error msg => .error msg
      | .ok (some (.tag name n), it1) =>
        if name == "open" then
          match (callsOf s.spec goal)[n]? with
          | some c =>
            let uStack' := if uStack.getLast? == some c.f then uStack else uStack ++ [c.f]
            let suf' := s!" (while unfolding {String.intercalate " -> " uStack'})"
            match openCall ctx s c it1 with
            | .error msg => .error (if msg.startsWith "need " then msg else s!"{msg}{suf'}")
            | .ok (s', it2) =>
              proveSpecGoal ctx fuel s' goal uStack' it2
          | none => .error s!"no such use of a definition to open{suf}"
        else if name == "carry" then
          match carry ctx s goal n it1 with
          | .error msg => .error (tagErr msg)
          | .ok ((), it2) => .ok (s, it2)
        else if name == "same" then
          let calls := callsOf s.spec goal
          match calls[n / 256]?, calls[n % 256]? with
          | some ci, some cj =>
            match sameUse ctx s ci cj it1 with
            | .error msg => .error (tagErr msg)
            | .ok ((), it2) =>
              proveSpecGoal ctx fuel { s with spec := .same ci cj :: s.spec } goal uStack it2
          | _, _ => .error s!"no such pair of uses of a definition{suf}"
        else .error (tagErr "open, carry, or same is expected")
      | .ok (some _, _) => .error (tagErr "open, carry, or same is expected")
      | .ok (none, _) =>
        match specGoal ctx (fuel + 1) s goal it with
        | .error msg => .error (tagErr msg)
        | .ok r => .ok r

/-- The steps of `buildGeneralPlace`, recording the clause being read on failure.
    The loop guard and measure come after this, as does code following a join. -/
def assumeAtHead (ctx : Ctx) (kind : String) (p : Place) (g0 : Sym) (it : Items) :
    Except (String × String) (List Sym × Items) := do
  if !frameVarsPresent p.frameVars g0 then
    throw (s!"refused: at the {kind} {p.pc} a stack slot is not initialized", "frame-init")
  if !noDupMutRuns p.muts then
    throw (s!"refused: at the {kind} {p.pc} a mutable run appears twice in `mut` clauses", "muts")
  let env := placeEnv ctx p g0
  let mut acc : List Sym × Items := ([g0], it)
  for (e, i) in p.facts.zipIdx do
    acc ← (supposeMany ctx env acc.1 [e] acc.2).mapError fun msg => (msg, s!"assume idx={i}")
  let mut out : List Sym := []
  let mut curIt := acc.2
  for g in acc.1 do
    let (gl, it1) ← (fold (supposeLanes ctx p) g p.lanes curIt).mapError fun msg => (msg, "lanes")
    let (gc, it2) ← (fold (supposeCell ctx p) gl p.cells it1).mapError fun msg => (msg, "cells")
    let (gr, it3) ← (supposeRange ctx p gc it2).mapError fun msg => (msg, "writes")
    let (gm, it4) ← (fold (supposeMut ctx p g0) gr p.muts it3).mapError fun msg => (msg, "muts")
    out := out ++ [gm]
    curIt := it4
  pure (out, curIt)

/-- Execute one pure step of the verifier driver, calling `Core` functions directly. -/
def stepOnce (ctx : Ctx) (codeMap : Std.HashMap Nat Instr) (st : DriverState) (arr : Array Item) : StepOut :=
  match st.stack with
  | [] => .done
  | task :: tail =>
    let it := itemsAt arr st.next
    match task with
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
      if fuel == 0 then .err "a path longer than the verifier goes"
      else match codeMap.get? pc with
      | none => .err s!"no instruction at {pc}"
      | some i =>
        match symClears ctx pc CLEARS s it with
        | .error msg => .err msg
        | .ok (s', it') =>
          let checks := ctx.checks.filter fun c => c.pc == pc
          match checks.find? fun c => !(c.names.all fun nr => nr.2 < ctx.nreg) || !frameVarsPresent c.frameVars s' with
          | some bad => .err s!"at the check {bad.pc} a register or stack slot is out of range"
          | none =>
            let checkTasks := checks.map fun c =>
              StepTask.placeFacts { pc := c.pc, names := c.names, keep := [], facts := c.facts, decreases := .num 0, frameVars := c.frameVars }
                (checkEnv ctx c s') s' (c.facts.map (·, ESTABLISH_SPLIT_DEPTH)) .checkDone
            .next { st with next := it'.next, stack := checkTasks ++ (.afterClears (fuel - 1) trunk base seen jstack s' pc i :: tail) }
    | .afterClears fuel trunk base seen jstack s pc i =>
      let isSplitNext := match it.line it.next with | some (.tag "split" _) => true | _ => false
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
          .next { st with stack := .retSplit RETURN_DEPTH s pc false :: post }
      else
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
              match checkPlaceArrival "join place" e.place e.first s "at the join place a callee-saved vector register was modified" with
              | some msg => .err msg
              | none =>
                .next { st with stack := .placeFacts e.place (placeEnv ctx e.place s) s (e.place.facts.map (·, ESTABLISH_SPLIT_DEPTH)) (.arriveJoin e.place) :: tail }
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
                      let badFScope := p.frameKeep.filter fun o => !(next.1.frame.any fun c => c.1 == o && !p.isDroppedFrame c.1 && decide (c.2.coeff.length ≤ base'.nvars))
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
                if p.facts.any (fun e => e.hasOr && !e.namesOk (placeCleanName ctx p first.q) []) then
                  .err s!"at the join place {pc'} a disjunctive invariant may only depend on values allowed in the trace"
                else
                let s := next.1
                match checkPlaceArrival "join place" p first s "at the join place a callee-saved vector register was modified" with
                | some msg => .err msg
                | none =>
                  .next { st with stack := .placeFacts p (placeEnv ctx p s) s (p.facts.map (·, ESTABLISH_SPLIT_DEPTH)) (.genJoin fuel base' seen jstack p first) :: tail }
          else
            match seen.find? (fun e => e.place.pc == pc') with
            | some e =>
              let s := next.1
              match checkPlaceArrival "place" e.place e.first s "at the place a callee-saved vector register was modified in the loop" with
              | some msg => .err msg
              | none =>
                .next { st with stack := .placeFacts e.place (placeEnv ctx e.place s) s (e.place.facts.map (·, ESTABLISH_SPLIT_DEPTH)) (.arriveLoop e.place e.d) :: tail }
            | none =>
              let q0 : SMarks := { regq := placeQuiet ctx p next.1.q.regq, fq := placeQuietFrame ctx p next.1.q.fq, frq := placeQuietFrq p next.1.q.frq }
              if p.facts.any (fun e => e.hasOr && !e.namesOk (placeCleanName ctx p q0) []) then
                .err s!"at the place {pc'} a disjunctive invariant may only depend on values allowed in the trace"
              else if !p.keep.contains RSP || p.names.any (fun (_, r) => decide (ctx.nreg ≤ r)) ||
                 !frameVarsPresent p.frameVars next.1 || (!p.cells.isEmpty && !ctx.contract.valArrays.isEmpty) then
                .err "a place must keep the stack pointer, name registers, and have initialized stack slots"
              else
                let s := next.1
                .next { st with stack := .placeFacts p (placeEnv ctx p s) s (p.facts.map (·, ESTABLISH_SPLIT_DEPTH)) (.genLoop fuel seen p s) :: tail }
    | .placeFacts p env s rem cont =>
      match rem with
      | [] => .next { st with stack := .finishPlace p s cont :: tail }
      | (e, splitDepth) :: rest =>
        match e with
        | .bin "&&" a b =>
          .next { st with stack := .placeFacts p env s ((a, splitDepth) :: (b, splitDepth) :: rest) cont :: tail }
        | .bin "||" a b =>
          match pop it with
          | .error msg => .err msg
          | .ok (some (.tag nm k), it1) =>
            if k == 0 && nm == "left" then
              .next { st with next := it1.next, stack := .placeFacts p env s ((a, splitDepth) :: rest) cont :: tail }
            else if k == 0 && nm == "right" then
              .next { st with next := it1.next, stack := .placeFacts p env s ((b, splitDepth) :: rest) cont :: tail }
            else if nm == "split" then
              match splitDepth with
              | 0 => .err "disjunctive split depth limit exceeded"
              | depth + 1 =>
                match it1.line it1.next with
                | some (.know r) =>
                  if r.coeff.length ≤ s.nvars then
                    let it2 := { it1 with next := it1.next + 1 }
                    .next { st with
                      next := it2.next
                      stack := .placeFacts p env { s with facts := r :: s.facts } [(e, depth)] .checkDone
                               :: .placeFacts p env { s with facts := Lin.sub (Lin.const (-1)) r :: s.facts } [(e, depth)] .checkDone
                               :: .placeFacts p env s rest cont
                               :: tail }
                  else .err "split row references an unknown variable"
                | _ => .err "split expects a row (`k ...`)"
            else
              .err "expected `left`, `right`, or `split` for a disjunctive assertion"
          | .ok (some _, _) => .err "expected `left`, `right`, or `split` for a disjunctive assertion"
          | .ok (none, _) => .err "need disj\n"
        | _ =>
          let stepA : V (List SFact × Sym) := do
            let (rows, facts, s1) ← assertion ctx env s e
            each (entail s1.facts) rows
            pure (facts, s1)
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
    | .filledBytes env x b w lo eb useSpec k count s runName phase pc after =>
      if count == 0 then
        .next { st with stack := after s :: tail }
      else
        let here := Lin.add lo (Lin.const (k : Int))
        let byteOff := if eb == 1 then here else Lin.scale (eb : Int) here
        match wroteElemAt s.facts w byteOff s.wrote eb with
        | none =>
          let atWord := match Lin.isConst byteOff with
            | some j => j >= 0 && (wroteWIds s.wroteW w (j.toNat / 4) ((j.toNat % 4 + eb + 3) / 4) 0).isSome
            | none => false
          if atWord then
            .err s!"a place: word terms cover this element but the byte proof lacks a matching range (run {runName}, offset {showRowSparse byteOff}, width {eb}, phase {phase})"
          else
            .err s!"a place: a byte of the run is not known written (run {runName}, offset {showRowSparse byteOff}, phase {phase})"
        | some val =>
          let oneElem : V (Option (SFact × Sym) × Sym) := do
            let (res, s1) ← seval ctx ((x, .lin here) :: env) s b
            match res with
            | .val (.lin v) => do
              entail s1.facts (Lin.sub v val)
              entail s1.facts (Lin.sub val v)
              pure (none, s1)
            | .tail c hi =>
              if useSpec then pure (some (.value c val, s1), s1)
              else do
                let (v, s1) ← numberV ctx (opener ctx DEEP) s1 (.tail c hi)
                entail s1.facts (Lin.sub v val)
                entail s1.facts (Lin.sub val v)
                pure (none, s1)
            | _ => refuse "a number is expected (or a use of a definition whose value is held)"
          match oneElem it with
          | .error msg => .err msg
          | .ok ((none, s1), it') =>
            .next { st with next := it'.next, stack := .filledBytes env x b w lo eb useSpec (k + 1) (count - 1) s1 runName phase pc after :: tail }
          | .ok ((some (goal, s1), _), it') =>
            let offStr := if here.coeff.all (· == 0) then toString (here.constant * (eb : Int)) else "symbolic"
            let site := some s!"{phase} byte run={runName} offset={offStr} pc={pc}"
            let uStack := match goal with | .value c _ => [c.f] | _ => []
            .next { st with
              next := it'.next
              stack := .specGoalTask SPEC_FUEL s1 goal pc site
                (fun s2 => some (.filledBytes env x b w lo eb useSpec (k + 1) (count - 1) s2 runName phase pc after)) uStack :: tail }
    | .rangePoints paramsR xR bR rgArgs paramsE xE bE vs eb s k count runName pc after =>
      if count == 0 then
        .next { st with stack := after () :: tail }
      else
        let idx := Lin.const (k : Int)
        let onePt : V (Option (SFact × Sym)) := do
          let (resR, s2) ← sevalAssume ctx ((xR, .lin idx) :: paramsR.zip rgArgs) s bR
          let bound : Nat := 256 ^ eb
          let (vR, s3) ← match resR with
            | .val (.lin r) => pure (r, s2)
            | .tail c _ =>
              let bv := Lin.var s2.nvars
              pure (bv, { s2 with
                nvars := s2.nvars + 1,
                facts := bv :: Lin.sub (Lin.const ((bound : Int) - 1)) bv :: s2.facts,
                spec := .value c bv :: .definedNat c (some bound) :: s2.spec })
            | _ => refuse "an `ensures`: written range element is no number"
          let (resE, s4) ← seval ctx ((xE, .lin idx) :: paramsE.zip vs) s3 bE
          match resE with
          | .val (.lin vE) => do
            entail s4.facts (Lin.sub vR vE)
            entail s4.facts (Lin.sub vE vR)
            pure none
          | .tail cE _ => pure (some (.value cE vR, s4))
          | _ => refuse "an `ensures`: list element is no number"
        match onePt it with
        | .error msg => .err msg
        | .ok (none, it') =>
          .next { st with next := it'.next,
                          stack := .rangePoints paramsR xR bR rgArgs paramsE xE bE vs eb s (k + 1) (count - 1) runName pc after :: tail }
        | .ok (some (goal, s4), it') =>
          let site := some s!"ensures-return byte run={runName} offset={k * eb} pc={pc}"
          let uStack := match goal with | .value c _ => [c.f] | _ => []
          .next { st with
            next := it'.next
            stack := .specGoalTask SPEC_FUEL s4 goal pc site
              (fun _ => some (.rangePoints paramsR xR bR rgArgs paramsE xE bE vs eb s (k + 1) (count - 1) runName pc after)) uStack :: tail }
    | .retSplit depth s pc inSplit =>
      let doBody : StepOut :=
        match each (symEnsureKnown ctx s) ctx.contract.ensuresW it with
        | .error msg => .err msg
        | .ok ((), it') =>
          .next { st with next := it'.next, stack := .retEnsures (symEnvAfter ctx.contract s) s ctx.contract.ensures pc inSplit :: tail }
      match depth with
      | 0 => doBody
      | fuel + 1 =>
        match it.line it.next with
        | some (.tag "split" _) =>
          let it1 := { it with next := it.next + 1 }
          match it1.line it1.next with
          | some (.know r) =>
            if r.coeff.length ≤ s.nvars then
              let it2 := { it1 with next := it1.next + 1 }
              .next { st with
                next := it2.next
                stack := .retSplit fuel { s with facts := r :: s.facts } pc true
                         :: .retSplit fuel { s with facts := Lin.sub (Lin.const (-1)) r :: s.facts } pc true
                         :: tail }
            else .err "split row references an unknown variable"
          | _ => .err "split expects a row (`k ...`)"
        | _ => doBody
    | .markSplit lo =>
      .next { st with lastSplit := some (lo, st.next), stack := tail }
    | .retMarks s =>
      let marksOk := if ctx.contract.arm64
        then s.q.regq.contains RSP && s.q.regq.contains LINK && (!ctx.contract.resultFollowsTrace || s.q.regq.contains 0)
        else s.q.regq.contains RSP && (!ctx.contract.resultFollowsTrace || s.q.regq.contains 0)
      if !marksOk then .err (retMarkRefusal ctx.contract.arm64 ctx.contract.resultFollowsTrace s.q.regq)
      else .next { st with stack := tail }
    | .retEnsures env s rem pc inSplit =>
      match rem with
      | [] => .next { st with stack := .afterRetEnsures s pc inSplit :: tail }
      | e :: more =>
        if !mutRunFor ctx e && symEnsureBytesW ctx s e then
          .next { st with stack := .retEnsures env s more pc inSplit :: tail }
        else
        match findOutNamed e.run ctx.contract.outs 0, e.value with
        | some (w, n), .call f _ =>
          if mutRun ctx w || !isEachDef ctx DEEP f then
            match symEnsure ctx env s e it with
            | .error msg => .err msg
            | .ok (s', it') =>
              .next { st with next := it'.next, stack := .retEnsures env s' more pc inSplit :: tail }
          else
            match resolveEachCall ctx "an `ensures`: no list made thing by thing" DEEP env s e.value it with
            | .error msg => .err msg
            | .ok ((f', vs, s1), it1) =>
              let matchedRange := match s1.range with
                | some rg => if rg.w == w && rg.f == f' then some rg else none
                | none => none
              match matchedRange with
              | some rg =>
                let preRange : V (Option (List (String × SVal) × String × SExpr × Nat × Nat × Sym) × Sym) := do
                  if vs != rg.args then refuse "an `ensures`: the list is of other things than the place said"
                  else match eachOfStrided ctx rg.f vs.length with
                    | none => refuse "an `ensures`: no list made thing by thing"
                    | some (params, x, b, hi, eb) =>
                      if eb != rg.elemBytes then refuse "an `ensures`: element width disagrees with the written range"
                      else do
                        let (_, s5) ← evalEnsureBounds ctx env s1 e (hi * eb)
                        let tailK :=
                          if eb != 1 || w != rg.w then 0
                          else if rg.fromStart then wroteTailCount w s5.wrote hi 64
                          else wroteHeadCount w s5.wrote hi 0 64
                        entail s5.facts (if rg.fromStart then Lin.sub rg.lo (Lin.const ((hi - tailK : Nat) : Int))
                                         else Lin.sub (Lin.const (tailK : Int)) rg.lo)
                        if w != rg.w then refuse "an `ensures`: another run than the place said"
                        else if tailK == 0 then pure (none, s5)
                        else pure (some (params.zip vs, x, b, (if rg.fromStart then hi - tailK else 0), tailK, s5), s5)
                match preRange it1 with
                | .error msg => .err msg
                | .ok ((none, s'), it') =>
                  .next { st with next := it'.next, stack := .retEnsures env s' more pc inSplit :: tail }
                | .ok ((some (fenv, x, b, start, tailK, s5), _), it') =>
                  .next { st with next := it'.next,
                                  stack := .filledBytes fenv x b w (Lin.const 0) 1 false start tailK s5 e.run "ensures-return" pc (fun s' => .retEnsures env s' more pc inSplit) :: tail }
              | none =>
                let useRangeEquiv := match s1.range with
                  | some rg => rg.w == w && rg.fromStart && s1.wrote.isEmpty
                  | none => false
                if useRangeEquiv then
                  let rg := s1.range.getD ⟨0, Lin.const 0, "", [], true, 1, []⟩
                  match eachOfStrided ctx f' vs.length, eachOfStrided ctx rg.f rg.args.length with
                  | some (paramsE, xE, bE, hiE, ebE), some (paramsR, xR, bR, hiR, ebR) =>
                    if hiE != hiR || ebE != ebR || ebR != rg.elemBytes || hiE * ebE > n then
                      .err "an `ensures`: list length or width disagrees with the written range"
                    else
                      let preEq : V Sym := do
                        checkRangeArgsNonneg s1 rg.args
                        let (_, s2) ← evalEnsureBounds ctx env s1 e (hiE * ebE)
                        entail s2.facts (Lin.sub rg.lo (Lin.const (hiE : Int)))
                        pure s2
                      match preEq it1 with
                      | .error msg => .err msg
                      | .ok (s2, it2) =>
                        if hiE == 0 then
                          .next { st with next := it2.next, stack := .retEnsures env s2 more pc inSplit :: tail }
                        else
                          match it2.line it2.next with
                          | some (.tag "each" _) =>
                            if hiE ≤ 32 then
                              .next { st with
                                next := it2.next + 1
                                stack := .rangePoints paramsR xR bR rg.args paramsE xE bE vs ebE s2 0 hiE e.run pc (fun () => .retEnsures env s2 more pc inSplit) :: tail }
                            else .err "each is only for ranges of at most 32 elements"
                          | _ =>
                            let idx := Lin.var s2.nvars
                            let s3 : Sym := { s2 with
                              nvars := s2.nvars + 1,
                              facts := idx :: Lin.sub (Lin.const ((hiE : Int) - 1)) idx :: s2.facts }
                            let onePt : V (Option (SFact × Sym)) := do
                              let (resR, s4) ← sevalAssume ctx ((xR, .lin idx) :: paramsR.zip rg.args) s3 bR
                              let bound : Nat := 256 ^ ebE
                              let (vR, s5) ← match resR with
                                | .val (.lin r) => pure (r, s4)
                                | .tail c _ =>
                                  let bv := Lin.var s4.nvars
                                  pure (bv, { s4 with
                                    nvars := s4.nvars + 1,
                                    facts := bv :: Lin.sub (Lin.const ((bound : Int) - 1)) bv :: s4.facts,
                                    spec := .value c bv :: .definedNat c (some bound) :: s4.spec })
                                | _ => refuse "an `ensures`: written range element is no number"
                              let (resE, s6) ← seval ctx ((xE, .lin idx) :: paramsE.zip vs) s5 bE
                              match resE with
                              | .val (.lin vE) => do
                                entail s6.facts (Lin.sub vR vE)
                                entail s6.facts (Lin.sub vE vR)
                                pure none
                              | .tail cE _ => pure (some (.value cE vR, s6))
                              | _ => refuse "an `ensures`: list element is no number"
                            match onePt it2 with
                            | .error msg => .err msg
                            | .ok (none, it3) =>
                              .next { st with next := it3.next, stack := .retEnsures env s2 more pc inSplit :: tail }
                            | .ok (some (goal, s6), it3) =>
                              let uStack := match goal with | .value c _ => [c.f] | _ => []
                              .next { st with
                                next := it3.next
                                stack := .specGoalTask SPEC_FUEL s6 goal pc (some s!"ensures-return run={e.run}")
                                  (fun _ => some (.retEnsures env s2 more pc inSplit)) uStack :: tail }
                  | _, _ => .err "an `ensures`: no list made thing by thing"
                else
                  let pre : V (List (String × SVal) × String × SExpr × Row × Nat × Nat × Sym) :=
                    match eachOfStrided ctx f' vs.length with
                    | none => refuse "an `ensures`: no list made thing by thing"
                    | some (params, x, b, hi, eb) => do
                      let (lo, s5) ← evalEnsureBounds ctx env s1 e (hi * eb)
                      if hi * eb > n then refuse "an `ensures`: list longer than the run"
                      else pure (params.zip vs, x, b, (if eb == 1 then lo else Lin.const 0), eb, hi, s5)
                  match pre it1 with
                  | .error msg => .err msg
                  | .ok ((fenv, x, b, lo, eb, hi, s5), it') =>
                    .next { st with next := it'.next,
                                    stack := .filledBytes fenv x b w lo eb (hasSeqHeld s5.spec) 0 hi s5 e.run "ensures-return" pc (fun s' => .retEnsures env s' more pc inSplit) :: tail }
        | _, _ =>
          match symEnsure ctx env s e it with
          | .error msg => .err msg
          | .ok (s', it') =>
            .next { st with next := it'.next, stack := .retEnsures env s' more pc inSplit :: tail }
    | .afterRetEnsures s pc inSplit =>
      let fin : V (Option (SFact × Sym)) := do
        symRetRange ctx s
        symOutBounds ctx s
        match ctx.contract.returns with
        | none => pure none
        | some e => do
          let (res, s1) ← seval ctx (symEnv ctx.contract) s e
          let rr := ctx.contract.retReg
          match res with
          | .val (.lin v) => do
            entail s1.facts (Lin.sub v (s1.reg rr))
            entail s1.facts (Lin.sub (s1.reg rr) v)
            pure none
          | .tail c _ => pure (some (.value c (s1.reg rr), s1))
          | _ => refuse "a function returns a number"
      let postTask : List StepTask :=
        if ctx.contract.postFacts.isEmpty then []
        else [.placeFacts { pc := pc, names := [], keep := [], facts := ctx.contract.postFacts, decreases := .num 0 }
                (retPostEnv ctx.contract s) s (ctx.contract.postFacts.map (·, ESTABLISH_SPLIT_DEPTH)) .checkDone]
      match fin it with
      | .error msg => .err msg
      | .ok (none, it') =>
        .next { st with next := it'.next, stack := postTask ++ tail }
      | .ok (some (goal, s1), it') =>
        let uStack := match goal with | .value c _ => [c.f] | _ => []
        let retBnd := if !inSplit && ctx.contract.ensures.isEmpty && ctx.contract.ensuresW.isEmpty && ctx.contract.postFacts.isEmpty
          then some (st.next, s.nvars) else none
        let afterRet : Sym → Option StepTask := fun _ => postTask.head?
        .next { st with
          next := it'.next
          stack := .specGoalTask SPEC_FUEL s1 goal pc (some "returns") afterRet uStack retBnd :: tail }
    | .finishPlace p s cont =>
      stepFinishPlace ctx st arr p s cont tail
    | .afterRange p s cont =>
      let kind := match cont with
        | .arriveJoin _ | .genJoin .. => "join place"
        | _ => "place"
      match mutShown ctx kind p (placeEnv ctx p s) s it with
      | .error msg => .err msg
      | .ok (s, it) =>
      match cont with
      | .arriveJoin _ => .next { st with next := it.next, stack := tail }
      | .checkDone => .next { st with next := it.next, stack := tail }
      | .genJoin fuel base seen jstack p' first =>
        match assumeAtHead ctx "join place" p' (first.general ctx.nreg p') it with
        | .error (msg, kind) => .err msg (some s!"join-entry {kind} pc={p'.pc}")
        | .ok (gs, it') =>
          let jq : SMarks := { regq := first.q.regq, fq := first.q.fq, frq := first.q.frq }
          let branchTasks := gs.map fun g =>
            StepTask.instr fuel false base seen (p'.pc :: jstack) { g with q := jq } p'.pc
          .next { st with
            next := it'.next
            stack := branchTasks ++ (.pushJoin p' first :: tail) }
      | .arriveLoop p' d =>
        let fin : V Unit := do
          let (d', s2) ← seval ctx (placeEnv ctx p' s) s p'.decreases
          match d' with
          | .val (.lin d') => entail s2.facts (Lin.sub (Lin.sub d d') (Lin.const 1))
          | _ => refuse "a place's number that decreases is no number"
        match fin it with
        | .error msg => .err msg
        | .ok ((), it') => .next { st with next := it'.next, stack := tail }
      | .genLoop fuel seen p' origNext =>
        let keptVec := keptVecOf p'.keepVec s.tab.arr.size s.vec
        let badVInit := p'.keepVec.filter fun r => !(keptVec.any fun kv => kv.1 == r)
        if let vr :: _ := badVInit then
          let vs := String.intercalate " " (badVInit.map toString)
          .err s!"at the place {p'.pc} vector register {vr} is not initialized\nall-unkept-vec {vs}"
        else
        -- Match generalize: dropping a slot also drops every tracked range
        -- it overlaps. The loop body may write a fresh range there.
        let first : Sym := { s with frame := s.frame.filter fun c => !p'.isDroppedFrame c.1,
                                    frameRuns := s.frameRuns.filter fun fr => !p'.isDroppedFrameRun fr,
                                    vec := keptVec }
        let g0 := first.general ctx.nreg p'
        match assumeAtHead ctx "place" p' g0 it with
        | .error (msg, kind) => .err msg (some s!"loop-entry {kind} pc={p'.pc}")
        | .ok (gs, rest) =>
          match evalGeneralDecreases ctx p' g0 gs rest with
          | .error msg => .err msg
          | .ok (gds, it') =>
            let q0 : SMarks := { regq := placeQuiet ctx p' origNext.q.regq, fq := placeQuietFrame ctx p' origNext.q.fq, frq := placeQuietFrq p' origNext.q.frq }
            let savedJdone := st.jdone
            let branchTasks := gds.flatMap fun (g, d) =>
              let g0' := { g with q := q0 }
              [StepTask.restoreJdone [], StepTask.instr fuel true g0' (⟨p', d, { first with q := q0 }⟩ :: seen) [] g0' p'.pc]
            .next { next := it'.next, jdone := [],
                    stack := branchTasks ++ (.restoreJdone savedJdone :: tail) }

/-- Nearest enclosing instruction PC on the driver stack (used for exact source-line reporting). -/
def nearestPc : List StepTask → Option Nat
  | [] => none
  | .instr _ _ _ _ _ _ pc :: _ => some pc
  | .afterClears _ _ _ _ _ _ pc _ :: _ => some pc
  | _ :: more => nearestPc more

/-- Number of linear facts (and nearest PC) in the active symbolic state of `st`. -/
def curFactsPc (st : DriverState) : Nat × Option Nat :=
  match st.stack with
  | .instr _ _ _ _ _ s pc :: _ => (s.facts.length, some pc)
  | .afterClears _ _ _ _ _ s pc _ :: _ => (s.facts.length, some pc)
  | .onward _ _ _ _ _ (s, .at pc) _ :: _ => (s.facts.length, some pc)
  | .onward _ _ _ _ _ (s, .returned) _ :: more => (s.facts.length, nearestPc more)
  | _ => (0, none)

/-- The question may come from an instruction or from a later check of
its effects. Carry the origin through every return and place task. -/
private def questionPc (direct : Option Nat) : List StepTask → Option Nat
  | .retSplit _ _ pc _ :: _ | .retEnsures _ _ _ pc _ :: _ | .afterRetEnsures _ pc _ :: _
  | .specGoalTask _ _ _ pc _ _ _ _ :: _
  | .rangePoints _ _ _ _ _ _ _ _ _ _ _ _ _ pc _ :: _
  | .filledBytes _ _ _ _ _ _ _ _ _ _ _ _ pc _ :: _ => some pc
  | .placeFacts p .. :: _ | .specFacts p .. :: _ | .specOne _ _ _ p .. :: _
  | .finishPlace p .. :: _ | .afterRange p .. :: _ => some p.pc
  | _ => direct

/-- Advance from the latest checkpoint as far as `.next` steps succeed, committing a checkpoint whenever
`next` strictly advances or 32 straight-line steps elapse while staying strictly below `arr.size`
(so every `items.line` read hit a present item and never observed end-of-proof).
If `maxFacts > 0` and a single straight-line path exceeds `maxFacts` linear facts, stop deterministically
and report both the observed count and the limit. -/
partial def advance (ctx : Ctx) (codeMap : Std.HashMap Nat Instr) (arr : Array Item) (ckpts : Array DriverState)
    (withPc : Bool := false) (maxFacts : Nat := 1600) : Except String Unit × Array DriverState :=
  let rec go (cur : DriverState) (cs : Array DriverState) (since : Nat) : Except String Unit × Array DriverState :=
    let (nf, mpc) := curFactsPc cur
    if maxFacts > 0 && nf > maxFacts then
      let pcPref := match mpc with | some pc => s!"at +{pc}\n" | none => ""
      (.error s!"{pcPref}refused: prover resource limit reached ({nf} > {maxFacts} linear facts at one program point)", cs)
    else
      match stepOnce ctx codeMap cur arr with
      | .done => (.ok (), cs)
      | .err msg _ =>
        let msg' :=
          if withPc && msg.startsWith "need entail\n" then
            match questionPc mpc cur.stack with
            | some pc => s!"{msg}at {pc}\n"
            | none => msg
          else if withPc && (msg.startsWith "need below\n" || msg.startsWith "need compare\n") then
            -- A scalar return with no earlier output obligations. The driver
            -- reaches this task only before any case at this return. Give
            -- the producer its item boundary and variables in scope there.
            match cur.stack with
            | .afterRetEnsures s _ false :: _ =>
              if ctx.contract.ensures.isEmpty && ctx.contract.ensuresW.isEmpty then
                s!"{msg}at-return {cur.next} {s.nvars}\n"
              else msg
            | .specGoalTask _ _ _ _ _ _ _ (some (rNext, rNvars)) :: _ =>
              s!"{msg}at-return {rNext} {rNvars}\n"
            | _ => msg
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
        (.error annotated, cs)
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
  for bound in ctx.contract.outBounds do
    let c := { ctx.contract with outBounds := [bound] }
    match symOutBounds { ctx with contract := c } s cursor with
    | .ok (_, more) => cursor := more
    | .error _ =>
      let (x, off, width, cap) := bound
      let recorded : Option Nat := do
        let r ← s.range
        let (name, _, _) ← ctx.contract.outs[r.w]?
        guard (name == x && r.elemBytes == width)
        r.bounds.lookup off
      let detail := match recorded with | some n => s!" recorded={n}" | none => ""
      return s!"returns field run={x} offset={off} width={width} cap={cap}{detail}"
  return "returns"

/-- Last change to an indexed frame range at each offset on this path.
Only diagnostic replay carries this information. Offsets are from entry SP. -/
private abbrev FrameNotes := List (Int × Nat × String)

private def frameChanges (ctx : Ctx) (before after : DriverState) (notes : FrameNotes) : FrameNotes :=
  let record (xs : FrameNotes) (off : Int) (pc : Nat) (why : String) :=
    (off, pc, why) :: xs.filter (fun e => e.1 != off)
  let lost (s t : Sym) (pc : Nat) (why : FrameRun → String) :=
    s.frameRuns.foldl (fun xs r => if t.frameRuns.contains r then xs else record xs r.off pc (why r)) notes
  match before.stack, after.stack with
  | .onward _ _ _ _ _ (s, _) _ :: _, .placeFacts p _ _ _ (.genJoin _ base _ _ _ first) :: _ =>
    lost s first p.pc fun r => if !frameRunScoped base.nvars r then "scope" else "join"
  | .afterRange p s (.genLoop ..) :: _, .instr _ _ _ _ _ t _ :: _ =>
    lost s t p.pc fun _ => "loop"
  | .afterClears _ _ _ _ _ s pc i :: _, .onward _ _ _ _ _ (t, .at _) _ :: _ =>
    match (callTarget i).bind (ctx.callees.lookup ·) with
    | none => if s.frameRuns.length == t.frameRuns.length then notes else lost s t pc fun _ => "instruction"
    | some c =>
      let cells := match c.ensures with
        | [e] => match e.value with
          | .call f _ => match findDef ctx.defs f with
            | some d => match eachOfStrided ctx f d.params.length with
              | none => "indirect"
              | some (_, _, .call .., _, _) => "cells"
              | some _ => "element"
            | none => "cells"
          | _ => "cells"
        | _ => "cells"
      c.outs.foldl (fun acc (_, r, n) =>
        match frameAt s r with
        | some off =>
          let indexed := t.frameRuns.any fun fr => fr.off == off && fr.byteLen == n
          record acc off pc (if indexed then "indexed" else cells)
        | none => acc) (lost s t pc fun _ => "instruction")
  | _, _ => notes

private def frameSite (ctx : Ctx) (s : Sym) (pc : Nat) (i : Instr) (notes : FrameNotes) : Option String := do
  let [.set _ (.call f args)] := i.effect | none
  let size ← memSize f
  let addr ← symWordAddr ctx i.bind s args
  let sp ← s.sp
  let rel := Lin.sub addr (s.reg RSP)
  guard (rel.coeff.getD RSP 0 == 0)
  let active := s.frameRuns.map fun r => s!"{r.off - sp}:{r.byteLen}:{r.elemBytes}"
  let events := notes.map fun (off, atPc, why) => s!"{off - sp}:{atPc}:{why}"
  return s!"instruction read pc={pc} width={size} active={String.intercalate "," active} events={String.intercalate "," events} addr={showRowSparse rel}"

/-- Exact obligation from diagnostic replay, not part of the certificate. -/
def describeTask (ctx : Ctx) (it : Items) (notes : FrameNotes) (msg : String) : StepTask → Option String
  | .placeFacts p _ _ rem cont =>
    some s!"{contPhase cont} maintains idx={p.facts.length - rem.length} pc={p.pc}"
  | .specFacts p _ _ _ remExprs cont =>
    some s!"{contPhase cont} maintains idx={p.facts.length - remExprs.length - 1} pc={p.pc}"
  | .specOne _ _ _ p _ _ remExprs cont uStack =>
    let suf := if uStack.isEmpty then "" else s!" unfold={String.intercalate "->" uStack}"
    some s!"{contPhase cont} maintains idx={p.facts.length - remExprs.length - 1} pc={p.pc}{suf}"
  | .finishPlace p _ cont =>
    let kind :=
      if (msg.splitOn "vector registers").length > 1 then "lanes"
      else if (msg.splitOn "cell of the frame").length > 1 then "cells"
      else if (msg.splitOn "stack slot is not initialized").length > 1 then "frame-init"
      else "writes"
    some s!"{contPhase cont} {kind} pc={p.pc}"
  | .filledBytes _ _ _ _ lo eb _ k _ _ runName phase pc _ =>
    let here := Lin.add lo (Lin.const (k : Int))
    let offStr := if here.coeff.all (· == 0) then toString (here.constant * (eb : Int)) else "symbolic"
    some s!"{phase} byte run={runName} offset={offStr} pc={pc}"
  | .afterRange _ _ (.arriveLoop p' _) =>
    some s!"loop-back-edge decreases pc={p'.pc}"
  | .afterRange _ _ (.genLoop _ _ p' _) =>
    let kind :=
      if (msg.splitOn "vector register").length > 1 then "vec-init"
      else "decreases"
    some s!"loop-entry {kind} pc={p'.pc}"
  | .specGoalTask _ _ _ _ site _ uStack _ =>
    let suf := if uStack.isEmpty then "" else s!" (while unfolding {String.intercalate " -> " uStack})"
    site.map fun s => s!"{s}{suf}"
  | .rangePoints _ _ _ _ _ _ _ _ eb _ k _ runName pc _ =>
    some s!"ensures-return byte run={runName} offset={k * eb} pc={pc}"
  | .retEnsures _ _ (e :: _) _ _ =>
    some s!"ensures-return run={e.run}"
  | .afterRetEnsures s _ _ => some (returnSite ctx s it)
  | .afterClears _ _ _ _ _ s pc i =>
    -- Context, not an inference about which rule requested a proof.
    if msg.contains "frame" || msg.startsWith "need entail" then
      if let some desc := frameSite ctx s pc i notes then some desc
      else match s.range with
        | some rg =>
          if msg.startsWith "need entail" then
            let kind := if rg.fromStart then "prefix" else "suffix"
            let boundary := Lin.scale (rg.elemBytes : Int) rg.lo
            some s!"instruction {kind} pc={pc} run={rg.w} boundary={showRowSparse boundary}"
          else none
        | none => none
    else none
  | _ => none

/-- Replay a failed proof once via `stepOnce` to capture the exact failing message and top `StepTask`
(used only by `odeprove --locate`; never relied on by `odeverify`). -/
partial def locateStep (ctx : Ctx) (codeMap : Std.HashMap Nat Instr) (arr : Array Item) :
    Option (String × Option String) :=
  let s0 := entrySym ctx
  let rec go (cur : DriverState) (notes : FrameNotes) (forks : List (Nat × FrameNotes)) : Option (String × Option String) :=
    match stepOnce ctx codeMap cur arr with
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
  go { next := 0, jdone := [], stack := [.instr PATH true s0 [] [] s0 0, .checkFinished] } [] []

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
              ctx with
              code := f.code, contract := f.contract, places := f.places, checks := f.checks,
              callees := callees, selfName := selfName, piece := f.piece, features := f.features,
              advice := {}
            }
            match verdict fctx f.proof with
            | some why => s!"{why}\nin {f.name}"
            | none => checkTail more ((f.name, f.contract) :: done)
      checkTail afterFns doneAfter

/-- Locate both arms of a direct return in one walk. At depth zero the
next split belongs to a sibling, even if this leaf consumes no items.
This is advice only; stepOnce separately checks the whole return. -/
private def caseSpans (ctx : Ctx) (pc fuel : Nat) (s : Sym) (it : Items) :
    Except String (Array String × Items) :=
  match fuel, it.line it.next with
  | n + 1, some (.tag "split" _) => do
    let first := it.next
    let some (.know r) := it.line (first+1) | throw "missing split row"
    let (a, mid) ← caseSpans ctx pc n { s with facts := r :: s.facts } { it with next := first+2 }
    let (b, stop) ← caseSpans ctx pc n { s with facts := negation r :: s.facts } mid
    let x := Lin.scale (-1) r
    let bit := x.constant == 0 && (varIdx x.coeff 0).isSome && plain s.facts x &&
      plain s.facts (Lin.sub (Lin.const 1) x)
    let pos := plain s.facts r
    let neg := plain s.facts (negation r)
    let here := s!"case {pc} {first} {mid.next} {stop.next} {bit} {pos} {neg} {showRowSparse r}"
    return (#[here] ++ a ++ b, stop)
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
        if s.nvars < r.coeff.length && r.coeff.length ≤ t.nvars && among t.facts r then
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
    if among s0.facts r then some s!"entry {k} {showRowSparse r}" else none
  let codeMap := ctx.code.foldl (fun m (pc, i) => m.insert pc i) ({} : Std.HashMap Nat Instr)
  let rec go (cur : DriverState) (sites : List String) (splitEnds : List Nat) (out : Array String) : Except String (Array String) := do
    match stepOnce ctx codeMap cur arr with
    | .done => return out
    | .err msg _ => throw msg
    | .next nxt =>
      let mut lines := out
      let mut ends := splitEnds
      if let .afterClears _ _ _ _ _ s pc i :: _ := cur.stack then
        match shape i.effect with
        | .ret | .retLink _ =>
          if let some (.tag "split" _) := arr[cur.next]? then
            let (cases, stop) ← caseSpans ctx pc RETURN_DEPTH s (itemsAt arr cur.next)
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
  go { next := 0, jdone := [], stack := [.instr PATH true s0 [] [] s0 0, .checkFinished] }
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
      if onlyOpt.isNone || onlyOpt == some f.name then
        let baseCtx : Ctx := { code := f.code, contract := f.contract, defs := job.defs, places := f.places, checks := f.checks, callees := callees,
                               selfName := selfName, pieces := job.pieces, piece := f.piece, features := f.features }
        let ctx : Ctx := { baseCtx with advice := {
          specMeta := specMetaAtStop baseCtx, needMeta := varOrigins baseCtx, heldMeta := heldMetaFor baseCtx,
          inputMeta := inputMetaFor baseCtx } }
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
          let codeMap : Std.HashMap Nat Instr := ctx.code.foldl (fun m (pc, i) => m.insert pc i) {}
          let stepRes := locateStep ctx codeMap f.proof.toArray
          let why' :=
            match stepRes with
            | some (w2, _) =>
              if (why.splitOn "a byte of the run is not known written").length > 1
                 || (why.splitOn "where the written places begin is not known").length > 1
                 || (why.splitOn "what is written does not reach").length > 1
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
                           selfName := selfName, pieces := job.pieces, piece := f.piece, features := f.features }
        if f.name == name then
          if let some why := passIssue ctx then
            say s!"{why}\nin {name}\n.end\n"; return 0
          targetCtx := some { ctx with advice := adviceFor ctx }
          targetFn := some f
          foundTarget := true
        else
          if !onlyTarget then
            match verdict ctx f.proof with
            | some why => say s!"{why}\nin {f.name}\n.end\n"; return 0
            | none => pure ()
          done := (f.name, f.contract) :: done

    let some ctx := targetCtx | return 2
    let some tf := targetFn | return 2
    let codeMap : Std.HashMap Nat Instr := ctx.code.foldl (fun m (pc, i) => m.insert pc i) {}
    let doneAfter := (tf.name, tf.contract) :: done

    let s0 := entrySym ctx
    let initState : DriverState := { next := 0, jdone := [], stack := [.instr PATH true s0 [] [] s0 0, .checkFinished] }
    let mut items : Array Item := tf.proof.toArray
    let mut curRowDict : Array Row := job.rowDict
    let mut ckpts : Array DriverState := #[initState]
    let mut batches : Array (Nat × Nat × Nat) := #[]

    let maxFacts : Nat ← do
      match (← IO.getEnv "ODE_PROVE_MAX_FACTS") with
      | some s => pure (s.trimAscii.toString.toNat?.getD 1600)
      | none => pure 1600

    let evalCurrent (curItems : Array Item) (curCkpts : Array DriverState) : (String × Bool × Array DriverState) :=
      let (res, ckpts') := advance ctx codeMap curItems curCkpts withPc maxFacts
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
