import Arithmetic
import ExecRead
/-!
# Deterministic Symbolic Verifier for Static Linux Executables (`_start`)

Verifies an executable entry function `p` against an `ExecSpec` (parsed directly from Carol's
canonical `.ocl` bytes by `ExecRead`) and already-verified pure callees (`Meets` via `verdictAll`).

All arithmetic obligations and unreachable-branch proofs use `Arithmetic.refutes` (zero search).
Soundness (`SoundExec.lean`) proves `verifyExec ... = .ok () → MeetsExec world pieces spec defs p`.
-/
namespace Ode

open Arithmetic

namespace ExecVerify

/-! ## Linear Rows over Symbolic State Variables (`var 0 = sp0`, `var 1 = stdinLen`) -/

def rowConst (k : Int) : Row := ⟨[], k⟩
def rowVar (j : Nat) : Row := ⟨List.replicate j 0 ++ [1], 0⟩
def rowAdd (a b : Row) : Row := combine 1 a 1 b
def rowSub (a b : Row) : Row := combine 1 a (-1) b
def rowNeg (a : Row) : Row := ⟨scale (-1) a.coeff, -a.constant⟩
def rowNegStrict (a : Row) : Row := ⟨scale (-1) a.coeff, -a.constant - 1⟩
def rowEval (ρ : Nat → Int) (r : Row) : Int := dot r.coeff ρ + r.constant
def rowBounded (n : Nat) (r : Row) : Bool := decide (r.coeff.length ≤ n)

def rowSame (a b : Row) : Bool := allZero (rowSub a b).coeff && (rowSub a b).constant == 0

def rowAsConst (r : Row) : Option Int :=
  if allZero r.coeff then some r.constant else none

/-- Extract constant offset `off` if `r` equals `sp0 + off` (`var 0 + off`). -/
def rowSpOff (r : Row) : Option Int :=
  rowAsConst (rowSub r (rowVar 0))

/-- Extract `rel` if `r = sp0 + rel` where `rel` does not depend on `sp0` (coefficient 0 is zero). -/
def rowSpBase (r : Row) : Option Row :=
  let d := rowSub r (rowVar 0)
  match d.coeff with
  | [] => some d
  | c :: _ => if c == 0 then some d else none

/-! ## Proof Certificates & Symbolic State -/

inductive EFlag where
  | unknown
  | eq (a b : Row)
  | below (a b : Row)
  deriving Repr, BEq, Inhabited

inductive FrameSpan where
  | stdinSlice (off : Int) (start len : Row)
  | specBytes (off : Int) (size : Nat) (expr : SExpr)
  deriving Repr, BEq, Inhabited

def FrameSpan.bounded (n : Nat) : FrameSpan → Bool
  | .stdinSlice _ st ln => rowBounded n st && rowBounded n ln
  | .specBytes _ _ _ => true

structure ExecPlace where
  pc        : Nat
  keep      : List Nat
  loopVars  : List (Nat × Nat)
  nvars     : Nat
  facts     : List Row
  spOff     : Int
  failed    : Bool
  stdinPos  : Row
  stdinEof  : Bool
  stdoutRun : Option (SExpr × Nat × Row)
  spans     : List FrameSpan
  decreases : Row
  deriving Repr, Inhabited

inductive EItem where
  | refute (starts : List Row) (steps : List Step)
  | live
  | dead (starts : List Row) (steps : List Step)
  deriving Repr, Inhabited

structure ExecProof where
  places : List ExecPlace
  items  : Array EItem
  deriving Repr, Inhabited

structure ESym where
  reg       : List (Nat × Row)
  nvars     : Nat
  facts     : List Row
  zf        : EFlag := .unknown
  cf        : EFlag := .unknown
  spOff     : Int := 0
  failed    : Bool := false
  stdinPos  : Row := rowConst 0
  stdinEof  : Bool := false
  stdoutRun : Option (SExpr × Nat × Row) := none
  spans     : List FrameSpan := []
  deriving Repr, Inhabited

def ESym.getReg (s : ESym) (r : Nat) : Option Row := s.reg.lookup r

def ESym.setReg (s : ESym) (r : Nat) (v : Row) : ESym :=
  { s with reg := (r, v) :: s.reg.filter (fun p => p.1 != r) }

def ESym.clearReg (s : ESym) (r : Nat) : ESym :=
  { s with reg := s.reg.filter (fun p => p.1 != r) }

def ESym.addFact (s : ESym) (r : Row) : ESym :=
  { s with facts := r :: s.facts }

/-! ## Deterministic Proof-Stream Monad `EV` -/

abbrev EV (α : Type) := Array EItem → Nat → Except String (α × Nat)

def evPure (a : α) : EV α := fun _ idx => .ok (a, idx)
def evErr (msg : String) : EV α := fun _ _ => .error msg

def evBind (m : EV α) (f : α → EV β) : EV β := fun arr idx =>
  match m arr idx with
  | .error e => .error e
  | .ok (a, idx') => f a arr idx'

instance : Monad EV where
  pure := evPure
  bind := evBind

def popItem : EV EItem := fun arr idx =>
  match arr[idx]? with
  | some it => .ok (it, idx + 1)
  | none => .error "exec-verify: proof stream ended early"

/-- Prove `goal` (`0 ≤ rowEval ρ goal`) from `facts`: trivial if constant `≥ 0` or equal to a fact,
otherwise consume one `.refute` item and check `Arithmetic.refutes (rowNegStrict goal :: facts)`. -/
def entail (facts : List Row) (goal : Row) : EV Unit :=
  if allZero goal.coeff && decide (0 ≤ goal.constant) then pure ()
  else if facts.any (fun f => rowSame f goal) then pure ()
  else do
    match ← popItem with
    | .refute starts steps =>
      if refutes (rowNegStrict goal :: facts) starts steps then pure ()
      else evErr s!"exec-verify: arithmetic refutation failed for {repr goal}"
    | _ => evErr "exec-verify: expected arithmetic `refute` item"

def entailEq (facts : List Row) (a b : Row) : EV Unit := do
  entail facts (rowSub a b)
  entail facts (rowSub b a)

/-! ## Pure Instruction Stepping in `_start` -/

def evalNum (bind : Bind) (e : Expr) : Option Nat :=
  match e with
  | .number n => if n < M64 then some n else none
  | .name n =>
    if isNumberLetter n then
      match bind.lookup n with
      | some t => (readInt t).map fun k => (k % (M64 : Int)).toNat
      | none => none
    else none
  | _ => none

/-- Compute exact non-wrapping value of an `Expr`, proving `[0, M64)` via `entail` where needed. -/
def stepValue (bind : Bind) (s : ESym) : Expr → EV (Option Row × EFlag)
  | .number n =>
    if n < M64 then pure (some (rowConst n), .unknown)
    else evErr "exec-verify: immediate outside 64-bit range"
  | .name n =>
    if n == "unknown" then evErr "exec-verify: nested `unknown` expression"
    else if isNumberLetter n then
      match bind.lookup n with
      | some t =>
        match readInt t with
        | some k => pure (some (rowConst (k % (M64 : Int))), .unknown)
        | none => evErr s!"exec-verify: bad number binding `{t}`"
      | none => evErr s!"exec-verify: missing number binding `{n}`"
    else
      match regOf bind n with
      | some r => pure (s.getReg r, .unknown)
      | none => evErr s!"exec-verify: unknown name `{n}`"
  | .call f args =>
    if f == "low32" then
      match args with
      | [a] => do
        match ← stepValue bind s a with
        | (some r, _) =>
          entail s.facts r
          entail s.facts (rowSub (rowConst (2 ^ 32 - 1 : Int)) r)
          pure (some r, .unknown)
        | (none, _) => pure (none, .unknown)
      | _ => evErr "exec-verify: bad `low32` arity"
    else if f == "add64" then
      match args with
      | [a, b] => do
        match ← stepValue bind s a, ← stepValue bind s b with
        | (some ra, _), (some rb, _) =>
          let res := rowAdd ra rb
          entail s.facts res
          entail s.facts (rowSub (rowConst (M64 - 1 : Int)) res)
          pure (some res, .unknown)
        | _, _ => pure (none, .unknown)
      | _ => evErr "exec-verify: bad `add64` arity"
    else if f == "sub64" then
      match args with
      | [a, b] => do
        match ← stepValue bind s a, ← stepValue bind s b with
        | (some ra, _), (some rb, _) =>
          let res := rowSub ra rb
          entail s.facts res
          entail s.facts (rowSub (rowConst (M64 - 1 : Int)) res)
          pure (some res, .unknown)
        | _, _ => pure (none, .unknown)
      | _ => evErr "exec-verify: bad `sub64` arity"
    else if f == "at" then
      match args with
      | [b, n] => do
        match ← stepValue bind s b, evalNum bind n with
        | (some rb, _), some k =>
          let disp : Int := if k < 2 ^ 63 then (k : Int) else (k : Int) - (M64 : Int)
          let res := rowAdd rb (rowConst disp)
          entail s.facts res
          entail s.facts (rowSub (rowConst (M64 - 1 : Int)) res)
          pure (some res, .unknown)
        | (none, _), some _ => pure (none, .unknown)
        | _, none => evErr "exec-verify: invalid `at` displacement"
      | _ => evErr "exec-verify: bad `at` arity"
    else if f == "equal" then
      match args with
      | [a, b] => do
        match ← stepValue bind s a, ← stepValue bind s b with
        | (some ra, _), (some rb, _) => pure (none, .eq ra rb)
        | _, _ => pure (none, .unknown)
      | _ => evErr "exec-verify: bad `equal` arity"
    else if f == "below" then
      match args with
      | [a, b] => do
        match ← stepValue bind s a, ← stepValue bind s b with
        | (some ra, _), (some rb, _) => pure (none, .below ra rb)
        | _, _ => pure (none, .unknown)
      | _ => evErr "exec-verify: bad `below` arity"
    else evErr s!"exec-verify: unsupported call `{f}` in `_start`"
  | .lane _ _ => evErr "exec-verify: vector lane unsupported in `_start`"

def stepValueOrUnk (bind : Bind) (s : ESym) (v : Expr) : EV (Option Row × EFlag) :=
  if isUnknown v then pure (none, .unknown) else stepValue bind s v

/-- Step one pure statement inside `_start`. -/
def stepStmt (spec : ExecSpec) (bind : Bind) (s : ESym) : Stmt → EV ESym
  | .nothing => pure s
  | .set (.name dst) v => do
    let (vr, vf) ← stepValueOrUnk bind s v
    if dst == "zf" then pure { s with zf := vf }
    else if dst == "cf" then pure { s with cf := vf }
    else
      match regOf bind dst with
      | some r =>
        if r == RSP then
          match vr with
          | some row =>
            match rowSpOff row with
            | some off =>
              if -(spec.stack : Int) ≤ off && off ≤ 0 then
                pure { (s.setReg RSP row) with spOff := off }
              else evErr s!"exec-verify: stack pointer offset {off} outside [-{spec.stack}, 0]"
            | none => evErr "exec-verify: stack pointer must remain at a constant offset from entry sp"
          | none => evErr "exec-verify: stack pointer set to unknown value"
        else
          match vr with
          | some row => pure (s.setReg r row)
          | none => pure (s.clearReg r)
      | none => evErr s!"exec-verify: unknown destination register `{dst}`"
  | st => evErr s!"exec-verify: unsupported statement `{repr st}` in `_start`"

def stepStmts (spec : ExecSpec) (bind : Bind) (s : ESym) : List Stmt → EV ESym
  | [] => pure s
  | st :: more => do
    let s' ← stepStmt spec bind s st
    stepStmts spec bind s' more

/-! ## Conditional Jump Branch Splitting -/

/-- Return `(takenCases, fallthroughCases)`, each a list of linear conjunct lists whose disjunction
covers that outcome of `(flag, want)`. For `zf = false` (`a ≠ b`), splits cleanly into `[a < b]`
and `[a > b]`. -/
def condCases (s : ESym) (flag : String) (want : Bool) : Option (List (List Row) × List (List Row)) :=
  let base : Option (List (List Row) × List (List Row)) :=
    if flag == "zf" then
      match s.zf with
      | .eq a b =>
        some ([[rowSub a b, rowSub b a]],
              [[rowSub (rowSub b a) (rowConst 1)], [rowSub (rowSub a b) (rowConst 1)]])
      | _ => none
    else if flag == "cf" then
      match s.cf with
      | .below a b =>
        some ([[rowSub (rowSub b a) (rowConst 1)]], [[rowSub a b]])
      | _ => none
    else if flag == "hi" then
      match s.zf, s.cf with
      | .eq a b, .below a' b' =>
        if rowSame a a' && rowSame b b' then
          some ([[rowSub (rowSub a b) (rowConst 1)]], [[rowSub b a]])
        else none
      | _, _ => none
    else none
  base.map fun (t, f) => if want then (t, f) else (f, t)

def jumpTarget (bind : Bind) : Expr → Option Nat
  | .number n => if n < M64 then some n else none
  | .name n =>
    if isNumberLetter n then
      match bind.lookup n with
      | some t => (readInt t).bind fun k => if 0 ≤ k && k < (M64 : Int) then some k.toNat else none
      | none => none
    else none
  | _ => none

/-! ## Simple Substitution into Callee Postconditions -/

mutual
  def substSimple (sub : List (String × SExpr)) : SExpr → Option SExpr
    | .num k => some (.num k)
    | .name x => sub.lookup x
    | .call f args => (substSimpleArgs sub args).map (.call f)
    | _ => none
  def substSimpleArgs (sub : List (String × SExpr)) : SExpr → Option SExpr
    | .nil => some .nil
    | .cons a rest =>
      match substSimple sub a, substSimpleArgs sub rest with
      | some a', some rest' => some (.cons a' rest')
      | _, _ => none
    | _ => none
end

/-! ## Frame Span Overlap & Updates -/

def spanAbove (lo : Int) : FrameSpan → Bool
  | .specBytes off _ _ => lo ≤ off
  | .stdinSlice off _ _ => lo ≤ off

def spanOverlapsConst (lo hi : Int) : FrameSpan → Bool
  | .specBytes off sz _ => !(off + (sz : Int) ≤ lo || hi ≤ off)
  | .stdinSlice _ _ _ => true

def dropOverlappingConst (spOff lo hi : Int) (spans : List FrameSpan) : List FrameSpan :=
  spans.filter fun sp => spanAbove spOff sp && !spanOverlapsConst lo hi sp

/-! ## Pure Function Call Verification (`RunsExec.callMeets`) -/

def checkOutVsOuts (o1 : Int) (n1 : Nat) : List (Int × Nat) → EV Unit
  | [] => pure ()
  | (o2, n2) :: rest =>
    if o1 + (n1 : Int) ≤ o2 || o2 + (n2 : Int) ≤ o1 then checkOutVsOuts o1 n1 rest
    else evErr "exec-verify: callee output buffers overlap"

def checkOutsPairwise : List (Int × Nat) → EV Unit
  | [] => pure ()
  | (o1, n1) :: rest => do
    checkOutVsOuts o1 n1 rest
    checkOutsPairwise rest

def checkOutVsReads (facts : List Row) (oo : Int) (on : Nat) : List (Int × Row) → EV Unit
  | [] => pure ()
  | (ro, rlen) :: rest => do
    if oo + (on : Int) ≤ ro then pure ()
    else entail facts (rowSub (rowConst (oo - ro)) rlen)
    checkOutVsReads facts oo on rest

def checkOutsVsReads (facts : List Row) (reads : List (Int × Row)) : List (Int × Nat) → EV Unit
  | [] => pure ()
  | (oo, on) :: rest => do
    checkOutVsReads facts oo on reads
    checkOutsVsReads facts reads rest

def checkBoundsFor (facts : List Row) (x : String) (rv : Row) : List (String × Nat) → EV Unit
  | [] => pure ()
  | (bx, bd) :: rest => do
    if bx == x then entail facts (rowSub (rowConst ((bd : Int) - 1)) rv)
    checkBoundsFor facts x rv rest

def allDistinctStr : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinctStr xs

def checkPairDisjoint (facts : List Row) (o1 : Int) (l1 : Row) (o2 : Int) (l2 : Row) : EV Unit :=
  if o1 ≤ o2 then entail facts (rowSub (rowConst (o2 - o1)) l1)
  else entail facts (rowSub (rowConst (o1 - o2)) l2)

def checkDeclaredDisjoint (facts : List Row) (spans : List (String × Int × Row)) : List (String × String × Nat) → EV Unit
  | [] => pure ()
  | (x, y, L) :: rest =>
    if L != 1 then evErr "exec-verify: callee `disjoint` granularity other than 1 not supported"
    else
      match spans.lookup x, spans.lookup y with
      | some (ox, lx), some (oy, ly) => do
        checkPairDisjoint facts ox lx oy ly
        checkDeclaredDisjoint facts spans rest
      | _, _ => evErr s!"exec-verify: callee `disjoint` references unknown buffer `{x}` or `{y}`"

def matchStdinSlice (s : ESym) (off : Int) (lrow : Row) : Bool :=
  s.spans.any fun
    | .stdinSlice so st sl => so == off && rowSame st (rowConst 0) && rowSame sl lrow
    | _ => false

def matchSpecBytes (s : ESym) (off : Int) (n : Nat) : Option SExpr :=
  s.spans.findSome? fun
    | .specBytes so sz ex => if so == off && sz == n then some ex else none
    | _ => none

def checkCallArgs (s : ESym) (c : Contract) :
    List (String × Kind) → List Nat →
    List (String × SExpr) → List (String × SExpr) →
    List (String × Int × Nat) → List (Int × Row) → List (String × Int × Row) →
    EV (List (String × SExpr) × List (String × SExpr) × List (String × Int × Nat) × List (Int × Row) × List (String × Int × Row))
  | [], _, sub, subW, outs, reads, allB => pure (sub, subW, outs, reads, allB)
  | (x, .out n) :: more, r :: regs, sub, subW, outs, reads, allB =>
    match s.getReg r with
    | some rv =>
      match rowSpOff rv with
      | some off =>
        if s.spOff ≤ off && off + (n : Int) ≤ 0 then
          checkCallArgs s c more regs sub subW ((x, off, n) :: outs) reads ((x, off, rowConst n) :: allB)
        else evErr s!"exec-verify: callee `&out` arg `{x}` outside active stack frame"
      | none => evErr s!"exec-verify: callee `&out` arg `{x}` not at constant stack offset"
    | none => evErr s!"exec-verify: callee `&out` arg `{x}` register unknown"
  | (x, .bytes lenNm) :: more, r :: regs, sub, subW, outs, reads, allB =>
    match s.getReg r, c.regOf lenNm with
    | some rv, some lr =>
      match rowSpOff rv, s.getReg lr with
      | some off, some lrow =>
        if !(s.spOff ≤ off) then evErr s!"exec-verify: callee slice `{x}` below active sp"
        else do
          entail s.facts lrow
          entail s.facts (rowSub (rowConst (-off)) lrow)
          if !matchStdinSlice s off lrow then evErr s!"exec-verify: callee slice `{x}` has no matching stdinSlice span"
          else do
            entailEq s.facts lrow (rowVar 1)
            checkCallArgs s c more regs ((x, .name "stdin") :: sub) ((x, .name "stdin") :: subW)
              outs ((off, lrow) :: reads) ((x, off, lrow) :: allB)
      | _, _ => evErr s!"exec-verify: callee slice `{x}` address/length unknown"
    | _, _ => evErr s!"exec-verify: callee slice `{x}` register unknown"
  | (x, .bytesConst n) :: more, r :: regs, sub, subW, outs, reads, allB =>
    match s.getReg r with
    | some rv =>
      match rowSpOff rv with
      | some off =>
        if !(s.spOff ≤ off && off + (n : Int) ≤ 0) then
          evErr s!"exec-verify: callee fixed arg `{x}` outside active stack frame"
        else
          match matchSpecBytes s off n with
          | some ex => checkCallArgs s c more regs ((x, ex) :: sub) ((x, ex) :: subW) outs ((off, rowConst n) :: reads) ((x, off, rowConst n) :: allB)
          | none => evErr s!"exec-verify: callee fixed arg `{x}` has no matching specBytes span"
      | none => evErr s!"exec-verify: callee fixed arg `{x}` not at constant stack offset"
    | none => evErr s!"exec-verify: callee fixed arg `{x}` register unknown"
  | (x, .fixed n) :: more, r :: regs, sub, subW, outs, reads, allB =>
    match s.getReg r with
    | some rv =>
      match rowSpOff rv with
      | some off =>
        if !(s.spOff ≤ off && off + (n : Int) ≤ 0) then
          evErr s!"exec-verify: callee fixed arg `{x}` outside active stack frame"
        else
          match matchSpecBytes s off n with
          | some ex => checkCallArgs s c more regs sub ((x, ex) :: subW) outs ((off, rowConst n) :: reads) ((x, off, rowConst n) :: allB)
          | none => evErr s!"exec-verify: callee fixed arg `{x}` has no matching specBytes span"
      | none => evErr s!"exec-verify: callee fixed arg `{x}` not at constant stack offset"
    | none => evErr s!"exec-verify: callee fixed arg `{x}` register unknown"
  | (x, .number) :: more, r :: regs, sub, subW, outs, reads, allB =>
    match s.getReg r with
    | some rv => do
      entail s.facts rv
      entail s.facts (rowSub (rowConst (M64 - 1 : Int)) rv)
      checkBoundsFor s.facts x rv c.bounds
      checkCallArgs s c more regs sub subW outs reads allB
    | none => evErr s!"exec-verify: callee number arg `{x}` register unknown"
  | _, _, _, _, _, _, _ => evErr "exec-verify: unsupported callee parameter kind or arity mismatch"

def computeCallSpans (s : ESym) (c : Contract) (sub subW : List (String × SExpr))
    (outs : List (String × Int × Nat)) : EV (List FrameSpan) :=
  match outs, c.ensures, c.ensuresW with
  | [(outNm, outOff, outSz)], [e], [] =>
    if e.run == outNm && e.lo == .num 0 && e.hi == .num (outSz : Int) then
      match substSimple sub e.value with
      | some ex' =>
        let kept := dropOverlappingConst s.spOff outOff (outOff + outSz) s.spans
        pure (.specBytes outOff outSz ex' :: kept)
      | none => evErr "exec-verify: cannot substitute callee `ensures` expression"
    else evErr "exec-verify: callee `ensures` does not cover full output buffer"
  | [(outNm, outOff, outSz)], [], [ew] =>
    if ew.run == outNm && ew.part.isNone then
      match substSimple subW ew.value with
      | some ex' =>
        let kept := dropOverlappingConst s.spOff outOff (outOff + outSz) s.spans
        pure (.specBytes outOff outSz ex' :: kept)
      | none => evErr "exec-verify: cannot substitute callee `ensuresW` expression"
    else evErr "exec-verify: callee `ensuresW` must cover whole output buffer"
  | _, _, _ => evErr "exec-verify: callee must have exactly one `&out` buffer and one matching `ensures`/`ensuresW`"

def checkCallAligns (s : ESym) (c : Contract) : Bool :=
  c.aligns.all fun (x, al) =>
    al > 0 && 16 % al == 0 &&
    match c.regOf x with
    | none => true
    | some r =>
      match s.getReg r with
      | some rv =>
        match rowSpOff rv with
        | some off => off % (al : Int) == 0
        | none => false
      | none => false

def callClausesOk (c : Contract) : Bool :=
  c.needsIf.isEmpty && c.lanes.isEmpty && c.valArrays.isEmpty && c.mbounds.isEmpty &&
  c.regBounds.isEmpty && c.preLines.isEmpty && c.atLeast.isEmpty &&
  c.stackBits.isNone && c.inouts.isEmpty && allDistinctStr (c.args.map Prod.fst) &&
  (c.bounds.all fun (x, _) => c.args.any fun (y, k) => y == x && match k with | .number => true | _ => false) &&
  (match c.result with | none => true | some rn => !c.args.any (fun (x, _) => x == rn))

def stepCall (features : List (String × List String)) (spec : ExecSpec) (s : ESym) (i : Instr)
    (c : Contract) : EV ESym :=
  if c.arm64 != spec.arm64 then evErr "exec-verify: callee architecture mismatch"
  else if callLink i != (if spec.arm64 then some LINK else none) then evErr "exec-verify: call instruction ABI mismatch"
  else if !(c.needs.all fun w => spec.needs.any fun h => featureCovers features h w) then
    evErr "exec-verify: callee requires CPU feature not declared in executable `needs(...)`"
  else if !callClausesOk c then
    evErr "exec-verify: callee uses contract clause not yet supported in `_start` call"
  else if !checkCallAligns s c then
    evErr "exec-verify: callee alignment requirement not met by stack offset"
  else if c.argRegs.contains RSP || (spec.arm64 && c.argRegs.contains LINK) then
    evErr "exec-verify: callee argument overlaps RSP or LINK"
  else if c.keeps.contains RSP || (spec.arm64 && c.keeps.contains LINK) then
    evErr "exec-verify: callee keeps contains RSP or LINK"
  else if s.spOff % 16 != 0 then
    evErr "exec-verify: stack pointer must be 16-byte aligned at call site"
  else if !( -(spec.stack : Int) ≤ s.spOff - (c.slot : Int) - (c.stack : Int) ) then
    evErr "exec-verify: insufficient executable stack budget for callee"
  else do
    let (sub, subW, outs, reads, allB) ← checkCallArgs s c c.args c.argRegs [] [] [] [] []
    let outSpans := outs.map fun (_, o, n) => (o, n)
    checkOutsPairwise outSpans
    checkOutsVsReads s.facts reads outSpans
    checkDeclaredDisjoint s.facts allB c.disjoint
    let newSpans ← computeCallSpans s c sub subW outs
    let keptRegs := s.reg.filter fun (r, _) => r == RSP || c.keeps.contains r
    pure { s with reg := keptRegs, zf := .unknown, cf := .unknown, spans := newSpans }

/-! ## Linux Syscall Verification (`read`, `write`, `exit_group`) -/

def afterSysSym (arm : Bool) (s : ESym) (retRow : Row) : ESym :=
  let s1 := s.setReg (sysRetReg arm) retRow
  let s2 := if arm then s1 else (s1.clearReg 1).clearReg 11
  { s2 with zf := .unknown, cf := .unknown }

def matchPrevSlice (s : ESym) (relBuf : Row) : Option (Int × Row × Row) :=
  s.spans.findSome? fun
    | .stdinSlice off st ln =>
      if rowSame relBuf (rowAdd (rowConst off) ln) && rowSame (rowAdd st ln) s.stdinPos then
        some (off, st, ln)
      else none
    | _ => none

def sentRowOf (s : ESym) : Row :=
  match s.stdoutRun with | none => rowConst 0 | some (_, _, r) => r

def matchWriteSpan (s : ESym) (relBuf : Row) : Option (SExpr × Nat) :=
  let sentRow := sentRowOf s
  s.spans.findSome? fun
    | .specBytes off sz ex =>
      let okEx := match s.stdoutRun with | none => true | some (e0, sz0, _) => e0 == ex && sz0 == sz
      if okEx && rowSame relBuf (rowAdd (rowConst off) sentRow) then some (ex, sz) else none
    | _ => none

def stepSyscall (spec : ExecSpec) (s : ESym) : EV (List ESym) :=
  let arm := spec.arm64
  match s.getReg (sysNrReg arm) >>= rowAsConst with
  | none => evErr "exec-verify: syscall number is not a known constant"
  | some nr =>
    if nr == (sysExitGroupNr arm : Int) then
      match s.getReg (sysArg0 arm) with
      | none => evErr "exec-verify: exit_group status register unknown"
      | some codeRow =>
        if s.failed then do
          entail s.facts (rowSub codeRow (rowConst 1))
          entail s.facts (rowSub (rowConst 255) codeRow)
          pure []
        else do
          entailEq s.facts codeRow (rowConst 0)
          entailEq s.facts s.stdinPos (rowVar 1)
          match s.stdoutRun with
          | some (ex, sz, sent) =>
            if ex == spec.outExpr then do
              entailEq s.facts sent (rowConst (sz : Int))
              pure []
            else evErr "exec-verify: stdout expression at exit_group(0) does not match Carol's contract"
          | none => evErr "exec-verify: stdout is empty at exit_group(0)"
    else if nr == (sysReadNr arm : Int) then
      match s.getReg (sysArg0 arm) >>= rowAsConst, s.getReg (sysArg1 arm), s.getReg (sysArg2 arm) with
      | some 0, some bufRow, some lenRow =>
        match rowSpBase bufRow with
        | none => evErr "exec-verify: read buffer is not relative to initial sp"
        | some relBuf => do
          entail s.facts (rowAdd relBuf (rowConst (spec.stack : Int)))
          entail s.facts (rowSub lenRow (rowConst 1))
          entail s.facts (rowSub (rowConst 0) (rowAdd relBuf lenRow))
          let prevSlice := matchPrevSlice s relBuf
          let sEof := afterSysSym arm
            { (s.addFact (rowSub s.stdinPos (rowVar 1))).addFact (rowSub (rowVar 1) s.stdinPos) with stdinEof := true }
            (rowConst 0)
          let kVar := rowVar s.nvars
          let newPos := rowAdd s.stdinPos kVar
          let newSpans := match prevSlice with
            | some (off, st, ln) => [.stdinSlice off st (rowAdd ln kVar)]
            | none =>
              match rowAsConst relBuf with
              | some off => [.stdinSlice off s.stdinPos kVar]
              | none => []
          let sRead := afterSysSym arm
            { s with
              nvars := s.nvars + 1
              facts :=
                rowSub kVar (rowConst 1) ::
                rowSub lenRow kVar ::
                rowSub (rowSub (rowVar 1) s.stdinPos) kVar ::
                s.facts
              stdinPos := newPos
              spans := newSpans }
            kVar
          let eVar := rowVar s.nvars
          let sErr := afterSysSym arm
            { s with
              nvars := s.nvars + 1
              facts :=
                rowSub eVar (rowConst (M64 - 4095 : Int)) ::
                rowSub (rowConst (M64 - 1 : Int)) eVar ::
                s.facts
              failed := true
              spans := [] }
            eVar
          pure [sEof, sRead, sErr]
      | _, _, _ => evErr "exec-verify: `read` must target fd 0 with known buffer and length"
    else if nr == (sysWriteNr arm : Int) then
      match s.getReg (sysArg0 arm) >>= rowAsConst, s.getReg (sysArg1 arm), s.getReg (sysArg2 arm) with
      | some 1, some bufRow, some lenRow =>
        match rowSpBase bufRow with
        | none => evErr "exec-verify: write buffer is not relative to initial sp"
        | some relBuf => do
          entail s.facts (rowAdd relBuf (rowConst (spec.stack : Int)))
          entail s.facts (rowSub lenRow (rowConst 1))
          entail s.facts (rowSub (rowConst 0) (rowAdd relBuf lenRow))
          let sentRow := sentRowOf s
          match matchWriteSpan s relBuf with
          | none => evErr "exec-verify: write buffer does not match expected stdout specBytes prefix"
          | some (ex, sz) => do
            entail s.facts sentRow
            entail s.facts (rowSub (rowConst (sz : Int)) (rowAdd sentRow lenRow))
            let kVar := rowVar s.nvars
            let sWrote := afterSysSym arm
              { s with
                nvars := s.nvars + 1
                facts :=
                  rowSub kVar (rowConst 1) ::
                  rowSub lenRow kVar ::
                  s.facts
                stdoutRun := some (ex, sz, rowAdd sentRow kVar) }
              kVar
            let eVar := rowVar s.nvars
            let sErr := afterSysSym arm
              { s with
                nvars := s.nvars + 1
                facts :=
                  rowSub eVar (rowConst (M64 - 4095 : Int)) ::
                  rowSub (rowConst (M64 - 1 : Int)) eVar ::
                  s.facts
                failed := true }
              eVar
            pure [sWrote, sErr]
      | _, _, _ => evErr "exec-verify: `write` must target fd 1 with known buffer and length"
    else evErr s!"exec-verify: forbidden Linux syscall number {nr}"

/-! ## Loop Place Checking & Entry State -/

def substRowGo (vals : List (Nat × Row)) (k : Int) : Nat → List Int → Row
  | _, [] => rowConst k
  | j, c :: cs =>
    let rest := substRowGo vals k (j + 1) cs
    if c == 0 then rest
    else
      let vj := match vals.lookup j with | some rv => rv | none => rowVar j
      combine 1 rest c vj

def substRow (vals : List (Nat × Row)) (r : Row) : Row :=
  substRowGo vals r.constant 0 r.coeff

def substSpan (vals : List (Nat × Row)) : FrameSpan → FrameSpan
  | .stdinSlice off st ln => .stdinSlice off (substRow vals st) (substRow vals ln)
  | .specBytes off sz ex => .specBytes off sz ex

def allDistinctNat : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinctNat xs

def placeValid (spec : ExecSpec) (pl : ExecPlace) : Bool :=
  2 ≤ pl.nvars &&
  -(spec.stack : Int) ≤ pl.spOff && pl.spOff ≤ 0 &&
  pl.keep.contains RSP &&
  allDistinctNat pl.keep &&
  pl.loopVars.all (fun (r, v) => !pl.keep.contains r && 2 ≤ v && v < pl.nvars) &&
  allDistinctNat (pl.loopVars.map Prod.snd) &&
  allDistinctNat (pl.loopVars.map Prod.fst) &&
  pl.facts.all (rowBounded pl.nvars) &&
  rowBounded pl.nvars pl.stdinPos &&
  rowBounded pl.nvars pl.decreases &&
  pl.spans.all (FrameSpan.bounded pl.nvars) &&
  match pl.stdoutRun with
  | none => true
  | some (_, _, r) => rowBounded pl.nvars r

def checkKeepRegs (first s : ESym) : List Nat → EV Unit
  | [] => pure ()
  | r :: rest =>
    match first.getReg r, s.getReg r with
    | some v0, some v1 => do
      entailEq s.facts v1 v0
      checkKeepRegs first s rest
    | _, _ => evErr s!"exec-verify: kept register {r} unknown at loop place"

def collectLoopVals (s : ESym) : List (Nat × Nat) → List (Nat × Row) → EV (List (Nat × Row))
  | [], acc => pure acc
  | (r, vid) :: rest, acc =>
    match s.getReg r with
    | some rv => do
      entail s.facts rv
      entail s.facts (rowSub (rowConst (M64 - 1 : Int)) rv)
      collectLoopVals s rest ((vid, rv) :: acc)
    | none => evErr s!"exec-verify: loop variable register {r} unknown at loop place"

def checkSubstFacts (facts : List Row) (vals : List (Nat × Row)) : List Row → EV Unit
  | [] => pure ()
  | f :: rest => do
    entail facts (substRow vals f)
    checkSubstFacts facts vals rest

def hasSpecBytesExact (s : ESym) (off : Int) (sz : Nat) (ex : SExpr) : Bool :=
  s.spans.any fun
    | .specBytes o' s' e' => o' == off && s' == sz && e' == ex
    | _ => false

def matchStdinAtOff (s : ESym) (off : Int) : Option (Row × Row) :=
  s.spans.findSome? fun
    | .stdinSlice o' st' ln' => if o' == off then some (st', ln') else none
    | _ => none

def checkSubstSpans (spec : ExecSpec) (s : ESym) (vals : List (Nat × Row)) : List FrameSpan → EV Unit
  | [] => pure ()
  | psp :: rest => do
    match substSpan vals psp with
    | .specBytes off sz ex =>
      if hasSpecBytesExact s off sz ex then
        checkSubstSpans spec s vals rest
      else evErr "exec-verify: missing specBytes span at loop place"
    | .stdinSlice off st ln =>
      match matchStdinAtOff s off with
      | some (st', ln') => do
        entailEq s.facts st' st
        entailEq s.facts ln' ln
        checkSubstSpans spec s vals rest
      | none =>
        if -(spec.stack : Int) ≤ off && off ≤ 0 then do
          entail s.facts st
          entail s.facts (rowSub (rowVar 1) st)
          entailEq s.facts ln (rowConst 0)
          checkSubstSpans spec s vals rest
        else evErr "exec-verify: missing stdinSlice span at loop place"

def hasSpecBytesShape (s : ESym) (sz : Nat) (ex : SExpr) : Bool :=
  s.spans.any fun
    | .specBytes _ s' e' => s' == sz && e' == ex
    | _ => false

def checkPlaceStdout (pl : ExecPlace) (s : ESym) (vals : List (Nat × Row)) : EV Unit :=
  match pl.stdoutRun, s.stdoutRun with
  | none, none => pure ()
  | some (pe, psz, pr), some (se, ssz, sr) =>
    if pe == se && psz == ssz then entailEq s.facts sr (substRow vals pr)
    else evErr "exec-verify: stdoutRun mismatch at loop place"
  | some (pe, psz, pr), none =>
    if hasSpecBytesShape s psz pe then entailEq s.facts (substRow vals pr) (rowConst 0)
    else evErr "exec-verify: missing specBytes witness for empty stdoutRun at loop place"
  | none, some _ => evErr "exec-verify: stdoutRun presence mismatch at loop place"

def checkPlaceArrival (spec : ExecSpec) (first : ESym) (pl : ExecPlace) (s : ESym) (prevDec : Option Row) : EV Unit :=
  if s.spOff != pl.spOff then evErr "exec-verify: stack offset mismatch at loop place"
  else if s.failed != pl.failed then evErr "exec-verify: I/O failed flag mismatch at loop place"
  else if s.stdinEof != pl.stdinEof then evErr "exec-verify: stdinEof flag mismatch at loop place"
  else do
    checkKeepRegs first s pl.keep
    let vals ← collectLoopVals s pl.loopVars [(0, rowVar 0), (1, rowVar 1)]
    checkSubstFacts s.facts vals pl.facts
    entailEq s.facts s.stdinPos (substRow vals pl.stdinPos)
    checkPlaceStdout pl s vals
    checkSubstSpans spec s vals pl.spans
    let decNow := substRow vals pl.decreases
    entail s.facts decNow
    match prevDec with
    | none => pure ()
    | some d0 => entail s.facts (rowSub (rowSub d0 decNow) (rowConst 1))

def abstractAtPlace (spec : ExecSpec) (first : ESym) (pl : ExecPlace) : ESym :=
  let keptRegs := pl.keep.filterMap fun r =>
    match first.getReg r with
    | some rv => if rowBounded 2 rv then some (r, rv) else none
    | none => none
  let loopRegs := pl.loopVars.map fun (r, vid) => (r, rowVar vid)
  let baseFacts :=
    rowSub (rowVar 0) (rowConst (spec.stack : Int)) ::
    rowSub (rowConst (M64 - 1 : Int)) (rowVar 0) ::
    rowVar 1 ::
    (match spec.maxStdin with | some m => [rowSub (rowConst (m : Int)) (rowVar 1)] | none => [])
  let lvFacts := pl.loopVars.flatMap fun (_, vid) =>
    [rowVar vid, rowSub (rowConst (M64 - 1 : Int)) (rowVar vid)]
  { reg := loopRegs ++ keptRegs
    nvars := pl.nvars
    facts := pl.facts ++ lvFacts ++ baseFacts
    zf := .unknown
    cf := .unknown
    spOff := pl.spOff
    failed := pl.failed
    stdinPos := pl.stdinPos
    stdinEof := pl.stdinEof
    stdoutRun := pl.stdoutRun
    spans := pl.spans }

def entryESym (spec : ExecSpec) : ESym :=
  let baseFacts :=
    rowSub (rowVar 0) (rowConst (spec.stack : Int)) ::
    rowSub (rowConst (M64 - 1 : Int)) (rowVar 0) ::
    rowVar 1 ::
    (match spec.maxStdin with | some m => [rowSub (rowConst (m : Int)) (rowVar 1)] | none => [])
  { reg := [(RSP, rowVar 0)]
    nvars := 2
    facts := baseFacts
    spOff := 0
    failed := false
    stdinPos := rowConst 0
    stdinEof := false
    stdoutRun := none
    spans := [] }

/-! ## Top-Level Symbolic Exploration -/

def findPlace (places : List ExecPlace) (pc : Nat) : Option ExecPlace :=
  places.find? fun pl => pl.pc == pc

mutual
def exploreList (features : List (String × List String)) (spec : ExecSpec)
    (callees : List (String × Contract)) (p : Program) (places : List ExecPlace)
    (fuel : Nat) (active : Option (Nat × ESym × ExecPlace)) (pc : Nat) : List ESym → EV Unit
  | [] => pure ()
  | s :: more => do
    explore features spec callees p places fuel active s pc
    exploreList features spec callees p places fuel active pc more

def exploreCases (features : List (String × List String)) (spec : ExecSpec)
    (callees : List (String × Contract)) (p : Program) (places : List ExecPlace)
    (fuel : Nat) (active : Option (Nat × ESym × ExecPlace)) (s : ESym) (pc : Nat) : List (List Row) → EV Unit
  | [] => pure ()
  | extra :: more => do
    match ← popItem with
    | .dead starts steps =>
      if refutes (extra ++ s.facts) starts steps then
        exploreCases features spec callees p places fuel active s pc more
      else evErr s!"exec-verify: dead-branch refutation failed at pc {pc}"
    | .live => do
      explore features spec callees p places fuel active { s with facts := extra ++ s.facts } pc
      exploreCases features spec callees p places fuel active s pc more
    | .refute _ _ => evErr s!"exec-verify: expected `live` or `dead` branch item at pc {pc}"

def checkInstrNeed (features : List (String × List String)) (spec : ExecSpec) (pc : Nat) :
    Option String → EV Unit
  | none => pure ()
  | some w =>
    if !(spec.needs.any fun h => featureCovers features h w) then
      evErr s!"exec-verify: instruction at {pc} needs feature `{w}` not in executable `needs(...)`"
    else pure ()

def exploreInstr (features : List (String × List String)) (spec : ExecSpec)
    (callees : List (String × Contract)) (p : Program) (places : List ExecPlace)
    (fuel : Nat) (active : Option (Nat × ESym × ExecPlace)) (s' : ESym) (pc : Nat) : EV Unit :=
  match p.code.lookup pc with
  | none => evErr s!"exec-verify: no instruction at offset {pc}"
  | some i => do
    checkInstrNeed features spec pc i.need
    if let [.syscall] := i.effect then do
      let branches ← stepSyscall spec s'
      exploreList features spec callees p places fuel active i.next branches
    else if let some name := callTarget i then
      match callees.lookup name with
      | none => evErr s!"exec-verify: call to unknown pure function `{name}`"
      | some c => do
        let sNext ← stepCall features spec s' i c
        explore features spec callees p places fuel active sNext i.next
    else if let [.jump tgt cond] := i.effect then
      match jumpTarget i.bind tgt with
      | none => evErr s!"exec-verify: unreadable jump target at pc {pc}"
      | some tpc =>
        match cond with
        | none => explore features spec callees p places fuel active s' tpc
        | some (flag, want) =>
          match condCases s' flag want with
          | none => evErr s!"exec-verify: jump on unknown flag `{flag}` at pc {pc}"
          | some (tCases, fCases) => do
            exploreCases features spec callees p places fuel active s' tpc tCases
            exploreCases features spec callees p places fuel active s' i.next fCases
    else do
      let sNext ← stepStmts spec i.bind s' i.effect
      explore features spec callees p places fuel active sNext i.next

def explore (features : List (String × List String)) (spec : ExecSpec)
    (callees : List (String × Contract)) (p : Program) (places : List ExecPlace) :
    Nat → Option (Nat × ESym × ExecPlace) → ESym → Nat → EV Unit
  | 0, _, _, _ => evErr "exec-verify: exploration exceeded fuel"
  | fuel + 1, active, s, pc =>
    match active with
    | some (apc, first, pl) =>
      if apc == pc then
        checkPlaceArrival spec first pl s (some pl.decreases)
      else
        match findPlace places pc with
        | none => exploreInstr features spec callees p places fuel active s pc
        | some pl2 =>
          if !placeValid spec pl2 then evErr s!"exec-verify: invalid loop place at pc {pc}"
          else if !(pl2.keep.all fun r => match s.getReg r with | some rv => rowBounded 2 rv | none => false) then
            evErr s!"exec-verify: kept register at loop place {pc} not bounded by entry variables"
          else do
            checkPlaceArrival spec s pl2 s none
            let abs := abstractAtPlace spec s pl2
            exploreInstr features spec callees p places fuel (some (pc, s, pl2)) abs pc
    | none =>
      match findPlace places pc with
      | none => exploreInstr features spec callees p places fuel none s pc
      | some pl =>
        if !placeValid spec pl then evErr s!"exec-verify: invalid loop place at pc {pc}"
        else if !(pl.keep.all fun r => match s.getReg r with | some rv => rowBounded 2 rv | none => false) then
          evErr s!"exec-verify: kept register at loop place {pc} not bounded by entry variables"
        else do
          checkPlaceArrival spec s pl s none
          let abs := abstractAtPlace spec s pl
          exploreInstr features spec callees p places fuel (some (pc, s, pl)) abs pc
end

def verifyExec (features : List (String × List String)) (spec : ExecSpec)
    (callees : List (String × Contract)) (p : Program) (ep : ExecProof) : Except String Unit :=
  if spec.stack % 16 != 0 then .error "exec-verify: executable stack budget must be a multiple of 16"
  else do
    let ((), used) ← explore features spec callees p ep.places 512 none (entryESym spec) 0 ep.items 0
    if used == ep.items.size then .ok ()
    else .error s!"exec-verify: unused proof items ({used} of {ep.items.size})"

end ExecVerify

end Ode
