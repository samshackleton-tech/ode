import Lean
import Selected

/-! A client need not predict the full environment in which its proof
will be read. The verifier sees selected bytes and the first answers
for names called by the code. A separate guard checks for duplicate
names when replaying a list of functions. -/
namespace FuturePieces
open Ode

abbrev Imports := List (String × Contract)

/-- Only instructions fetched at some offset can consult an import.
The verifier tries an ordinary call first. -/
def targetOf (i : Instr) := (callTarget i).orElse fun _ => tailTarget i

def Answers (code : List (Nat × Instr)) (xs ys : Imports) :=
  ∀ pc i name, code.lookup pc = some i → targetOf i = some name → xs.lookup name = ys.lookup name

private structure Scope where
  pieces : List Piece
  imports : Imports

private def replace (c : Ctx) (s : Scope) : Ctx :=
  { c with pieces := s.pieces, callees := s.imports }

private def Same (c : Ctx) (s : Scope) :=
  (replace c s).data = c.data ∧ Answers c.code s.imports c.callees

/-! For each supporting operation g with a context argument, prove

    (replace c ps).data = c.data → g (replace c ps) = g c.

Unfold g once, rewrite the calls it makes by their lemmas, and use
reflexivity for the other fields. The metaprogram walks the definitions
to write these proofs. Lean checks the generated theorems. If we miss a
use of either list, we still owe the same equality. No part of this proof
builder runs in the verifier. -/
section Transport
open Lean Elab Command

private def withCtx (env : Environment) (d : Name) : Bool :=
  if d == ``Ode.callWby || d == ``Ode.symReturnSplit then true
  else if env.isProjectionFn d || !(`Ode).isPrefixOf d then false
  else match (env.find? d).map ConstantInfo.type with
    | some (Lean.Expr.forallE _ t _ _) => t.isConstOf ``Ode.Ctx
    | _ => false

private def lemmaFor (d : Name) : Ident := mkIdent (d.replacePrefix `Ode `lifted)

private def lemmaCmd (d : Name) (children : Array Name) : CommandElabM Unit := do
  let f := mkIdent d
  let th := lemmaFor d
  -- This recursion takes the context after its counter. Induct on that counter.
  if d == ``Ode.symReturnSplit then
    elabCommand (← `(command| private theorem $th (c : Ctx) (ps : Scope) (_h : (replace c ps).data = c.data) :
        ∀ n, symReturnSplit n (replace c ps) = symReturnSplit n c := by
      intro n
      induction n with
      | zero => funext s; simp only [symReturnSplit, ($(lemmaFor ``Ode.symReturnBody) c ps _h)]
      | succ k ih => funext s; simp only [symReturnSplit, ($(lemmaFor ``Ode.symReturnBody) c ps _h), ih] <;> rfl))
    return
  let mut args : Array (TSyntax `term) := #[]
  for dep in children do
    let arg ← if dep == ``Ode.Ctx.data then `(term| _h) else `(term| $(lemmaFor dep) c ps _h)
    args := args.push arg
  -- The first two arguments to callWby can depend on local binders.
  let finish ← if args.isEmpty then `(tactic| rfl) else if children.contains ``Ode.callWby then
      let simpArgs ← args.mapM fun arg => `(Parser.Tactic.simpLemma| $arg:term)
      `(tactic| simp only [$simpArgs,*] <;> rfl)
    else
      let rules ← args.mapM fun arg => `(Parser.Tactic.rwRule| $arg:term)
      `(tactic| rw [$rules,*] <;> rfl)
  if d == ``Ode.callWby then
    elabCommand (← `(command| private theorem $th (c : Ctx) (ps : Scope) (_h : (replace c ps).data = c.data) :
        ∀ a b, callWby a b (replace c ps) = callWby a b c := by intro a b; delta callWby; $finish:tactic))
  else
    elabCommand (← `(command| private theorem $th (c : Ctx) (ps : Scope) (_h : (replace c ps).data = c.data) :
        @$f (replace c ps) = @$f c := by delta $f; $finish:tactic))

private partial def derive (d : Name) : StateT NameSet CommandElabM Unit := do
  if d == ``Ode.Ctx.data || (← get).contains d then return
  modify (·.insert d)
  let env ← getEnv
  let some body := (env.find? d).bind (·.value?) | throwError "missing {d}"
  let children := if d == ``Ode.symReturnSplit then #[``Ode.symReturnBody]
                  else body.getUsedConstants.filter (withCtx env)
  for dep in children do derive dep
  liftM (lemmaCmd d children)

run_cmd do
  let (_, done) ← (do
    for d in [``Ode.callFits, ``Ode.needsOf, ``Ode.symCall, ``Ode.callQuiet,
        ``Ode.callReturnsClean, ``Ode.callCleanFrameOut, ``Ode.symTail, ``Ode.symInstr,
        ``Ode.needCovered, ``Ode.symClears, ``Ode.runChecks, ``Ode.exploreNexts,
        ``Ode.entrySym] do derive d).run {}
  logInfo m!"{done.toList.length} context lemmas"

end Transport

private theorem step (c : Ctx) (s : Scope) (h : (replace c s).data = c.data) {i : Instr}
    (same : ∀ n, targetOf i = some n → s.imports.lookup n = c.callees.lookup n) (x : Sym) :
    symNext (replace c s) x i = symNext c x i := by
  have body : symNextBody (replace c s) x i = symNextBody c x i := by
    delta symNextBody
    rw [lifted.callFits c s h, lifted.needsOf c s h, lifted.symCall c s h,
      lifted.callQuiet c s h, lifted.callReturnsClean c s h, lifted.callCleanFrameOut c s h,
      lifted.symTail c s h, lifted.symInstr c s h]
    cases call : callTarget i with
    | some name =>
      have eq := same name (by simp [targetOf, call])
      simp only [show (replace c s).callees = s.imports from rfl, eq] <;> rfl
    | none =>
      cases tail : tailTarget i with
      | none => rfl
      | some name =>
        have eq := same name (by simp [targetOf, call, tail])
        simp only [show (replace c s).callees = s.imports from rfl, eq]
  simp only [symNext, lifted.needCovered c s h, body]

/-- The instruction needs just its own target, if it has one. -/
theorem nextAt (c : Ctx) (xs : Imports) (i : Instr) (x : Sym)
    (same : ∀ n, targetOf i = some n → xs.lookup n = c.callees.lookup n) :
    symNext {c with callees := xs} x i = symNext c x i :=
  step c ⟨c.pieces,xs⟩ rfl same x

/-- All import queries during exploration are in the instruction step. -/
theorem fixed (c : Ctx) (xs : Imports) :
    let d := {c with callees := xs}
    entrySym d = entrySym c ∧ symClears d = symClears c ∧ runChecks d = runChecks c ∧
      exploreNexts d = exploreNexts c := by
  let s : Scope := ⟨c.pieces,xs⟩
  exact ⟨lifted.entrySym c s rfl, lifted.symClears c s rfl, lifted.runChecks c s rfl,
    lifted.exploreNexts c s rfl⟩

private theorem walk (c : Ctx) (s : Scope) (h : Same c s) :
    explore (replace c s) = explore c := by
  funext fuel
  induction fuel with
  | zero => funext tr base seen js jd x pc; simp only [explore]
  | succ n ih =>
    funext tr base seen js jd x pc
    simp only [explore, show (replace c s).code = c.code from rfl, ih,
      lifted.symClears c s h.1, lifted.runChecks c s h.1, lifted.exploreNexts c s h.1]
    cases hit : c.code.lookup pc with
    | none => rfl
    | some i => simp only [step c s h.1 (fun n => h.2 pc i n hit)]

private theorem pass (c : Ctx) (s : Scope) (h : Same c s) :
    verdictOne (replace c s) = verdictOne c := by
  delta verdictOne verify
  rw [walk c s h, lifted.entrySym c s h.1]
  rfl

/-- The second pass changes the result contract, not the selected bytes
or the targets of the code. This equality includes every rejection. -/
theorem scope (c : Ctx) (ps : List Piece) (xs : Imports)
    (data : Ctx.data { c with pieces := ps } = c.data)
    (calls : Answers c.code xs c.callees) :
    verdict { c with pieces := ps, callees := xs } = verdict c := by
  have first : verdictOne { c with pieces := ps, callees := xs } = verdictOne c :=
    pass c ⟨ps,xs⟩ ⟨data,calls⟩
  have second (rh : List String) :
      verdictOne { c with pieces := ps, callees := xs, contract := c.contract.forResult rh, resultPass := true } =
      verdictOne { c with contract := c.contract.forResult rh, resultPass := true } :=
    pass { c with contract := c.contract.forResult rh, resultPass := true } ⟨ps,xs⟩ ⟨data,calls⟩
  funext proof
  simp only [verdict, first, second]

/-- Each pass of the verifier consults just the bytes of the selected piece. -/
theorem function (c : Ctx) (ps : List Piece)
    (same : Ctx.data { c with pieces := ps } = c.data) :
    verdict { c with pieces := ps } = verdict c :=
  scope c ps c.callees same (fun _ _ _ _ _ => rfl)

def bytes (ps : List Piece) (f : Fn) : List Nat :=
  Ctx.data { code := f.code, contract := f.contract, defs := [], piece := f.piece, pieces := ps }

variable {fs : List Fn} {ps qs : List Piece} {defs : List Def} {done : List (String × Contract)}

private def visible (f : Fn) (xs : Imports) :=
  if f.contract.decreases.isSome then (f.name, f.contract) :: xs else xs

def duplicate (f : Fn) (xs : Imports) := xs.any (fun d => d.1 == f.name)

/-- Read the list in verification order. At a duplicate both lists stop;
the body and the remaining functions need not agree on anything then. -/
def Matches (ps qs : List Piece) : Imports → Imports → List Fn → Prop
  | _, _, [] => True
  | xs, ys, f :: more =>
      duplicate f xs = duplicate f ys ∧ (duplicate f ys = false →
      bytes ps f = bytes qs f ∧ Answers f.code (visible f xs) (visible f ys) ∧
      Matches ps qs ((f.name, f.contract) :: xs) ((f.name, f.contract) :: ys) more)

variable {xs ys : Imports}

theorem decision (same : Matches ps qs xs ys fs) :
    verdictFrom ps defs xs fs = verdictFrom qs defs ys fs := by
  induction fs generalizing xs ys with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨guard, next⟩ := same
    cases h : duplicate f ys with
    | true => simp only [verdictFrom, ← duplicate.eq_def, guard, h, ↓reduceIte]
    | false =>
      simp only [verdictFrom, ← duplicate.eq_def, guard, h, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨data,calls,rest⟩ := next h
      let c : Ctx := {
        code := f.code, contract := f.contract, defs := defs,
        places := f.places, checks := f.checks, callees := visible f ys,
        selfName := if f.contract.decreases.isSome then some f.name else none,
        pieces := qs, piece := f.piece, features := f.features }
      have left := scope c ps (visible f xs) data calls
      dsimp only [c, visible] at left
      rw [ih rest, left]

/-- Sufficient conditions on the two initial environments. They do not
require knowing which path the verifier will follow. -/
def Initially (xs ys : Imports) (fs : List Fn) :=
  ∀ f ∈ fs, duplicate f xs = duplicate f ys ∧ Answers f.code xs ys

private theorem extend {code : List (Nat × Instr)} (same : Answers code xs ys)
    (d : String × Contract) : Answers code (d :: xs) (d :: ys) := by
  intro pc i name hit target
  simp only [List.lookup, same pc i name hit target]

theorem sufficient (initial : Initially xs ys fs) (data : ∀ f ∈ fs, bytes ps f = bytes qs f) :
    Matches ps qs xs ys fs := by
  induction fs generalizing xs ys with
  | nil => exact True.intro
  | cons f fs ih =>
    obtain ⟨guard,calls⟩ := initial f (List.mem_cons_self ..)
    refine ⟨guard, fun _ => ⟨data f (List.mem_cons_self ..), ?_, ?_⟩⟩
    · unfold visible
      split
      · exact extend calls _
      · exact calls
    · apply ih _ (fun g h => data g (List.mem_cons_of_mem _ h))
      intro g h
      obtain ⟨dup, same⟩ := initial g (List.mem_cons_of_mem _ h)
      refine ⟨?_, extend same _⟩
      simp only [duplicate, List.any_cons] at dup ⊢
      rw [dup]

/-- Change even the number of pieces. If each function sees the same bytes,
all the same proofs work. The equality includes the reasons for refusal. -/
theorem replay (same : ∀ f ∈ fs, bytes ps f = bytes qs f) :
    verdictFrom ps defs done fs = verdictFrom qs defs done fs := by
  exact decision (sufficient (fun _ _ => ⟨rfl,fun _ _ _ _ _ => rfl⟩) same)

/-- A client that selects no piece can be verified before any are known. -/
theorem later (noneSelected : ∀ f ∈ fs, f.piece = none) :
    verdictFrom ps defs done fs = verdictFrom qs defs done fs := by
  apply replay
  intro f hf
  simp only [bytes, Ctx.data, noneSelected f hf]

/-- An existing selection keeps denoting the same bytes when the loader
appends more pieces. The bound rules out filling a dangling index. -/
theorem append (valid : ∀ f ∈ fs, ∀ i, f.piece = some i → i < ps.length) :
    verdictFrom (ps ++ qs) defs done fs = verdictFrom ps defs done fs := by
  apply replay
  intro f hf
  cases h : f.piece with
  | none => simp only [bytes, Ctx.data, h]
  | some i => simp only [bytes, Ctx.data, h, List.getElem?_append_left (valid f hf i h)]

/-- Each party may supply a verdict about its own pieces. Check the
selection for each function against the list for the actual image.
The execution guarantees then use that list, including its permissions. -/
theorem close {world : List Program} {image : List Piece} {gs : List Fn} {ds : List Def}
    (client : verdictFrom ps defs done fs = none)
    (supplier : verdictAll qs ds gs = none)
    (clientsSee : ∀ f ∈ fs, bytes image f = bytes ps f)
    (suppliersSee : ∀ g ∈ gs, bytes image g = bytes qs g)
    (imports : ∀ n c, done.lookup n = some c →
      ∃ g ∈ gs, g.name = n ∧ g.contract = c ∧ Selected.Reading c ds defs)
    (providers : Linked world gs) (callers : Linked world fs) :
    ∀ f ∈ fs, Selected.Entry world image defs f.name f.contract :=
  Selected.close ((replay clientsSee).trans client) ((replay suppliersSee).trans supplier)
    imports providers callers

end FuturePieces

#print axioms FuturePieces.nextAt
#print axioms FuturePieces.fixed
#print axioms FuturePieces.scope
#print axioms FuturePieces.decision
#print axioms FuturePieces.sufficient
#print axioms FuturePieces.function
#print axioms FuturePieces.replay
#print axioms FuturePieces.later
#print axioms FuturePieces.append
#print axioms FuturePieces.close
