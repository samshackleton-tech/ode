import Lean
import Selected

/-! A client proved before its supplier need not guess which files will
supply read-only data. The verifier may consult the bytes its function
selects. Its verdict cannot depend on any other part of the list. -/
namespace FuturePieces
open Ode

private def replace (c : Ctx) (ps : List Piece) : Ctx := { c with pieces := ps }

/-! For each operation g with a context argument, prove

    (replace c ps).data = c.data → g (replace c ps) = g c.

Unfold g once, rewrite the calls it makes by their lemmas, and use
reflexivity for the other fields. The metaprogram walks the definitions
to write these proofs. Lean checks the generated theorems. If we miss a
use of the list, we still owe the same equality. No part of this proof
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
    elabCommand (← `(command| private theorem $th (c : Ctx) (ps : List Piece) (_h : (replace c ps).data = c.data) :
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
    elabCommand (← `(command| private theorem $th (c : Ctx) (ps : List Piece) (_h : (replace c ps).data = c.data) :
        ∀ a b, callWby a b (replace c ps) = callWby a b c := by intro a b; delta callWby; $finish:tactic))
  else
    elabCommand (← `(command| private theorem $th (c : Ctx) (ps : List Piece) (_h : (replace c ps).data = c.data) :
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
  let (_, done) ← (derive ``Ode.verdictOne).run {}
  logInfo m!"{done.toList.length} context lemmas"

end Transport

/-- Each pass of the verifier consults just the bytes of the selected piece. -/
theorem function (c : Ctx) (ps : List Piece)
    (same : Ctx.data { c with pieces := ps } = c.data) :
    verdict { c with pieces := ps } = verdict c := by
  have first : verdictOne { c with pieces := ps } = verdictOne c := lifted.verdictOne c ps same
  have second (rh : List String) :
      verdictOne { c with pieces := ps, contract := c.contract.forResult rh, resultPass := true } =
      verdictOne { c with contract := c.contract.forResult rh, resultPass := true } :=
    lifted.verdictOne { c with contract := c.contract.forResult rh, resultPass := true } ps same
  funext proof
  simp only [verdict, first, second]

def bytes (ps : List Piece) (f : Fn) : List Nat :=
  Ctx.data { code := f.code, contract := f.contract, defs := [], piece := f.piece, pieces := ps }

variable {fs : List Fn} {ps qs : List Piece} {defs : List Def} {done : List (String × Contract)}

/-- Change even the number of pieces. If each function sees the same bytes,
all the same proofs work. The equality includes the reasons for refusal. -/
theorem replay (same : ∀ f ∈ fs, bytes ps f = bytes qs f) :
    verdictFrom ps defs done fs = verdictFrom qs defs done fs := by
  induction fs generalizing done with
  | nil => rfl
  | cons f fs ih =>
    let c : Ctx := {
      code := f.code, contract := f.contract, defs := defs,
      places := f.places, checks := f.checks,
      callees := if f.contract.decreases.isSome then (f.name, f.contract) :: done else done,
      selfName := if f.contract.decreases.isSome then some f.name else none,
      pieces := qs, piece := f.piece, features := f.features }
    have left := function c ps (same f (List.mem_cons_self ..))
    have right := ih (fun g h => same g (List.mem_cons_of_mem _ h)) (done := (f.name, f.contract) :: done)
    simp only [verdictFrom]
    rw [right, left]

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

#print axioms FuturePieces.function
#print axioms FuturePieces.replay
#print axioms FuturePieces.later
#print axioms FuturePieces.append
#print axioms FuturePieces.close
