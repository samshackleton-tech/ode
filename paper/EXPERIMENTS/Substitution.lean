import Reader
import SoundTop
open Ode
/-! Reuse the proof of an entire suffix of a decoded job. The prefix
may change its instructions, places and proofs, but not the named
contracts it hands to the suffix. Both sides see the same definitions
and read-only data. No proof search or new rule is involved. -/
namespace Substitution

/-- In verifier order: the last supplier is the first one looked up. -/
def exportsOf (fs : List Fn) (done : List (String × Contract)) :=
  fs.foldl (fun ds f => (f.name, f.contract) :: ds) done

/-- The verifier can stop at any function boundary. -/
theorem cut (pieces : List Piece) (defs : List Def) (done : List (String × Contract))
    (providers clients : List Fn) :
    verdictFrom pieces defs done (providers ++ clients) = none ↔
      verdictFrom pieces defs done providers = none ∧
      verdictFrom pieces defs (exportsOf providers done) clients = none := by
  induction providers generalizing done with
  | nil => simp [verdictFrom, exportsOf]
  | cons f fs ih =>
    simp only [List.cons_append, verdictFrom]
    split
    · simp
    · split
      · simp
      · exact ih _

/-- Substitute a separately proved prefix even in a different linked world. -/
theorem substitute (pieces : List Piece) (defs : List Def) (old fresh clients : List Fn)
    (original : verdictAll pieces defs (old ++ clients) = none)
    (agree : exportsOf fresh [] = exportsOf old [])
    (supply : verdictAll pieces defs fresh = none) :
    verdictAll pieces defs (fresh ++ clients) = none := by
  apply (cut pieces defs [] fresh clients).mpr
  rw [agree]
  exact ⟨supply, ((cut pieces defs [] old clients).mp original).2⟩

/-- Decisions of the two parties suffice. The common verdict supplies
both the one-execution guarantee and trace agreement in the new world. -/
theorem deliver (world : List Program) (pieces : List Piece) (defs : List Def)
    (premises : List (String × Contract)) (suppliers clients delivered : List Fn)
    (caller : verdictFrom pieces defs premises clients = none)
    (supplier : verdictAll pieces defs suppliers = none)
    (contracts : exportsOf suppliers [] = premises)
    (exactJob : delivered = suppliers ++ clients) (link : Linked world delivered) :
    verdictAll pieces defs delivered = none ∧
      ∀ f ∈ delivered, ∃ p, findProgram world f.name = some p ∧
        Meets world pieces f.contract defs p ∧
        ∀ a b : State,
          Loaded pieces a → f.contract.clear world pieces a → f.contract.pre p a →
          Loaded pieces b → f.contract.clear world pieces b → f.contract.pre p b →
          f.contract.traceAgree defs a b →
          ∀ x y, EndsP world p a.plain x → EndsP world p b.plain y → x.trace = y.trace := by
  have ok : verdictAll pieces defs delivered = none := by
    rw [exactJob]
    apply (cut pieces defs [] suppliers clients).mpr
    rw [contracts]
    exact ⟨supplier, caller⟩
  refine ⟨ok, ?_⟩
  intro f m
  obtain ⟨p, hp, meets⟩ := verify_all_sound world pieces defs delivered link ok f m
  obtain ⟨q, hq, trace⟩ := verify_all_trace world pieces defs delivered link ok f m
  rw [hp] at hq
  cases hq
  exact ⟨p, hp, meets, trace⟩

/-- The model programs lie at the observed relative offsets. This is
not a claim that a particular loader has placed them there. -/
def place (f : Fn) (off : Nat) : Program := ⟨f.name, 4096 + off, f.code⟩

theorem placement (a b : Fn) (off : Nat) (apart : a.name ≠ b.name)
    (ha : (place a off).fits) (hb : (place b 0).fits) :
    Linked [place b 0, place a off] [a,b] := by
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨place f off, by simp [findProgram, place, Ne.symm apart], rfl, ha⟩
  · exact ⟨place f 0, by simp [findProgram, place], rfl, hb⟩

end Substitution

#print axioms Substitution.cut
#print axioms Substitution.substitute
#print axioms Substitution.deliver
#print axioms Substitution.placement

/-! Experimental replay. Compare whole decoded functions, including
instruction bindings, contracts, places, features and proof items.
The table's expressions contain lists of expressions. Decide equality
for these two types by mutual structural recursion. -/
deriving instance DecidableEq for Ode.Kind
deriving instance DecidableEq for Ode.Ensure
deriving instance DecidableEq for Ode.EnsureW
deriving instance DecidableEq for Ode.StackBits
deriving instance DecidableEq for Ode.ValArraySpec
deriving instance DecidableEq for Ode.Contract
deriving instance DecidableEq for Ode.Arithmetic.Step
deriving instance DecidableEq for Ode.Item

mutual
  def exprEq (x y : Expr) : Decidable (x = y) := by
    cases x <;> cases y <;> try (apply isFalse; intro h; contradiction)
    · rw [Expr.number.injEq]; infer_instance
    · rw [Expr.name.injEq]; infer_instance
    · rw [Expr.lane.injEq]; infer_instance
    · rename_i a xs b ys
      rw [Expr.call.injEq]
      letI := exprsEq xs ys
      infer_instance
  def exprsEq (x y : List Expr) : Decidable (x = y) := by
    cases x <;> cases y <;> try (apply isFalse; intro h; contradiction)
    · exact isTrue rfl
    · rename_i a xs b ys
      rw [List.cons.injEq]
      letI := exprEq a b
      letI := exprsEq xs ys
      infer_instance
end

local instance : DecidableEq Expr := exprEq
deriving instance DecidableEq for Ode.Stmt
deriving instance DecidableEq for Ode.Instr
deriving instance DecidableEq for Ode.PlaceLanes
deriving instance DecidableEq for Ode.PlaceCell
deriving instance DecidableEq for Ode.Place
deriving instance DecidableEq for Ode.Check
deriving instance DecidableEq for Ode.Fn

open Substitution

local instance (p : Program) : Decidable p.fits := by unfold Program.fits; infer_instance

private def loadJob (tab : MachineTable) (st pf : String) (only : Option String) : IO Job := do
  let read (job : Job) (proof : Bool) (path : String) : IO Job := do
    let lines := (← IO.FS.readFile path).splitOn "\n"
    IO.ofExcept (lines.foldlM (Job.line tab proof) job)
  let first ← read {} false st
  let job ← IO.ofExcept (← read first true pf).finishChecked
  IO.ofExcept (job.checkSections only)
  unless job.pieces.isEmpty && job.defs.isEmpty do throw (IO.userError "expected scalar example")
  return job

-- To emit this line the branch below must supply a proof of the full
-- verdict. No evaluation of that verdict is needed in this pass.
private def record (tag : String) (off : Nat) (fs : List Fn)
    (_ : verdictAll [] [] fs = none) : IO Unit :=
  IO.println s!"closed {tag} {off} {fs.length}"

private def bindOne (tab : MachineTable) (dir tag : String) (off : Nat)
    (a b : Fn) (caller : verdictFrom [] [] [(a.name, a.contract)] [b] = none) : IO Unit := do
  let supplied ← loadJob tab (dir ++ "/x.statement") (dir ++ "/x.proof") none
  let [f] := supplied.fns | throw (IO.userError "expected one supplier")
  let pair ← loadJob tab (dir ++ "/quad.statement") (dir ++ "/raw.proof") none
  if h : exportsOf [f] [] = [(a.name, a.contract)] ∧ pair.fns = [f,b] ∧
      f.name ≠ b.name ∧ (place f off).fits ∧ (place b 0).fits then
    if ok : verdictAll [] [] [f] = none then
      have link : Linked [place b 0, place f off] pair.fns := by
        rw [h.2.1]
        exact placement f b off h.2.2.1 h.2.2.2.1 h.2.2.2.2
      have both := deliver _ [] [] _ [f] [b] pair.fns caller ok h.1 h.2.1 link
      record tag off pair.fns both.1
    else throw (IO.userError "supplier proof failed")
  else throw (IO.userError "binding or decoded job differs")

private def trial (table arch dep name root directory : String) (off : Nat) : IO Unit := do
  let tab ← IO.ofExcept (readTable (← IO.FS.readFile table))
  let path := root ++ "/" ++ arch ++ "/caller."
  let job ← loadJob tab (path ++ "statement") (path ++ "proof") (some name)
  let [a,b] := job.fns | throw (IO.userError "expected declaration and caller")
  unless a.name == dep && b.name == name && a.code.isEmpty && a.proof.isEmpty do
    throw (IO.userError "caller inputs")
  if ok : verdictFrom [] [] [(a.name, a.contract)] [b] = none then
    IO.println ("caller " ++ arch)
    for how in ["sum", "shift"] do
      let tag := how ++ "/" ++ arch
      bindOne tab (directory ++ "/" ++ tag) tag off a b ok
  else throw (IO.userError "conditional proof failed")

def main (args : List String) : IO Unit := do
  let [dep, name, root, directory] := args | throw (IO.userError "expected DEP NAME CALLERS PAIRS")
  trial "../core/x86.tab" "x86_64" dep name root directory 32
  trial "../arm64/arm64.tab" "arm64" dep name root directory 48
