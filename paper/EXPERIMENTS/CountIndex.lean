import BitDelivery
import CountClient

/-! Two actual index operations. Characterize all the exact scalar
promises they can share, including proposals for a larger domain. -/
namespace CountIndex
open Ode
open BlakeClient (limit)
open CountClient (quotient required requested)
open BitPromise (AtWord Gives)
open HelperDelivery (High Execution start)

variable {w v : List Program} {arm cpu : Bool} {p q : Program} {d n x : Nat}
  {name : String} {e : SExpr} {s t : State}

/-- Read the reply of any execution at the selected entry within the
promised range. There is no assumption on the implementation language. -/
theorem reply (high : High w) (found : findProgram w name = some p)
    (service : Gives w arm name n e) (below : x < n) (word : x < limit)
    (run : Execution w arm p x s) : AtWord e x (s.reg 0) := by
  obtain ⟨q, hit, fit, _, meets, _⟩ := service
  rw [found] at hit
  cases hit
  obtain ⟨loaded, clear, pre⟩ := BitPromise.available (arm := arm) (d := e) high fit below word
  obtain ⟨u, post, rfl⟩ := runsPlain_endsP (meets _ loaded clear pre) run
  have value := BitPromise.result post
  rw [(HelperDelivery.site _ _ _).1] at value
  exact value

/-- If two executions return different words at x, no common exact
result expression on a prefix containing x can describe both. -/
theorem ceiling (high : High w) (other : High v)
    (first : findProgram w name = some p) (second : findProgram v name = some q)
    (word : x < limit) (left : Execution w arm p x s) (right : Execution v cpu q x t)
    (diff : s.reg 0 ≠ t.reg 0) (a : Gives w arm name n e) (b : Gives v cpu name n e) : n ≤ x := by
  apply Nat.le_of_not_gt
  intro includes
  have u := reply high first a includes word left
  have z := reply other second b includes word right
  exact diff (Int.ofNat_inj.mp (Val.int.inj (u.unique z)))

abbrev spare := limit - 1

/-- The exact two-way test, not just a sufficient interface. -/
def Shared (w v : List Program) (arm cpu : Bool) (name : String) (d : Nat) : Prop :=
  ∀ m f, Gives w arm name m f ∧ Gives v cpu name m f ↔
    m ≤ spare ∧ ∀ i, i < m → AtWord f i (i/d)

theorem frontier (pos : 0 < d) (high : High w) (other : High v)
    (first : findProgram w name = some p) (second : findProgram v name = some q)
    (a : Selected.Entry w [] [] name (required arm d))
    (b : Selected.Entry v [] [] name (required cpu d))
    (left : Execution w arm p spare s) (right : Execution v cpu q spare t)
    (diff : s.reg 0 ≠ t.reg 0) : Shared w v arm cpu name d := by
  intro m f
  have word : spare < limit := by decide
  constructor
  · rintro ⟨u, z⟩
    have bound := ceiling high other first second word left right diff u z
    refine ⟨bound, fun i small => ?_⟩
    have same := (BitPromise.smaller high (e := quotient d) a bound).mp u
    obtain ⟨y, orig, alt⟩ := same i small (Nat.lt_trans (Nat.lt_of_lt_of_le small bound) word)
    have eq : y = i/d := Int.ofNat_inj.mp (Val.int.inj (orig.unique (requested pos i)))
    exact eq ▸ alt
  · rintro ⟨bound, same⟩
    have agree : BitPromise.Agree m (quotient d) f := fun i h _ =>
      ⟨i/d, requested pos i, same i h⟩
    exact ⟨BitPromise.restrict a bound agree, BitPromise.restrict b bound agree⟩

/-- The distinguishing input is a word but the commission excludes it. -/
theorem outside (arm : Bool) (d : Nat) (p : Program) :
    ¬(required arm d).pre p (start arm p spare) := by
  intro legal
  have h := (BitPromise.pre.mp legal).2.2.2.2.1
  rw [(HelperDelivery.site _ _ _).1] at h
  exact Nat.lt_irrefl _ h

/-- The contract speaks only below the boundary. The run at the boundary
comes separately from the instructions, not from that contract. -/
structure Witness (name : String) (d : Nat) where
  arm : Bool
  program : Program
  high : High [program]
  found : findProgram [program] name = some program
  entry : Selected.Entry [program] [] [] name (required arm d)
  state : State
  ran : Execution [program] arm program spare state

theorem pair (a b : Witness name d) (pos : 0 < d) (diff : a.state.reg 0 ≠ b.state.reg 0) :
    Shared [a.program] [b.program] a.arm b.arm name d ∧
    ¬(required a.arm d).pre a.program (start a.arm a.program spare) ∧
    ¬(required b.arm d).pre b.program (start b.arm b.program spare) :=
  ⟨frontier pos a.high b.high a.found b.found a.entry b.entry a.ran b.ran diff,
    outside _ _ _, outside _ _ _⟩

private def observe (tab : MachineTable) (dir name : String) (arm : Bool) (d : Nat) :
    IO (Witness name d) := do
  let ⟨f, leaf⟩ ← BitDelivery.leaf tab dir name (required arm d)
  let p := Substitution.place f 0
  let ⟨placed⟩ ← HelperDelivery.confirm (Reduction.binds [p] [f] = true) "program does not fit"
  have high : High [p] := by simp [High, p, Substitution.place]
  have hit : findProgram [p] name = some p := by simp [← leaf.id, p, findProgram, Substitution.place]
  have link := (Reduction.binds_iff _ _).mp placed
  let run ← HelperDelivery.sample [p] p (start arm p spare) f.code.length
  return ⟨arm, p, high, hit, leaf.provides link, run.state, run.proof⟩

private def report (a b : Witness name d)
    (_ : Shared [a.program] [b.program] a.arm b.arm name d) : IO Unit :=
  IO.println s!"bound {d} {a.arm} {b.arm} {a.state.reg 0} {b.state.reg 0}"

def replay (args : List String) : IO Unit := do
  let [root, block, chunk] := args | throw (IO.userError "expected a directory and two index names")
  for (d, dep) in [(64, block), (1024, chunk)] do
    let ⟨pos⟩ ← HelperDelivery.confirm (0 < d) "zero width"
    let mut direct := #[]
    let mut edge := #[]
    for (arm, arch, table) in CountClient.targets do
      let tab ← IO.ofExcept (readTable (← IO.FS.readFile table))
      let dir := root ++ "/" ++ arch ++ "/" ++ toString d ++ "/"
      let a ← observe tab (dir ++ "direct/") dep arm d
      let b ← observe tab (dir ++ "end/") dep arm d
      unless a.state.reg 0 == spare / d && b.state.reg 0 == spare do
        throw (IO.userError "a reply at the spare word differs from prediction")
      direct := direct.push a
      edge := edge.push b
    for a in direct do
      for b in edge do
        let ⟨diff⟩ ← HelperDelivery.confirm (a.state.reg 0 ≠ b.state.reg 0) "same spare result"
        report a b (pair a b pos diff).1

end CountIndex

#print axioms CountIndex.reply
#print axioms CountIndex.ceiling
#print axioms CountIndex.frontier
#print axioms CountIndex.outside
#print axioms CountIndex.pair
