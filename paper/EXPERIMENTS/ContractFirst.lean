import Reader
import SoundTop

/-! Prove a caller before anyone supplies the program it calls.
The first declaration has only a name and contract. It contributes
nothing to the list of implementations passed to `verdictFrom`. -/
namespace ContractFirst
open Ode

def demand (arm : Bool) : Contract :=
  { args := [("a0", .number)], arm64 := arm, bounds := [("a0", 2^63)],
    returns := some (.bin "+" (.name "a0") (.name "a0")), stack := 0, hidden := ["a0"] }

def goal (arm : Bool) (limit : Nat) : Contract :=
  { args := [("a0", .number)], arm64 := arm, bounds := [("a0", limit)],
    returns := some (.bin "*" (.num 4) (.name "a0")), stack := 16, hidden := ["a0"] }

abbrev offer (arm : Bool) := goal arm (2^62)

def input (arm : Bool) (s : State) : Nat := s.reg (if arm then 0 else 7)

theorem twice {arm : Bool} {s t : State} (post : (demand arm).post [] s t) :
    t.reg 0 = input arm s + input arm s := by
  have v := post.2.2.2.2.1 _ rfl
  have e : Value [] ((demand arm).env s) (.bin "+" (.name "a0") (.name "a0"))
      (.int (↑(input arm s) + ↑(input arm s))) := ⟨2, by cases arm <;> rfl⟩
  have h : (↑(t.reg 0) : Int) = ↑(input arm s) + ↑(input arm s) := Val.int.inj (v.unique e)
  omega

theorem four {arm : Bool} {limit : Nat} {s t : State} (post : (goal arm limit).post [] s t) :
    t.reg 0 = 4 * input arm s := by
  have v := post.2.2.2.2.1 _ rfl
  have e : Value [] ((goal arm limit).env s) (.bin "*" (.num 4) (.name "a0"))
      (.int (4 * ↑(input arm s))) := ⟨2, by cases arm <;> rfl⟩
  have h : (↑(t.reg 0) : Int) = 4 * ↑(input arm s) := Val.int.inj (v.unique e)
  omega

/-- At the first extra input the second argument fails the import bound
and the mathematical return cannot fit in the result register. -/
theorem boundary (arm : Bool) (s : State) (h : input arm s = 2^62) :
    ¬ input arm s + input arm s < 2^63 ∧ ∀ t, ¬ (goal arm (2^62+1)).post [] s t := by
  constructor
  · omega
  · intro t post
    have small := post.2.2.2.2.2.1 0
    have eq := four post
    unfold M64 at small
    omega

deriving instance DecidableEq for Ode.Kind
deriving instance DecidableEq for Ode.Ensure
deriving instance DecidableEq for Ode.EnsureW
deriving instance DecidableEq for Ode.StackBits
deriving instance DecidableEq for Ode.ValArraySpec
deriving instance DecidableEq for Ode.Contract

def conditional (a b : Fn) : Option String := verdictFrom [] [] [(a.name, a.contract)] [b]

def accepts (job : Job) (arm : Bool) (dep name : String) : Bool :=
  job.defs.isEmpty && job.pieces.isEmpty &&
  match job.fns with
  | [a, b] => a.code.isEmpty && a.proof.isEmpty && a.places.isEmpty && a.checks.isEmpty &&
      decide (a.name = dep ∧ a.contract = demand arm ∧ b.name = name ∧ b.contract = offer arm) &&
      (conditional a b).isNone
  | _ => false

/-- Only the contract, not the supplier's instructions or decisions, occurs
in the premise. The eventual world must contain the programs by name. -/
theorem caller (job : Job) (arm : Bool) (dep name : String) (ok : accepts job arm dep name = true) :
    ∃ a b, job.fns = [a,b] ∧ a.code = [] ∧ a.proof = [] ∧ a.name = dep ∧ a.contract = demand arm ∧
      b.name = name ∧ b.contract = offer arm ∧ conditional a b = none ∧
      ∀ world, Linked world [b] →
        (∃ q, findProgram world dep = some q ∧ q.fits ∧ Meets world [] (demand arm) [] q) →
        ∃ p, findProgram world name = some p ∧ p.code = b.code ∧
          ∀ s, Loaded [] s → (offer arm).clear world [] s → (offer arm).pre p s →
            RunsPlain world ((offer arm).perm [] s) p
              (fun t => (offer arm).post [] s t ∧ t.reg 0 = 4 * input arm s) s := by
  unfold accepts at ok
  simp only [Bool.and_eq_true, List.isEmpty_iff] at ok
  have sel := ok.2
  split at sel
  next a b pair =>
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, Option.isNone_iff_eq_none] at sel
    obtain ⟨⟨⟨⟨⟨code, cert⟩, _⟩, _⟩, da, ca, db, cb⟩, pass⟩ := sel
    refine ⟨a, b, pair, code, cert, da, ca, db, cb, pass, ?_⟩
    intro world link supplied
    subst dep name
    rw [← ca] at supplied
    have sound := verdictFrom_sound world [] [] [b] [(a.name, a.contract)] (by
      intro n c lookup
      rw [List.lookup_cons] at lookup
      split at lookup
      next eq =>
        have e : n = a.name := by simpa using eq
        cases lookup
        rw [e]
        exact supplied
      next => cases lookup) link pass b (List.mem_cons_self ..)
    obtain ⟨p, fp, matchCode, _⟩ := link b (List.mem_cons_self ..)
    obtain ⟨q, fq, meets⟩ := sound
    rw [fp] at fq
    cases fq
    rw [cb] at meets
    exact ⟨p, fp, matchCode, fun s l c pre =>
      runsPlain_mono (fun t post => ⟨post, four post⟩) (meets s l c pre)⟩
  next => contradiction

end ContractFirst

#print axioms ContractFirst.twice
#print axioms ContractFirst.four
#print axioms ContractFirst.boundary
#print axioms ContractFirst.caller

/-! Read the two caller jobs. These tests, including the file and table
readers, are outside the soundness theorem. -/
open Ode ContractFirst

private def readJob (table : MachineTable) (dir : String) : IO Job := do
  let read (job : Job) (proof : Bool) (ext : String) : IO Job := do
    let lines := (← IO.FS.readFile (dir ++ "/caller." ++ ext)).splitOn "\n"
    IO.ofExcept (lines.foldlM (Job.line table proof) job)
  let job ← read {} false "statement"
  let whole ← read job true "proof"
  IO.ofExcept whole.finishChecked

private def trial (table : String) (arm : Bool) (dir dep name : String) : IO Unit := do
  let tab ← IO.ofExcept (readTable (← IO.FS.readFile table))
  let job ← readJob tab dir
  let [a,b] := job.fns | throw (IO.userError "expected a contract and a caller")
  unless accepts job arm dep name do throw (IO.userError "conditional proof failed")
  IO.println s!"conditional {name} on {dep} {b.code.length} {b.proof.length}"
  let wrong (why : String) (outcome : Option String) (reason : String) : IO Unit := do
    let some msg := outcome | throw (IO.userError why)
    unless msg.startsWith reason && msg.endsWith ("in " ++ name) do throw (IO.userError msg)
    IO.println ("control " ++ why)
  let arithmetic := "refused: a proof of arithmetic does not show"
  let missing := "refused: a call of " ++ dep ++ ", which is not a function shown before"
  wrong "absent" (verdictAll [] [] [b]) missing
  wrong "other-name" (conditional {a with name := dep ++ "x"} b) missing
  wrong "stack" (conditional {a with contract := {a.contract with stack := 1}} b)
    "refused: a call needs more stack"
  wrong "wide" (conditional a {b with contract := goal arm (2^62+1)}) arithmetic
  let .proof (r :: rs) steps :: rest := b.proof | throw (IO.userError "expected arithmetic")
  wrong "premise" (conditional a {b with proof := .proof rs steps :: rest}) arithmetic
  let bad := {r with constant := r.constant + 1}
  wrong "row" (conditional a {b with proof := .proof (bad :: rs) steps :: rest}) arithmetic
  wrong "short" (conditional a {b with proof := b.proof.dropLast}) "need entail"
  -- Both alterations still pass the deduction. Neither matches the commission.
  let alt := {a with contract := {a.contract with returns := some (.bin "*" (.num 2) (.name "a0"))}}
  let loose := {b with contract := {b.contract with hidden := []}}
  for (x,y) in [(alt,b), (a,loose)] do
    unless (conditional x y).isNone do throw (IO.userError "expected valid alternate deduction")
    if accepts {job with fns := [x,y]} arm dep name then throw (IO.userError "alternate contract")
  if accepts job (!arm) dep name || accepts job arm name dep then throw (IO.userError "binding")
  IO.println "controls contracts and binding"

def main (args : List String) : IO Unit := do
  let [dep, name, x, a] := args | throw (IO.userError "expected DEP NAME X86_DIR ARM_DIR")
  trial "../core/x86.tab" false x dep name
  trial "../arm64/arm64.tab" true a dep name
