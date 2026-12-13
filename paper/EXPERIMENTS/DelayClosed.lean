import DelayLocal
import LeastImports

/-! Evaluate the four existing local judgments in the Lean kernel.
No reading of files or execution of IO is involved in these theorems. -/
namespace DelayClosed
open Ode DelayLocal DelayCaller

def symbol := "ode_kevlcaqifccouqank7jshn44jgfddrdmaozpvpgem6rvlp7nhlhq"

-- Ask only the kernel. On failure report the exact judgment below;
-- the general diagnostic would try to evaluate it again in the elaborator.
theorem lowX : check false false symbol = none := by
  first | decide +kernel | fail "the kernel did not establish this local verdict"
theorem highX : check false true symbol = none := by
  first | decide +kernel | fail "the kernel did not establish this local verdict"
theorem lowA : check true false symbol = none := by
  first | decide +kernel | fail "the kernel did not establish this local verdict"
theorem highA : check true true symbol = none := by
  first | decide +kernel | fail "the kernel did not establish this local verdict"

theorem accepted (arm hi : Bool) : check arm hi symbol = none := by
  cases arm <;> cases hi
  · rw [lowX]
  · rw [highX]
  · rw [lowA]
  · rw [highA]

theorem conditional {arm : Bool} {w : List Program} {p : Program}
    (body : p.code = DelayCode.code arm symbol)
    (counter : Selected.Entry w [] [] symbol (count arm)) :
    DelayCover.Service w p (wait arm) :=
  service body counter (accepted arm false) (accepted arm true)

open LeastImports FuturePieces

def replayWith (arm hi : Bool) := single (context arm hi symbol) (DelayProofs.items arm hi)

theorem absent (arm hi : Bool) : replayWith arm hi [] ≠ none := by
  cases arm <;> cases hi <;> (first | decide +kernel | fail "could not prove rejection without the import")

/-- Even with other names in scope the least set consists of exactly
the one count name. Missing answers at other names never matter. -/
theorem least {arm : Bool} {xs : Imports} (hi : Bool)
    (hit : xs.lookup symbol = some (count arm)) (mask : Mask) :
    replayWith arm hi (keep xs mask) = none ↔ mask symbol := by
  let ds := [(symbol, count arm)]
  have original : replayWith arm hi ds = none := accepted arm hi
  have member (name : String) (c : Contract) (seen : ds.lookup name = some c) :
      name = symbol ∧ c = count arm := by
    simp only [ds, List.lookup_cons] at seen
    split at seen
    next h => exact ⟨beq_iff_eq.mp h,(Option.some.inj seen).symm⟩
    next => cases seen
  constructor
  · intro ok
    cases e : mask symbol with
    | true => rfl
    | false =>
      exfalso
      refine absent arm hi (oneStep ?_ original ok)
      intro n a b x y
      obtain ⟨rfl,_⟩ := member n a x
      simp [lookup,e] at y
  · intro yes
    refine oneStep ?_ original original
    intro n a b x y
    obtain ⟨rfl,rfl⟩ := member n a x
    exact ⟨Option.some.inj (x.symm.trans y), by simp [lookup,yes,hit]⟩
where
  oneStep {as_ bs cs : Imports} (same : Joint.Shared as_ bs cs)
      (a : replayWith arm hi as_ = none) (b : replayWith arm hi bs = none) :
      replayWith arm hi cs = none :=
    Joint.function same (context arm hi symbol) (DelayProofs.items arm hi) a b

end DelayClosed

#print axioms DelayClosed.lowX
#print axioms DelayClosed.highX
#print axioms DelayClosed.lowA
#print axioms DelayClosed.highA
#print axioms DelayClosed.conditional
#print axioms DelayClosed.absent
#print axioms DelayClosed.least
