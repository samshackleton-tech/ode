import TraceCover

/-! Two arbitrary subsets of a word domain, without an interval assumption. -/
namespace LengthCases
open TraceCover

variable {m : Nat} {a : Bool → Nat → Prop}

def lengths (m : Nat) (a : Bool → Nat → Prop) : Family Nat Bool Unit :=
  ⟨(· < m), fun _ => (), a⟩

def Apart (m : Nat) (a : Bool → Nat → Prop) :=
  ∀ i, a i 0 → ∀ n, n < m → a i n → n ≤ 1

def Exact (m : Nat) (a : Bool → Nat → Prop) (i : Bool) :=
  ∀ n, n < m → (a i n ↔ n < 2) ∧ (a (!i) n ↔ 1 ≤ n)

theorem unique (wide : 2 < m) (sep : Apart m a) (c : Connected (lengths m a)) :
    ∃ i, Exact m a i := by
  obtain ⟨i,h⟩ := c.covers (x := 0) (show 0 < m by omega)
  have small := sep i h.2
  have side (n : Nat) (hn : n < m) (big : 1 < n) : (lengths m a).inCase (!i) n := by
    obtain ⟨j,yes⟩ := c.covers (x := n) hn
    have ne : j ≠ i := by
      rintro rfl
      exact (Nat.not_le.mpr big) (small n hn yes.2)
    have e : j = !i := by
      cases j <;> cases i <;> first | rfl | exact (ne rfl).elim
    exact e ▸ yes
  have two := side 2 wide (by decide)
  have nz : ¬a (!i) 0 := fun hz => (by decide : ¬2 ≤ 1) (sep (!i) hz 2 wide two.2)
  obtain ⟨z,l,r,_⟩ := (c 0 2 h.1 wide rfl).cross h two
  have above : z ≠ 0 := by rintro rfl; exact nz r.2
  have below := small z l.1 l.2
  have ez : z = 1 := by omega
  subst z
  refine ⟨i, ?_⟩
  intro n hn
  refine ⟨⟨fun h => Nat.lt_succ_of_le (small n hn h), ?_⟩, ⟨?_, ?_⟩⟩
  · intro lt
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · exact h.2
    · exact l.2
  · intro yes
    have : n ≠ 0 := fun e => nz (e ▸ yes)
    omega
  · intro pos
    by_cases big : 1 < n
    · exact (side n hn big).2
    · have : n = 1 := by omega
      exact this.symm ▸ r.2

/-- This equivalence concerns the restriction and the comparisons only.
It says nothing about finding a proof of either local case. -/
theorem criterion (wide : 2 < m) :
    Apart m a ∧ Connected (lengths m a) ↔ ∃ i, Exact m a i := by
  refine ⟨fun h => unique wide h.1 h.2, ?_⟩
  rintro ⟨i, exactCases⟩
  have which (j : Bool) : j = i ∨ j = !i := by cases i <;> cases j <;> decide
  constructor
  · intro j zero n hn yes
    rcases which j with rfl | eq
    · exact Nat.le_of_lt_succ ((exactCases n hn).1.mp yes)
    · rw [eq] at zero
      have := (exactCases 0 (by omega)).2.mp zero
      omega
  apply (bridge _).mpr
  constructor
  · intro n hn
    have e := exactCases n hn
    by_cases lt : n < 2
    · exact ⟨i,hn,e.1.mpr lt⟩
    · exact ⟨!i,hn,e.2.mpr (by omega)⟩
  intro j _ _ _ _ _
  have both (k : Bool) : (lengths m a).inCase k 1 := by
    have ok : 1 < m := by omega
    refine ⟨ok, ?_⟩
    rcases which k with rfl | eq
    · exact (exactCases 1 ok).1.mpr (by decide)
    · rw [eq]; exact (exactCases 1 ok).2.mpr (by decide)
  exact ⟨1, both j, both (!j), rfl⟩

end LengthCases

#print axioms LengthCases.unique
#print axioms LengthCases.criterion
