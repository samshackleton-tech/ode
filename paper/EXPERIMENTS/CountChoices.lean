import CountWrap

/-! Knowing the number of units does not determine which index the
caller sent. Distinguish a numerical choice from a byte of this input. -/
namespace CountChoices
open BlakeCount (count index)
open BlakeClient (limit)
open CountWrap (first)

variable {d n i m : Nat} {choose : Nat → Nat}

def Good (d n i : Nat) : Prop := i < limit-1 ∧ i/d + 1 = count d n

def Fits (d m : Nat) (choose : Nat → Nat) : Prop :=
  ∀ n, n < limit → choose n < m ∧ Good d n (choose n)

def Present (choose : Nat → Nat) : Prop :=
  ∀ n, n < limit → choose n ≤ index n

def start (d n : Nat) := index n / d * d

def stop (d n : Nat) := min (start d n + d) (limit-1)

variable (unit : d = 64 ∨ d = 1024)

include unit

theorem interval : Good d n i ↔ start d n ≤ i ∧ i < stop d n := by
  unfold Good stop start
  rw [BlakeCount.via_index (by omega : 0 < d)]
  rcases unit with rfl | rfl <;> omega

theorem size (small : n < limit) : stop d n - start d n =
    if index n / d = limit / d - 1 then d-1 else d := by
  have legal := (BlakeCount.image (index n)).mp ⟨n, small, rfl⟩
  unfold stop start limit at *
  rcases unit with rfl | rfl <;> split <;> omega

theorem last (small : n < limit) : Good d n (index n) :=
  ⟨(BlakeCount.image _).mp ⟨n, small, rfl⟩, (BlakeCount.via_index (by omega)).symm⟩

theorem inside (small : n < limit) :
    Good d n i ∧ i ≤ index n ↔ start d n ≤ i ∧ i ≤ index n := by
  have bound := (interval unit).mp (last unit small)
  rw [interval unit]; omega

theorem presentSize : index n + 1 - start d n = index n % d + 1 := by
  unfold start
  rcases unit with rfl | rfl <;> omega

/-- All multiples up to the top unit start, and nothing else. -/
theorem starts : (∃ n, n < limit ∧ start d n = i) ↔ i < limit-1 ∧ i % d = 0 := by
  constructor
  · rintro ⟨n, small, rfl⟩
    have legal := (BlakeCount.image (index n)).mp ⟨n, small, rfl⟩
    unfold start
    rcases unit with rfl | rfl <;> omega
  · rintro ⟨low, aligned⟩
    obtain ⟨n, small, eq⟩ := (BlakeCount.image i).mpr low
    refine ⟨n, small, ?_⟩
    unfold start; rw [eq]
    rcases unit with rfl | rfl <;> omega

theorem left : Fits d (first d) (start d) ∧ Present (start d) := by
  have low (n) (small : n < limit) := ((interval unit).mp (last unit small)).1
  refine ⟨?_, low⟩
  intro n small
  have legal := (BlakeCount.image _).mp ⟨n, small, rfl⟩
  refine ⟨?_, ((inside unit small).mpr ⟨Nat.le_refl _, low n small⟩).1⟩
  unfold start first limit at *
  rcases unit with rfl | rfl <;> omega

/-- The input of length k*d+1 is the first nonempty input in unit k. -/
theorem band (k : Nat) (h : k < limit/d) :
    k*d+1 < limit ∧ start d (k*d+1) = k*d ∧ index (k*d+1) = k*d := by
  unfold start index limit at *
  rcases unit with rfl | rfl <;> omega

theorem covers (fit : Fits d m choose) (k : Nat) (h : k < limit/d) :
    choose (k*d+1) / d = k := by
  have ⟨small, _, idx⟩ := band unit k h
  have eq := (fit _ small).2.2
  rw [BlakeCount.via_index (by omega : 0 < d), idx] at eq
  rcases unit with rfl | rfl <;> omega

/-- The smallest possible exclusive bound on indices coincides with the
first failing length for the separate calculation by word addition. -/
theorem minimum : (∃ pick, Fits d m pick) ↔ first d ≤ m := by
  constructor
  · rintro ⟨pick, fit⟩
    have ⟨below, hit⟩ := fit (limit-1) (by decide)
    have low := ((interval unit).mp hit).1
    have final : start d (limit-1) = limit-d := by rcases unit with rfl | rfl <;> decide
    rw [final] at low
    exact Nat.lt_of_le_of_lt low below
  · intro bound
    refine ⟨start d, fun n small => ?_⟩
    obtain ⟨below, good⟩ := (left unit).1 n small
    exact ⟨Nat.lt_of_lt_of_le below bound, good⟩

theorem original : Fits d m index ↔ limit-1 ≤ m := by
  constructor
  · intro fit
    have h := (fit (limit-1) (by decide)).1
    unfold index limit at *; omega
  · intro bound n small
    have h := last unit small
    exact ⟨Nat.lt_of_lt_of_le h.1 bound, h⟩

/-- A plan that chooses a byte of the actual message whenever there is
one must use each unit start. No other particular index is compulsory. -/
theorem forced : (∀ size pick, Fits d size pick → Present pick → ∃ n, n < limit ∧ pick n = i) ↔
    i < limit-1 ∧ i % d = 0 := by
  constructor
  · intro every
    have ok := left unit
    exact (starts unit).mp (every _ _ ok.1 ok.2)
  · rintro ⟨below, multiple⟩ size pick fit present
    have small : i+1 < limit := by omega
    have bounds := (inside unit small).mp ⟨(fit _ small).2, present _ small⟩
    refine ⟨i+1, small, ?_⟩
    unfold start index at bounds
    rcases unit with rfl | rfl <;> omega

/-- Without the extra condition on the message, any particular query
can be avoided. The operation takes a number, not a buffer address. -/
theorem avoid (j : Nat) : ∃ pick, Fits d (limit-1) pick ∧ ∀ n, n < limit → pick n ≠ j := by
  let pick := fun n => if start d n = j then start d n + 1 else start d n
  refine ⟨pick, ?_, ?_⟩
  · intro n small
    have card := size unit small
    have ok : Good d n (pick n) := by
      apply (interval unit).mpr
      unfold pick
      split at card <;> split <;> omega
    exact ⟨ok.1, ok⟩
  · intro n _; unfold pick; split <;> omega

end CountChoices

#print axioms CountChoices.interval
#print axioms CountChoices.size
#print axioms CountChoices.last
#print axioms CountChoices.inside
#print axioms CountChoices.presentSize
#print axioms CountChoices.starts
#print axioms CountChoices.left
#print axioms CountChoices.band
#print axioms CountChoices.covers
#print axioms CountChoices.minimum
#print axioms CountChoices.original
#print axioms CountChoices.forced
#print axioms CountChoices.avoid
