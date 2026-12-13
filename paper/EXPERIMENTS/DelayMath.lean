import BlakeRestore

/-! A handover delay from a chunk-count reply. This argument uses only
the number promised, not how the count is obtained. -/
namespace DelayMath
open BlakeClient (limit)
open BlakeMove (partSize delay wait Recoverable)

def chunks (n : Nat) := if n = 0 then 1 else (n + 1023) / 1024

def expected (n : Nat) :=
  if n = 0 then 0 else if (n-1) % 1024 < 64 then 0 else 1024 - (n-1) % 1024

theorem meaning (n : Nat) : expected n = delay n := by
  unfold expected delay wait partSize
  split
  · split <;> omega
  · split <;> split <;> omega

theorem handover (key : BlakeTree.CV) (mode : Blake3.Word) (n : Nat) (b : ByteArray) :
    Recoverable key mode n b ↔ expected n ≤ b.size := by
  rw [meaning, BlakeRestore.criterion]

theorem distance (n : Nat) : expected n ≤ 960 := by
  unfold expected
  split
  · decide
  · split <;> omega

def base (q : Nat) := (q-1)*1024

def pending (n q : Nat) := n - base q

/-- Valid word arithmetic on a word input, including both arms of the
selection. Do not assume the intermediate byte count is right. -/
def Fits (n q : Nat) :=
  1 ≤ q ∧ q < limit ∧ q-1 < limit ∧ base q < limit ∧ base q ≤ n ∧
    pending n q < limit ∧ pending n q ≤ 1025 ∧ 1025-pending n q < limit

def Works (n q : Nat) := Fits n q ∧ wait (pending n q) = expected n

variable {n q : Nat}

theorem correct (word : n < limit) :
    Works n (chunks n) ∧ pending n (chunks n) = partSize n := by
  have same : pending n (chunks n) = partSize n := by
    unfold pending chunks base partSize; split <;> omega
  refine ⟨?_, same⟩
  unfold Works Fits
  rw [same, meaning, delay]
  unfold partSize base chunks
  unfold limit at word ⊢
  split <;> omega

/-- At the first byte of a later chunk there is also a second way to
obtain zero. This is a property of the arithmetic, not a permission
to substitute a different contract at a call. -/
theorem choices (word : n < limit) : Works n q ↔
    q = chunks n ∨ (1024 < n ∧ n % 1024 = 1 ∧ q+1 = chunks n) := by
  unfold Works Fits
  rw [meaning]
  unfold delay wait partSize pending base chunks
  unfold limit at word ⊢
  split <;> split <;> split <;> omega

theorem exactPending (word : n < limit) :
    Works n q ∧ pending n q ≤ 1024 ↔ q = chunks n := by
  rw [choices word]; unfold pending chunks base
  split <;> omega

/-- All the extra pairs, indexed by their reply. Each reply from 1 to
2^54−1 occurs exactly once in this set. -/
theorem other : n < limit ∧ Works n q ∧ q ≠ chunks n ↔
    1 ≤ q ∧ q < 2^54 ∧ n = 1024*q + 1 := by
  constructor
  · rintro ⟨word, ok, diff⟩
    have := ((choices word).mp ok).resolve_left diff
    unfold chunks at this
    unfold limit at word
    split at this <;> omega
  · rintro ⟨lo, hi, edge⟩
    have word : n < limit := by unfold limit; omega
    refine ⟨word, (choices word).mpr (.inr ?_), ?_⟩ <;>
      unfold chunks <;> split <;> omega

/-- Valid arithmetic with a wrong answer occurs at the other side of
each chunk boundary. The caller thinks there are no pending bytes. -/
theorem wrong : n < limit ∧ Fits n q ∧ ¬ Works n q ↔
    2 ≤ q ∧ q ≤ 2^54 ∧ n = (q-1)*1024 := by
  unfold Works Fits pending base
  rw [meaning]
  unfold limit delay wait partSize
  split <;> split <;> omega

end DelayMath

#print axioms DelayMath.meaning
#print axioms DelayMath.handover
#print axioms DelayMath.distance
#print axioms DelayMath.correct
#print axioms DelayMath.choices
#print axioms DelayMath.exactPending
#print axioms DelayMath.other
#print axioms DelayMath.wrong
