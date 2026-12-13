import BlakeFeed

/-! Count nonempty units by locating the last byte. For the empty
message BLAKE3 still needs one chunk, with one block. -/
namespace BlakeCount
open BlakeClient (limit)

variable {n d : Nat}

def count (d n : Nat) : Nat := max 1 ((n + (d-1)) / d)
def index (n : Nat) : Nat := max n 1 - 1

theorem via_index (pos : 0 < d) : count d n = index n / d + 1 := by
  cases n with
  | zero => simp [count, index, Nat.div_eq_of_lt (show d-1 < d by omega)]
  | succ n =>
    have step : n+1+(d-1) = n+d := by omega
    unfold count index
    rw [step, Nat.add_div_right n pos, show max (n+1) 1 - 1 = n by omega]
    exact Nat.max_eq_right (Nat.succ_pos _)

theorem formula (pos : 0 < d) : count d n = if n = 0 then 1 else (n + (d-1))/d := by
  cases n with
  | zero => simp [via_index pos, index]
  | succ n =>
    rw [via_index pos, show n+1+(d-1) = n+d by omega, Nat.add_div_right n pos]
    simp [index]

theorem image (i : Nat) : (∃ n, n < limit ∧ index n = i) ↔ i < limit-1 := by
  unfold index limit
  constructor
  · rintro ⟨n, small, rfl⟩; omega
  · intro small; exact ⟨i+1, by omega, by omega⟩

theorem fits (pos : 0 < d) (small : n < limit) : count d n < limit := by
  rw [via_index pos]
  have low := (image (index n)).mp ⟨n, small, rfl⟩
  have := Nat.div_le_self (index n) d
  omega

/-- A supplier may offer a relation, including more than one answer or
none. Demand at least one answer at every call, and correctness for all. -/
def Serves (d : Nat) (gives : Nat → Nat → Prop) : Prop :=
  ∀ n, n < limit → (∃ y, gives (index n) y) ∧
    ∀ y, gives (index n) y → y+1 < limit ∧ y+1 = count d n

theorem precise (pos : 0 < d) (gives : Nat → Nat → Prop) :
    Serves d gives ↔ ∀ i, i < limit-1 → ∀ y, gives i y ↔ y = i/d := by
  constructor
  · intro good i small y
    obtain ⟨n, bound, rfl⟩ := (image i).mpr small
    obtain ⟨⟨z, offer⟩, all⟩ := good n bound
    have eq (v : Nat) (h : gives (index n) v) := Nat.succ.inj ((all v h).2.trans (via_index pos))
    exact ⟨eq y, fun h => ((eq z offer).trans h.symm) ▸ offer⟩
  · intro law n small
    have atIndex := law _ ((image _).mp ⟨n, small, rfl⟩)
    refine ⟨⟨_, (atIndex _).mpr rfl⟩, fun y h => ?_⟩
    rw [(atIndex _).mp h, ← via_index pos]
    exact ⟨fits pos small, rfl⟩

/-- Even a final addition modulo the word size leaves no other choice
of answer at a reachable index. The required count is always positive. -/
theorem word {y : Nat} (pos : 0 < d) (small : n < limit) (valid : y < limit) :
    (y+1) % limit = count d n ↔ y = index n / d := by
  have bound := fits pos small
  rw [via_index pos] at bound ⊢
  generalize index n / d = k at bound ⊢
  by_cases h : y+1 < limit
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show y+1 = limit by omega, Nat.mod_self]; omega

/-- Use the same zero case, but perform the rounding addition in a word. -/
def wrapped (d n : Nat) := if n = 0 then 1 else ((n+(d-1)) % limit) / d

theorem wraps (pos : 0 < d) (width : d ≤ limit) (small : n < limit) :
    wrapped d n = if limit-d < n then 0 else count d n := by
  unfold wrapped
  rw [formula pos]
  split
  next zero => rw [ite_eq_right (by omega)]
  next nz =>
    split
    next big =>
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
    next fit => rw [Nat.mod_eq_of_lt (by omega)]

theorem wrong (pos : 0 < d) (width : d ≤ limit) (small : n < limit) :
    wrapped d n ≠ count d n ↔ limit-d < n := by
  rw [wraps pos width small, via_index pos]
  split <;> simp_all

theorem high (unit : d = 64 ∨ d = 1024) (over : limit-d < n) (small : n < limit) :
    count d n = limit/d := by
  unfold count
  unfold limit at *
  rcases unit with rfl | rfl <;> omega

open Blake3 BlakeFeed

theorem blocks (n : Nat) : count 64 n = blockCount n := by simp [count, blockCount]

theorem leaves (key : BlakeTree.CV) (mode : Word) (x : ByteArray) (len : Nat) :
    let nodes := chunks key mode x (count 1024 x.size)
    nodes.size = count 1024 x.size ∧ blake3 key mode x len = output (tree key mode nodes) len := by
  simp [blake3, count, chunks, part]

/-- Count data blocks, not parents or output blocks. -/
theorem together {key mode s x} (ok : Represents key mode s x) :
    count 1024 x.size = s.count+1 ∧
    count 64 x.size = 16*s.count + blockCount s.pending.size := by
  have h := ok.length
  have top := ok.index
  unfold count blockCount
  omega

theorem outputBlocks (n : Nat) : (n+63)/64 = if n = 0 then 0 else count 64 n := by
  unfold count; split <;> omega

end BlakeCount

#print axioms BlakeCount.via_index
#print axioms BlakeCount.formula
#print axioms BlakeCount.image
#print axioms BlakeCount.fits
#print axioms BlakeCount.precise
#print axioms BlakeCount.word
#print axioms BlakeCount.wraps
#print axioms BlakeCount.wrong
#print axioms BlakeCount.high
#print axioms BlakeCount.blocks
#print axioms BlakeCount.leaves
#print axioms BlakeCount.together
#print axioms BlakeCount.outputBlocks
