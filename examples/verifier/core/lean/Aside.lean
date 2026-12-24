import Twin
/-!
# Paths put aside

What copying words of the table does, and what one way of a branch leaves behind: the path as it was, and perhaps another one, on
which the condition holds.
-/

namespace OdeVerify

section
variable {a : List Nat}

theorem copy_zero (a : List Nat) (to src : Nat) : cfg_verify.copy_n a to src 0 = a := by rw [cfg_verify.copy_n]; simp
theorem copy_succ (a : List Nat) (to src n : Nat) :
    cfg_verify.copy_n a to src (n + 1) = words.put (cfg_verify.copy_n a to src n) (to + n) (words.at (cfg_verify.copy_n a to src n) (src + n)) := by
  rw [cfg_verify.copy_n]; simp [cfg_verify.copy_one]

theorem tab_copy (ta : Tab a) (to src : Nat) {n : Nat} (h : to + n ≤ 1024) : Tab (cfg_verify.copy_n a to src n) := by
  induction n with
  | zero => rw [copy_zero]; exact ta
  | succ n ih => rw [copy_succ]; exact (ih (by omega)).put (by omega) _

/-- Copying to words that are not among those copied. -/
theorem at_copy (ta : Tab a) {to src n : Nat} (h : to + n ≤ 1024) (d : src + n ≤ to ∨ to + n ≤ src) (j : Nat) :
    words.at (cfg_verify.copy_n a to src n) j = if to ≤ j ∧ j < to + n then words.at a (src + (j - to)) else words.at a j := by
  induction n generalizing j with
  | zero => rw [copy_zero, ite_eq_right (by omega)]
  | succ n ih =>
    rw [copy_succ, at_put (tab_copy ta to src (by omega)) (by omega), Nat.mod_eq_of_lt (at_lt (tab_copy ta to src (by omega)) _),
      ih (by omega) (by omega), ih (by omega) (by omega), ite_eq_right (show ¬(to ≤ src + n ∧ src + n < to + n) by omega)]
    by_cases e : j = to + n
    · subst e; rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · rw [ite_eq_right e]
      by_cases l : to ≤ j ∧ j < to + n
      · rw [ite_eq_left l, ite_eq_left (by omega)]
      · rw [ite_eq_right l, ite_eq_right (by omega)]

/-- The words of the path put aside as number j. -/
abbrev path (a : List Nat) (j : Nat) : Nat → Nat := fun i => words.at a (128 + 128 * j + i)

theorem at_put_aside (ta : Tab a) {to : Nat} (hk : words.at a 907 < 6) (ht : to < W64) (j : Nat) :
    words.at (cfg_verify.put_aside a to) j = if j = 907 then words.at a 907 + 1 else if j = 896 + words.at a 907 then to
      else if 128 + 128 * words.at a 907 ≤ j ∧ j < 128 + 128 * words.at a 907 + 128 then words.at a (j - (128 + 128 * words.at a 907)) else words.at a j := by
  unfold cfg_verify.put_aside
  dsimp only [cfg_verify.TOP, cfg_verify.ASIDE, cfg_verify.GOES_ON]
  rw [ite_eq_right (by omega)]
  have t1 := tab_copy ta (128 + 128 * words.at a 907) 0 (n := 128) (by omega)
  have t2 := t1.put (i := 896 + words.at a 907) (by omega) to
  rw [at_put t2 (by omega), at_put t1 (by omega), at_copy ta (by omega) (by omega), Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (show words.at a 907 + 1 < W64 by omega), Nat.zero_add]

theorem tab_put_aside (ta : Tab a) (to : Nat) : Tab (cfg_verify.put_aside a to) := by
  unfold cfg_verify.put_aside
  dsimp only [cfg_verify.TOP, cfg_verify.ASIDE, cfg_verify.GOES_ON]
  split
  · exact ta.put (by decide) _
  · exact (((tab_copy ta _ 0 (by omega)).put (by omega) _).put (by omega) _)

theorem one_way_tab (ta : Tab a) (hk : words.at a 907 ≤ 6) {kind to : Nat} (ht : to < W64) :
    Tab (cfg_verify.one_way a kind to) ∧ words.at (cfg_verify.one_way a kind to) 907 ≤ 6 := by
  unfold cfg_verify.one_way
  dsimp only [facts.COUNT]
  split
  · exact ⟨ta, hk⟩
  have tb := ta.suppose kind (words.at a cfg_verify.LEFT) (words.at a cfg_verify.RIGHT)
  have b7 : words.at (facts.suppose a kind (words.at a cfg_verify.LEFT) (words.at a cfg_verify.RIGHT)) 907 = words.at a 907 := at_suppose ta _ _ _ (by unfold NoFact; omega)
  have tc := tab_put_aside tb to
  refine ⟨tc.put (by omega) _, ?_⟩
  rw [at_put tc (by omega), ite_eq_right (by omega)]
  by_cases c : words.at a 907 < 6
  · rw [at_put_aside tb (by rw [b7]; exact c) ht, ite_eq_left rfl, b7]; omega
  · unfold cfg_verify.put_aside
    dsimp only [cfg_verify.TOP]
    rw [ite_eq_left (by omega)]
    unfold cfg_verify.fail cfg_verify.WHY
    rw [at_put tb (by omega), ite_eq_right (by omega), b7]; exact hk

/-- What one way of a branch leaves: the words that say something of the paths there were, as they were; and, unless the opposite of `kind` is
shown, one more path, on which `kind` holds. -/
structure Way (a : List Nat) (kind to : Nat) (b : List Nat) : Prop where
  tab : Tab b
  same : ∀ i, (i < 64 ∨ i < 64 + words.at a 3 ∧ i < 128 ∨ 128 ≤ i ∧ i < 128 + 128 * words.at a 907 ∨ 896 ≤ i ∧ i < 896 + words.at a 907 ∨ 905 ≤ i ∧ i ≠ 907) → words.at b i = words.at a i
  way : (facts.shown a (facts.opposite kind) (words.at a 4) (words.at a 5) = 1 ∧ words.at b 907 = words.at a 907) ∨
    (words.at a 907 < 6 ∧ words.at b 907 = words.at a 907 + 1 ∧ words.at b (896 + words.at a 907) = to ∧
      ∀ i, i < 128 → path b (words.at a 907) i = words.at (facts.suppose a kind (words.at a 4) (words.at a 5)) i)

theorem one_way_does (ta : Tab a) {kind to : Nat} (hk : words.at a 907 ≤ 6) (ht : to < W64) (ok : Ok (cfg_verify.one_way a kind to)) :
    Ok a ∧ Way a kind to (cfg_verify.one_way a kind to) := by
  unfold cfg_verify.one_way at *
  dsimp only [cfg_verify.LEFT, cfg_verify.RIGHT, facts.COUNT] at *
  by_cases c : facts.shown a (facts.opposite kind) (words.at a 4) (words.at a 5) = 1
  · rw [ite_eq_left c] at ok ⊢
    exact ⟨ok, ta, fun _ _ => rfl, .inl ⟨c, rfl⟩⟩
  rw [ite_eq_right c] at ok ⊢
  have tb := ta.suppose kind (words.at a 4) (words.at a 5)
  have sb := fun {i} (hi : NoFact i) => at_suppose ta kind (words.at a 4) (words.at a 5) hi
  have mb := suppose_more ta kind (words.at a 4) (words.at a 5)
  have b7 : words.at (facts.suppose a kind (words.at a 4) (words.at a 5)) 907 = words.at a 907 := sb (by unfold NoFact; omega)
  have tc := tab_put_aside tb to
  have ok1 := (ok_put tc (by omega) (by omega)).mp ok
  by_cases h6 : words.at a 907 ≥ 6
  · exfalso
    unfold cfg_verify.put_aside at ok1
    dsimp only [cfg_verify.TOP] at ok1
    rw [b7, ite_eq_left h6] at ok1
    exact fail_not_ok tb (by decide) (by decide) ok1
  have A := at_put_aside tb (to := to) (by rw [b7]; omega) ht
  rw [b7] at A
  have B : ∀ j, words.at (words.put (cfg_verify.put_aside (facts.suppose a kind (words.at a 4) (words.at a 5)) to) 3 (words.at a 3)) j =
      if j = 3 then words.at a 3 else words.at (cfg_verify.put_aside (facts.suppose a kind (words.at a 4) (words.at a 5)) to) j := fun j => by
    rw [at_put tc (by omega), Nat.mod_eq_of_lt (at_lt ta _)]
  refine ⟨?_, tc.put (by omega) _, fun i hi => ?_, .inr ⟨by omega, ?_, ?_, fun i hi => ?_⟩⟩
  · have : words.at (facts.suppose a kind (words.at a 4) (words.at a 5)) 904 = 0 := by
      unfold Ok at ok1; rw [A] at ok1; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at ok1; exact ok1
    rw [sb (by unfold NoFact; omega)] at this; exact this
  · rw [B]
    by_cases e : i = 3
    · rw [ite_eq_left e, e]
    rw [ite_eq_right e, A, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases n : NoFact i
    · exact sb n
    · have l : 64 ≤ i ∧ i < 128 := by unfold NoFact at n; omega
      have := mb.old (i - 64) (by omega) (by omega)
      rwa [show 64 + (i - 64) = i by omega] at this
  · rw [B, ite_eq_right (by omega), A, ite_eq_left rfl]
  · rw [B, ite_eq_right (by omega), A, ite_eq_right (by omega), ite_eq_left rfl]
  · show words.at _ _ = _
    rw [B, ite_eq_right (by omega), A, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

end

end OdeVerify
