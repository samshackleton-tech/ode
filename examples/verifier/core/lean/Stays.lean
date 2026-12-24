import Aside
/-!
# What an operation leaves alone

An operation changes words of the path that is followed, and the reason to refuse; not the loop's mark, and nothing of the paths put aside.
-/

namespace OdeVerify

structure Stays (a b : List Nat) : Prop where
  tab : Tab b
  rest : ∀ i, 128 ≤ i → i ≠ 904 → words.at b i = words.at a i
  loop : words.at b 2 = words.at a 2

section
variable {a b : List Nat}

theorem Stays.refl (ta : Tab a) : Stays a a := ⟨ta, fun _ _ _ => rfl, rfl⟩
theorem Stays.trans {c : List Nat} (h : Stays a b) (h' : Stays b c) : Stays a c :=
  ⟨h'.tab, fun i h1 h2 => by rw [h'.rest i h1 h2, h.rest i h1 h2], by rw [h'.loop, h.loop]⟩

theorem Stays.put (h : Stays a b) {i : Nat} (hi : i < 128 ∨ i = 904) (h2 : i ≠ 2) (v : Nat) : Stays a (words.put b i v) :=
  h.trans ⟨h.tab.put (by omega) v, fun j h1 h3 => by rw [at_put h.tab (by omega), ite_eq_right (by omega)], by rw [at_put h.tab (by omega), ite_eq_right (by omega)]⟩

theorem Stays.set (h : Stays a b) {i : Nat} (hi : i < 64) (v : Nat) : Stays a (cfg_verify.set b i v) := by
  unfold cfg_verify.set cfg_verify.REG; exact h.put (by omega) (by omega) v
theorem Stays.noFlags (h : Stays a b) : Stays a (cfg_verify.no_flags b) := by unfold cfg_verify.no_flags cfg_verify.RIGHT; exact h.put (by omega) (by omega) 0
theorem Stays.fail (h : Stays a b) (why : Nat) : Stays a (cfg_verify.fail b why) := by unfold cfg_verify.fail cfg_verify.WHY; exact h.put (by omega) (by omega) why
theorem Stays.setNew (h : Stays a b) {i : Nat} (hi : i < 64) (c : Nat) : Stays a (cfg_verify.set_new b i c) := by
  unfold cfg_verify.set_new; dsimp only [cfg_verify.NEXT]; split
  · exact h.fail _
  · exact (h.set hi _).put (by omega) (by omega) _
theorem Stays.learn (h : Stays a b) (v p u q : Nat) : Stays a (facts.learn b v p u q) := by
  have n : ∀ i, 128 ≤ i ∨ i = 2 → NoFact i := fun i hi => by unfold NoFact; omega
  exact h.trans ⟨h.tab.learn _ _ _ _, fun i h1 _ => at_learn h.tab _ _ _ _ (n i (.inl h1)), at_learn h.tab _ _ _ _ (n 2 (.inr rfl))⟩
theorem Stays.suppose (h : Stays a b) (kind v u : Nat) : Stays a (facts.suppose b kind v u) := by
  have n : ∀ i, 128 ≤ i ∨ i = 2 → NoFact i := fun i hi => by unfold NoFact; omega
  exact h.trans ⟨h.tab.suppose _ _ _, fun i h1 _ => at_suppose h.tab _ _ _ (n i (.inl h1)), at_suppose h.tab _ _ _ (n 2 (.inr rfl))⟩

theorem Stays.newSlots (h : Stays a b) {i n : Nat} (hn : i + n ≤ 32) : Stays a (cfg_verify.new_slots_n b i n) := by
  induction n with
  | zero => rw [new_slots_zero]; exact h
  | succ n ih => rw [new_slots_succ]; exact (ih (by omega)).setNew (by omega) 0
theorem Stays.lose (h : Stays a b) (mach : Nat) {n : Nat} (hn : n ≤ 32) : Stays a (cfg_verify.lose_n b mach n) := by
  induction n with
  | zero => rw [lose_zero]; exact h
  | succ n ih =>
    rw [lose_succ]; split
    · exact ih (by omega)
    · exact (ih (by omega)).setNew (by omega) 0

theorem Stays.addNumber (h : Stays a b) {d : Nat} (hd : d < 32) (sub v k : Nat) : Stays a (cfg_verify.add_number b sub d v k) := by
  have s : d < 64 := by omega
  unfold cfg_verify.add_number; dsimp only
  (repeat' split) <;> first | with_reducible exact h.set s _ | with_reducible exact h.setNew s _
theorem Stays.addCell (h : Stays a b) {d : Nat} (hd : d < 32) (sub v u : Nat) : Stays a (cfg_verify.add_cell b sub d v u) := by
  have s : d < 64 := by omega
  unfold cfg_verify.add_cell; dsimp only
  (repeat' split) <;> first | with_reducible exact ((h.setNew s _).learn _ _ _ _).learn _ _ _ _ | with_reducible exact h.setNew s _

theorem v_no {op x y z : Nat} {cal : List Nat} (h : op ≠ 1 ∧ op ≠ 3 ∧ op ≠ 6 ∧ op ≠ 7 ∧ op ≠ 8) (h' : op ≠ 9 ∧ op ≠ 10 ∧ op ≠ 12 ∧ op ≠ 13 ∧ op ≠ 14 ∧ op ≠ 15)
    (h'' : op ≠ 16 ∧ op ≠ 17 ∧ op ≠ 23 ∧ op ≠ 24) (h''' : op ≠ 25 ∧ op ≠ 26 ∧ op ≠ 27 ∧ op ≠ 28 ∧ op ≠ 29) : cfg_verify.step_plain a op x y z cal = cfg_verify.fail a 5 := by
  unfold cfg_verify.step_plain; simp only [*, or_self, ↓reduceIte]

/-- **What `step_plain` leaves alone.** -/
theorem stays_plain (ta : Tab a) (op x y z : Nat) (cal : List Nat) : Stays a (cfg_verify.step_plain a op x y z cal) := by
  have d : x % 32 < 32 := Nat.mod_lt _ (by decide)
  have s : x % 32 < 64 := by omega
  have h := Stays.refl ta
  have add : ∀ sub v u, Stays a (cfg_verify.step_add a sub (x % 32) v u) := fun sub v u => by
    unfold cfg_verify.step_add; dsimp only
    split
    · exact h.noFlags.set s _
    split
    · exact h.noFlags.addNumber d _ _ _
    split
    · exact h.noFlags.addNumber d _ _ _
    · exact h.noFlags.addCell d _ _ _
  have cmp : ∀ v u, Stays a (cfg_verify.step_compare a v u) := fun v u => by
    unfold cfg_verify.step_compare cfg_verify.LEFT cfg_verify.RIGHT; exact (h.put (by omega) (by omega) v).put (by omega) (by omega) u
  have bits : ∀ op v u, Stays a (cfg_verify.step_bits a op (x % 32) v u) := fun op v u => by
    unfold cfg_verify.step_bits; dsimp only
    split
    · exact h.noFlags.set s _
    split
    · exact h.noFlags.setNew s _
    split
    · exact h.noFlags.set s _
    split
    · exact h.noFlags.set s _
    · exact h.noFlags.set s _
  by_cases c : op = 1; · subst c; rw [v1]; exact h.set s _
  by_cases c : op = 3; · subst c; rw [v3]; exact h.set s _
  by_cases c : op = 6; · subst c; rw [v6]; exact bits _ _ _
  by_cases c : op = 7; · subst c; rw [v7]; exact bits _ _ _
  by_cases c : op = 8; · subst c; rw [v8]; exact bits _ _ _
  by_cases c : op = 9
  · subst c; rw [v9]; unfold cfg_verify.step_select; dsimp only
    split; · exact h.fail _
    split; · exact h.set s _
    split; · exact h.set s _
    split
    · exact h.setNew s _
    · exact h.setNew s _
  by_cases c : op = 10; · subst c; rw [v10]; exact cmp _ _
  by_cases c : op = 12
  · subst c; rw [v12]; unfold cfg_verify.step_push; dsimp only [cfg_verify.SP, cfg_verify.STACK, cfg_verify.SLOT]
    split
    · exact h.fail _
    · exact (h.set (by omega) _).put (by omega) (by omega) _
  by_cases c : op = 13
  · subst c; rw [v13]; unfold cfg_verify.step_pop; dsimp only [cfg_verify.SP]
    split
    · exact h.fail _
    · exact (h.set s _).put (by omega) (by omega) _
  by_cases c : op = 14
  · subst c; rw [v14]; unfold cfg_verify.step_store; dsimp only [cfg_verify.SP, cfg_verify.SLOT]
    split
    · exact h.fail _
    · exact h.set (by omega) _
  by_cases c : op = 15
  · subst c; rw [v15]; unfold cfg_verify.step_load; dsimp only [cfg_verify.SP]
    split
    · exact h.fail _
    · exact h.set s _
  by_cases c : op = 16
  · subst c; rw [v16]; unfold cfg_verify.step_down; dsimp only [cfg_verify.SP, cfg_verify.STACK, cfg_verify.SLOT]
    split
    · exact h.fail _
    · exact ((h.newSlots (by omega)).put (by omega) (by omega) _).noFlags
  by_cases c : op = 17
  · subst c; rw [v17]; unfold cfg_verify.step_up; dsimp only [cfg_verify.SP]
    split
    · exact h.fail _
    · exact (h.put (by omega) (by omega) _).noFlags
  by_cases c : op = 23
  · subst c; rw [v23]; unfold cfg_verify.step_call; dsimp only
    split; · exact h.fail _
    split; · exact h.fail _
    exact ((h.lose _ (by omega)).set (by omega) _).noFlags
  by_cases c : op = 24; · subst c; rw [v24]; exact cmp _ _
  by_cases c : op = 25; · subst c; rw [v25]; exact add _ _ _
  by_cases c : op = 26; · subst c; rw [v26]; exact add _ _ _
  by_cases c : op = 27; · subst c; rw [v27]; exact add _ _ _
  by_cases c : op = 28; · subst c; rw [v28]; exact add _ _ _
  by_cases c : op = 29; · subst c; rw [v29]; exact h
  rw [v_no (by omega) (by omega) (by omega) (by omega)]
  exact h.fail _

end

end OdeVerify
