import Definitions
/-!
# Tables and facts

What `put` does to a table; and why what `facts_spec.ode` calls shown is so. A fact is `x ≤ y + c`, for symbols x and y, each of
which stands for a number, `ρ x` and `ρ y`.
-/

namespace OdeVerify

/-! ## A table: 1024 numbers below 2^64 -/

/-- A table has 8192 bytes. -/
structure Tab (t : List Nat) : Prop where
  len : t.length = 8192
  byte : ∀ k, odeGet t k < 256

theorem length_odePut (t : List Nat) (i v : Nat) : (odePut t i v).length = t.length := by
  unfold odePut; split <;> simp

theorem get_odePut (t : List Nat) (i v j : Nat) (h : i < t.length) : odeGet (odePut t i v) j = if j = i then v else odeGet t j := by
  unfold odePut odeGet
  simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : j = i
  · simp [e]
  · simp [e, Ne.symm e]

theorem length_put (t : List Nat) (i v : Nat) : (words.put t i v).length = t.length := by
  simp [words.put, odePuts, length_odePut]

theorem get_put {t : List Nat} (ht : Tab t) {i : Nat} (hi : i < 1024) (v k : Nat) :
    odeGet (words.put t i v) k = if 8 * i ≤ k ∧ k < 8 * i + 8 then v / 256 ^ (k - 8 * i) % 256 else odeGet t k := by
  unfold words.put odePuts
  simp only [List.foldl_cons, List.foldl_nil]
  repeat rw [get_odePut _ _ _ _ (by simp [length_odePut, ht.len]; omega)]
  simp only [Nat.div_div_eq_div_mul, Nat.reduceMul]
  by_cases h : 8 * i ≤ k ∧ k < 8 * i + 8
  · obtain ⟨a, ha, rfl⟩ : ∃ a, a < 8 ∧ k = 8 * i + a := ⟨k - 8 * i, by omega, by omega⟩
    simp only [h, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [h, ↓reduceIte]
    repeat rw [ite_eq_right (by omega)]

theorem Tab.put {t : List Nat} (ht : Tab t) {i : Nat} (hi : i < 1024) (v : Nat) : Tab (words.put t i v) :=
  ⟨by rw [length_put, ht.len], fun k => by
    rw [get_put ht hi]
    split
    · exact Nat.mod_lt _ (by decide)
    · exact ht.byte k⟩

/-- Word j of a table in which word i has been set to v. -/
theorem at_put {t : List Nat} (ht : Tab t) {i : Nat} (hi : i < 1024) (v j : Nat) :
    words.at (words.put t i v) j = if j = i then v % 18446744073709551616 else words.at t j := by
  unfold words.at
  simp only [get_put ht hi]
  by_cases e : j = i
  · subst e
    simp
    omega
  · simp only [e, ↓reduceIte]
    repeat rw [ite_eq_right (by omega)]

theorem at_lt {t : List Nat} (ht : Tab t) (i : Nat) : words.at t i < 18446744073709551616 := by
  have h := ht.byte
  unfold words.at
  have h0 := h (8 * i); have h1 := h (8 * i + 1); have h2 := h (8 * i + 2); have h3 := h (8 * i + 3)
  have h4 := h (8 * i + 4); have h5 := h (8 * i + 5); have h6 := h (8 * i + 6); have h7 := h (8 * i + 7)
  dsimp only
  omega

/-! ## Facts -/

/-- The constants of `facts_spec.ode`, as numbers. -/
macro "numbers" : tactic => `(tactic| dsimp only [facts.ZERO, facts.NONE_ADDED, facts.MOST, facts.COUNT, facts.FACT, facts.STAY, facts.FAR] at *)

/-- What the word `f` says: `x ≤ y + c`. -/
def Says (ρ : Nat → Nat) (f : Nat) : Prop := (ρ (f % 1024) : Int) ≤ ρ ((f / 1024) % 1024) + (f / 1048576 : Nat) - 4398046511104

/-- The facts of a path are true. `w` are the path's words. -/
def Facts (ρ : Nat → Nat) (w : Nat → Nat) : Prop := ∀ k, k < 48 → k < w 3 → Says ρ (w (80 + k))

/-- The number that a cell says. -/
def val (ρ : Nat → Nat) (v : Nat) : Int := ρ (facts.sym v) + facts.num v - 1099511627776

/-- `x KIND y`. -/
def Rel (kind : Nat) (x y : Int) : Prop :=
  (kind = 1 → x = y) ∧ (kind = 2 → x ≠ y) ∧ (kind = 3 → x < y) ∧ (kind = 4 → x ≤ y) ∧ (kind = 5 → y < x) ∧ (kind = 6 → y ≤ x)

theorem least_eq (x y : Nat) : facts.least x y = min x y := by unfold facts.least; split <;> omega

theorem round_zero (d a : List Nat) : facts.round d a 0 = d := by rw [facts.round]; simp
theorem round_succ (d a : List Nat) (n : Nat) : facts.round d a (n + 1) = facts.step (facts.round d a n) a n := by
  rw [facts.round]; simp
theorem rounds_zero (d a : List Nat) (n : Nat) : facts.rounds d a n 0 = d := by rw [facts.rounds]; simp
theorem rounds_succ (d a : List Nat) (n r : Nat) : facts.rounds d a n (r + 1) = facts.round (facts.rounds d a n r) a n := by
  rw [facts.rounds]; simp

/-- What `d` says of the ways from x is so. -/
structure Ways (ρ : Nat → Nat) (x : Nat) (d : List Nat) : Prop where
  tab : Tab d
  so : ∀ y, y < 1024 → words.at d y < 4611686018427387904 → (ρ x : Int) ≤ ρ y + words.at d y - 4398046511104

theorem reach_ways {ρ : Nat → Nat} {x : Nat} {d : List Nat} (h0 : ρ 32 = 0) (hd : Ways ρ x d) {y : Nat} (hy : y < 1024)
    (h : facts.reach d y < 4611686018427387904) : (ρ x : Int) ≤ ρ y + facts.reach d y - 4398046511104 := by
  unfold facts.reach facts.ZERO at *
  rw [least_eq] at *
  have h1 := hd.so y hy
  have h2 := hd.so 32 (by omega)
  rw [h0] at h2
  omega

theorem step_ways {ρ : Nat → Nat} {x : Nat} {d a : List Nat} (h0 : ρ 32 = 0) (ta : Tab a) (hd : Ways ρ x d) (k : Nat)
    (hf : Says ρ (words.at a (80 + k))) : Ways ρ x (facts.step d a k) := by
  unfold facts.step
  dsimp only
  split
  · exact hd
  next h =>
    numbers
    simp only [not_or, Nat.not_le, Nat.not_lt, ge_iff_le] at h
    obtain ⟨⟨hp, hs⟩, hl⟩ := h
    have hr := reach_ways h0 hd (Nat.mod_lt _ (by decide)) hp
    have hy : words.at a (80 + k) / 1024 % 1024 < 1024 := Nat.mod_lt _ (by decide)
    have := at_lt ta (80 + k)
    refine ⟨hd.tab.put hy _, fun y hy' hlt => ?_⟩
    rw [at_put hd.tab hy] at hlt ⊢
    by_cases e : y = words.at a (80 + k) / 1024 % 1024
    · simp only [e, ↓reduceIte] at hlt ⊢
      unfold Says at hf
      have small : (facts.reach d (words.at a (80 + k) % 1024) + words.at a (80 + k) / 1048576 - 4398046511104) % 18446744073709551616 =
          facts.reach d (words.at a (80 + k) % 1024) + words.at a (80 + k) / 1048576 - 4398046511104 := Nat.mod_eq_of_lt (by omega)
      rw [small]
      omega
    · simp only [e, ↓reduceIte] at hlt ⊢
      exact hd.so y hy' hlt

theorem round_ways {ρ : Nat → Nat} {x : Nat} {d a : List Nat} (h0 : ρ 32 = 0) (ta : Tab a) (hd : Ways ρ x d) :
    ∀ n, (∀ k, k < n → Says ρ (words.at a (80 + k))) → Ways ρ x (facts.round d a n)
  | 0, _ => by rw [round_zero]; exact hd
  | n + 1, hf => by
    rw [round_succ]
    exact step_ways h0 ta (round_ways h0 ta hd n fun k hk => hf k (by omega)) n (hf n (by omega))

theorem rounds_ways {ρ : Nat → Nat} {x : Nat} {d a : List Nat} (h0 : ρ 32 = 0) (ta : Tab a) (hd : Ways ρ x d) (n : Nat)
    (hf : ∀ k, k < n → Says ρ (words.at a (80 + k))) : ∀ r, Ways ρ x (facts.rounds d a n r)
  | 0 => by rw [rounds_zero]; exact hd
  | r + 1 => by rw [rounds_succ]; exact round_ways h0 ta (rounds_ways h0 ta hd n hf r) n hf

theorem get_range (f : Nat → Nat) (k : Nat) : odeGet ((odeRange 0 8192).map f) k = if k < 8192 then f k else 0 := by
  unfold odeGet odeRange
  by_cases h : k < 8192 <;> simp [List.getD_eq_getElem?_getD, h, default]

theorem tab_nothing : Tab facts.nothing :=
  ⟨by simp [facts.nothing, odeRange], fun k => by
    unfold facts.nothing facts.far
    rw [get_range]
    split
    · split <;> omega
    · omega⟩

theorem tab_clear : Tab words.clear :=
  ⟨by simp [words.clear, odeRange], fun k => by unfold words.clear words.zero; rw [get_range]; split <;> omega⟩

theorem at_clear (i : Nat) : words.at words.clear i = 0 := by
  have : ∀ k, odeGet words.clear k = 0 := by intro k; unfold words.clear words.zero; rw [get_range]; split <;> rfl
  simp [words.at, this]

theorem at_nothing {y : Nat} (hy : y < 1024) : words.at facts.nothing y = 9223372036854775808 := by
  have get : ∀ k, k < 8192 → odeGet facts.nothing k = if k % 8 = 7 then 128 else 0 := by
    intro k hk
    unfold facts.nothing facts.far
    rw [get_range, ite_eq_left hk]
  unfold words.at
  simp only [get (8 * y) (by omega), get (8 * y + 1) (by omega), get (8 * y + 2) (by omega), get (8 * y + 3) (by omega),
    get (8 * y + 4) (by omega), get (8 * y + 5) (by omega), get (8 * y + 6) (by omega), get (8 * y + 7) (by omega)]
  have h : ∀ a, a < 8 → (8 * y + a) % 8 = a := by intro a ha; omega
  simp [h]

theorem most_sound {ρ : Nat → Nat} {a : List Nat} (h0 : ρ 32 = 0) (ta : Tab a) (ha : Facts ρ (words.at a)) {x y : Nat} (hx : x < 1024)
    (hy : y < 1024) (h : facts.most a x y < 4611686018427387904) : (ρ x : Int) ≤ ρ y + facts.most a x y - 4398046511104 := by
  unfold facts.most at *
  numbers
  have start : Ways ρ x (words.put facts.nothing x 4398046511104) := by
    refine ⟨tab_nothing.put hx _, fun z hz hlt => ?_⟩
    rw [at_put tab_nothing hx] at hlt ⊢
    by_cases e : z = x
    · simp only [e, ↓reduceIte] at hlt ⊢; omega
    · simp only [e, ↓reduceIte, at_nothing hz] at hlt; omega
  have w := rounds_ways h0 ta start (facts.least (words.at a 3) 48)
    (fun k hk => ha k (by rw [least_eq] at hk; omega) (by rw [least_eq] at hk; omega)) (facts.least (words.at a 3) 48)
  generalize facts.rounds (words.put facts.nothing x 4398046511104) a (facts.least (words.at a 3) 48) (facts.least (words.at a 3) 48) = d at *
  rw [least_eq] at h ⊢
  have := reach_ways h0 w hy (by omega)
  omega

theorem sym_lt (v : Nat) : facts.sym v < 1024 := Nat.mod_lt _ (by decide)

/-- What `le` says of two cells is so. -/
theorem le_sound {ρ : Nat → Nat} {a : List Nat} (h0 : ρ 32 = 0) (ta : Tab a) (ha : Facts ρ (words.at a)) {v p u q : Nat}
    (h : facts.le a v p u q = 1) : val ρ v + p ≤ val ρ u + q := by
  unfold facts.le at h
  dsimp only at h
  split at h
  next hc =>
    numbers
    have := most_sound h0 ta ha (sym_lt v) (sym_lt u) hc.1
    have h2 := hc.2
    unfold val
    omega
  · exact absurd h (by decide)

theorem shown_sound {ρ : Nat → Nat} {a : List Nat} (h0 : ρ 32 = 0) (ta : Tab a) (ha : Facts ρ (words.at a)) {kind v u : Nat}
    (h : facts.shown a kind v u = 1) : Rel kind (val ρ v) (val ρ u) := by
  unfold facts.shown at h
  have so := fun {v p u q} => @le_sound ρ a h0 ta ha v p u q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hk <;> subst hk <;> simp at h
  · have h1 := so h.1; have h2 := so h.2; omega
  · by_cases hb : facts.le a v 1 u 0 = 1
    · have := so hb; omega
    · have := so (h hb); omega
  all_goals have := so h; omega

/-- Words that hold no facts. -/
def NoFact (i : Nat) : Prop := i ≠ 3 ∧ (i < 80 ∨ 128 ≤ i)

theorem learn_eq (a : List Nat) (v p u q : Nat) :
    facts.learn a v p u q = a ∨ ∃ f, words.at a 3 < 48 ∧ f < 18446744073709551616 ∧
      (∀ ρ : Nat → Nat, Says ρ f ↔ val ρ v + p ≤ val ρ u + q) ∧ f % 1024 = facts.sym v ∧ f / 1024 % 1024 = facts.sym u ∧
      facts.learn a v p u q = words.put (words.put a (80 + words.at a 3) f) 3 (words.at a 3 + 1) := by
  unfold facts.learn
  dsimp only
  split
  · exact .inl rfl
  next h =>
    right
    numbers
    simp only [not_or, Nat.not_le, Nat.not_lt, ge_iff_le] at h
    obtain ⟨⟨hn, hl⟩, hr⟩ := h
    have hv := sym_lt v
    have hu := sym_lt u
    refine ⟨_, hn, ?_, fun ρ => ?_, ?_, ?_, rfl⟩
    · omega
    · have h1 : (facts.sym v + 1024 * facts.sym u + 1048576 * (4398046511104 + facts.num u + q - (facts.num v + p))) % 1024 = facts.sym v := by omega
      have h2 : (facts.sym v + 1024 * facts.sym u + 1048576 * (4398046511104 + facts.num u + q - (facts.num v + p))) / 1024 % 1024 = facts.sym u := by omega
      have h3 : (facts.sym v + 1024 * facts.sym u + 1048576 * (4398046511104 + facts.num u + q - (facts.num v + p))) / 1048576 =
          4398046511104 + facts.num u + q - (facts.num v + p) := by omega
      unfold Says val
      rw [h1, h2, h3]
      omega
    · omega
    · omega

theorem Tab.learn {a : List Nat} (ta : Tab a) (v p u q : Nat) : Tab (facts.learn a v p u q) := by
  rcases learn_eq a v p u q with h | ⟨f, hn, -, -, -, -, h⟩
  · rw [h]; exact ta
  · rw [h]; exact (ta.put (by omega) _).put (by omega) _

theorem at_learn {a : List Nat} (ta : Tab a) (v p u q : Nat) {i : Nat} (hi : NoFact i) : words.at (facts.learn a v p u q) i = words.at a i := by
  rcases learn_eq a v p u q with h | ⟨f, hn, -, -, -, -, h⟩
  · rw [h]
  · obtain ⟨h3, hr⟩ := hi
    rw [h, at_put (ta.put (by omega) _) (by omega), ite_eq_right h3, at_put ta (by omega), ite_eq_right (by omega)]

/-- What is added to the facts of `w` to make those of `w'`: each new fact is one that `P` holds of. -/
structure More (P : Nat → Prop) (w w' : Nat → Nat) : Prop where
  count : w 3 ≤ w' 3
  old : ∀ k, k < 48 → k < w 3 → w' (80 + k) = w (80 + k)
  new : ∀ k, k < 48 → w 3 ≤ k → k < w' 3 → P (w' (80 + k))

theorem More.refl (P : Nat → Prop) (w : Nat → Nat) : More P w w :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, fun _ _ h1 h2 => absurd h2 (by omega)⟩

theorem More.trans {P : Nat → Prop} {w w' w'' : Nat → Nat} (h : More P w w') (h' : More P w' w'') : More P w w'' :=
  ⟨Nat.le_trans h.count h'.count, fun k hk h1 => by rw [h'.old k hk (Nat.lt_of_lt_of_le h1 h.count), h.old k hk h1], fun k hk h1 h2 => by
    by_cases h3 : k < w' 3
    · rw [h'.old k hk h3]; exact h.new k hk h1 h3
    · exact h'.new k hk (by omega) h2⟩

theorem More.facts {ρ : Nat → Nat} {w w' : Nat → Nat} (h : More (Says ρ) w w') (f : Facts ρ w) : Facts ρ w' := fun k hk h1 => by
  by_cases h2 : k < w 3
  · rw [h.old k hk h2]; exact f k hk h2
  · exact h.new k hk (by omega) h1

/-- `learn` adds at most the one fact, about the symbols of the two cells. -/
theorem learn_more {a : List Nat} (ta : Tab a) (v p u q : Nat) :
    More (fun f => (∀ ρ : Nat → Nat, Says ρ f ↔ val ρ v + p ≤ val ρ u + q) ∧ f % 1024 = facts.sym v ∧ f / 1024 % 1024 = facts.sym u)
      (words.at a) (words.at (facts.learn a v p u q)) := by
  rcases learn_eq a v p u q with h | ⟨f, hn, hf, so, s1, s2, h⟩
  · rw [h]; exact .refl _ _
  · rw [h]
    have t1 := ta.put (i := 80 + words.at a 3) (by omega) f
    refine ⟨?_, fun k hk h1 => ?_, fun k hk h1 h2 => ?_⟩
    · rw [at_put t1 (by omega)]; simp; omega
    · rw [at_put t1 (by omega), ite_eq_right (by omega), at_put ta (by omega), ite_eq_right (by omega)]
    · rw [at_put t1 (by omega)] at h2
      simp only [↓reduceIte] at h2
      rw [at_put t1 (by omega), ite_eq_right (by omega), at_put ta (by omega), ite_eq_left (by omega), Nat.mod_eq_of_lt hf]
      exact ⟨so, s1, s2⟩

theorem learn_facts {ρ : Nat → Nat} {a : List Nat} (ta : Tab a) (f : Facts ρ (words.at a)) {v p u q : Nat} (h : val ρ v + p ≤ val ρ u + q) :
    Facts ρ (words.at (facts.learn a v p u q)) := by
  have m := learn_more ta v p u q
  exact More.facts ⟨m.count, m.old, fun k hk h1 h2 => ((m.new k hk h1 h2).1 ρ).mpr h⟩ f

/-- What `suppose` adds is about the symbols of the two cells, and true if the relation is. -/
theorem suppose_more {a : List Nat} (ta : Tab a) (kind v u : Nat) :
    More (fun f => (∀ ρ : Nat → Nat, Rel kind (val ρ v) (val ρ u) → Says ρ f) ∧
        (f % 1024 = facts.sym v ∨ f % 1024 = facts.sym u) ∧ (f / 1024 % 1024 = facts.sym v ∨ f / 1024 % 1024 = facts.sym u))
      (words.at a) (words.at (facts.suppose a kind v u)) := by
  have one : ∀ {b : List Nat}, Tab b → ∀ v' p' u' q' : Nat, (∀ ρ : Nat → Nat, Rel kind (val ρ v) (val ρ u) → val ρ v' + p' ≤ val ρ u' + q') →
      (facts.sym v' = facts.sym v ∨ facts.sym v' = facts.sym u) → (facts.sym u' = facts.sym v ∨ facts.sym u' = facts.sym u) →
      More (fun f => (∀ ρ : Nat → Nat, Rel kind (val ρ v) (val ρ u) → Says ρ f) ∧
        (f % 1024 = facts.sym v ∨ f % 1024 = facts.sym u) ∧ (f / 1024 % 1024 = facts.sym v ∨ f / 1024 % 1024 = facts.sym u))
        (words.at b) (words.at (facts.learn b v' p' u' q')) := by
    intro b tb v' p' u' q' h h1 h2
    have m := learn_more tb v' p' u' q'
    refine ⟨m.count, m.old, fun k hk a1 a2 => ?_⟩
    obtain ⟨so, s1, s2⟩ := m.new k hk a1 a2
    exact ⟨fun ρ r => (so ρ).mpr (h ρ r), by rw [s1]; exact h1, by rw [s2]; exact h2⟩
  unfold facts.suppose
  split
  next hk =>
    refine More.trans (one ta v 0 u 0 (fun ρ r => ?_) (.inl rfl) (.inr rfl)) (one (ta.learn _ _ _ _) u 0 v 0 (fun ρ r => ?_) (.inr rfl) (.inl rfl))
    · have := r.1 hk; omega
    · have := r.1 hk; omega
  split
  next hk => exact one ta _ _ _ _ (fun ρ r => by have := r.2.2.1 hk; omega) (.inl rfl) (.inr rfl)
  split
  next hk => exact one ta _ _ _ _ (fun ρ r => by have := r.2.2.2.1 hk; omega) (.inl rfl) (.inr rfl)
  split
  next hk => exact one ta _ _ _ _ (fun ρ r => by have := r.2.2.2.2.1 hk; omega) (.inr rfl) (.inl rfl)
  split
  next hk => exact one ta _ _ _ _ (fun ρ r => by have := r.2.2.2.2.2 hk; omega) (.inr rfl) (.inl rfl)
  · exact .refl _ _

theorem Tab.suppose {a : List Nat} (ta : Tab a) (kind v u : Nat) : Tab (facts.suppose a kind v u) := by
  unfold facts.suppose
  split
  · exact (ta.learn _ _ _ _).learn _ _ _ _
  repeat (split; exact ta.learn _ _ _ _)
  exact ta

theorem at_suppose {a : List Nat} (ta : Tab a) (kind v u : Nat) {i : Nat} (hi : NoFact i) :
    words.at (facts.suppose a kind v u) i = words.at a i := by
  unfold facts.suppose
  split
  · rw [at_learn (ta.learn _ _ _ _) _ _ _ _ hi, at_learn ta _ _ _ _ hi]
  repeat (split; rw [at_learn ta _ _ _ _ hi])
  rfl

/-- The opposite of a relation holds exactly where it does not. -/
theorem rel_opposite {kind : Nat} (h1 : 1 ≤ kind) (h6 : kind ≤ 6) (x y : Int) : Rel (facts.opposite kind) x y ↔ ¬ Rel kind x y := by
  have : kind = 1 ∨ kind = 2 ∨ kind = 3 ∨ kind = 4 ∨ kind = 5 ∨ kind = 6 := by omega
  unfold Rel facts.opposite
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

end OdeVerify
