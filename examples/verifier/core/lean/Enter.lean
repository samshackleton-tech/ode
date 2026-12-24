import Loop
/-!
# Into the loop
-/

namespace OdeVerify

section
variable {E : Fn} {pb : List Nat} {head : Nat} {m0 m0' m m' : M} {S : Nat → Prop} {a b : List Nat} {ρ ρ' σ σ' : Nat → Nat}

theorem renew_zero (a pb : List Nat) : cfg_verify.renew_n a pb 0 = a := by rw [cfg_verify.renew_n]; simp
theorem renew_succ (a pb : List Nat) (n : Nat) : cfg_verify.renew_n a pb (n + 1) = cfg_verify.renew (cfg_verify.renew_n a pb n) pb n := by rw [cfg_verify.renew_n]; simp
theorem suppose_zero (a pb : List Nat) : cfg_verify.suppose_n a pb 0 = a := by rw [cfg_verify.suppose_n]; simp
theorem suppose_succ (a pb : List Nat) (n : Nat) : cfg_verify.suppose_n a pb (n + 1) = cfg_verify.suppose_one (cfg_verify.suppose_n a pb n) pb n := by rw [cfg_verify.suppose_n]; simp

theorem mset_reg_self (m : M) {i : Nat} (h : i < 32) : mset m i (m.g i) = m := by
  rw [mset_reg h]; congr; funext j; unfold upd; split
  next e => rw [e]
  · rfl

/-! ## The registers that the loop may change get new symbols -/

/-- One that it keeps stays as it is. -/
theorem renew_kept (d : List Nat) {r : Nat} (k : words.at pb (32 + r) ≠ 0) : cfg_verify.renew d pb r = d := by
  unfold cfg_verify.renew; dsimp only [fn_proof.KEPT]; rw [ite_eq_left k]

/-- Any other gets a new symbol; it is clean only if the register was. -/
theorem renew_new (d : List Nat) {r : Nat} (k : words.at pb (32 + r) = 0) :
    ∃ c, (c = 0 ∨ c = facts.clean (words.at d (16 + r))) ∧ cfg_verify.renew d pb r = cfg_verify.set_new d r c := by
  unfold cfg_verify.renew; dsimp only [fn_proof.KEPT]; rw [ite_eq_right (by omega)]
  split
  · exact ⟨_, .inr rfl, rfl⟩
  · exact ⟨_, .inl rfl, rfl⟩

theorem Stays.renew (h : Stays a b) (pb : List Nat) {n : Nat} (hn : n ≤ 32) : Stays a (cfg_verify.renew_n b pb n) := by
  induction n with
  | zero => rw [renew_zero]; exact h
  | succ n ih =>
    rw [renew_succ]
    by_cases k : words.at pb (32 + n) = 0
    · obtain ⟨c, -, e⟩ := renew_new (cfg_verify.renew_n b pb n) k
      rw [e]; exact (ih (by omega)).setNew (by omega) _
    · rw [renew_kept _ k]; exact ih (by omega)

/-- d is a, with new symbols, from n0 on, in those of the first n registers that the loop may change. -/
structure Renewed (pb a : List Nat) (n0 n : Nat) (d : List Nat) : Prop where
  next : n0 ≤ words.at d 0
  rest : ∀ i, 0 < i → i < 16 ∨ 80 ≤ i → words.at d i = words.at a i
  var : ∀ i, i < n → words.at pb (32 + i) = 0 → n0 ≤ facts.sym (words.at d (16 + i)) ∧ ∀ τ : Nat → Nat, val τ (words.at d (16 + i)) = τ (facts.sym (words.at d (16 + i)))
  own : ∀ i j, i < 64 → j < 64 → n0 ≤ facts.sym (words.at d (16 + i)) → facts.sym (words.at d (16 + j)) = facts.sym (words.at d (16 + i)) → j = i
  only : ∀ i, i < 64 → n0 ≤ facts.sym (words.at d (16 + i)) → i < n ∧ words.at pb (32 + i) = 0

theorem ok_renew (ta : Tab a) {n : Nat} (hn : n < 32) (ok : Ok (cfg_verify.renew_n a pb (n + 1))) : Ok (cfg_verify.renew_n a pb n) := by
  rw [renew_succ] at ok
  by_cases k : words.at pb (32 + n) = 0
  · obtain ⟨c, -, e⟩ := renew_new (cfg_verify.renew_n a pb n) k
    rw [e] at ok; exact ok_of_set_new ((Stays.refl ta).renew pb (by omega)).tab (by omega) ok
  · rwa [renew_kept _ k] at ok

theorem renew_two (ta : Tab a) (T : TwoS m0 m0' S (words.at a) ρ ρ' m m') {n : Nat} (hn : n ≤ 32) (ok : Ok (cfg_verify.renew_n a pb n)) :
    Ok a ∧ Renewed pb a (words.at a 0) n (cfg_verify.renew_n a pb n) ∧
      ∃ σ σ', TwoS m0 m0' S (words.at (cfg_verify.renew_n a pb n)) σ σ' m m' ∧ Agree (words.at a 0) ρ σ ∧ Agree (words.at a 0) ρ' σ' := by
  induction n with
  | zero =>
    rw [renew_zero] at ok ⊢
    refine ⟨ok, ⟨Nat.le_refl _, fun _ _ _ => rfl, fun i h => absurd h (Nat.not_lt_zero i), fun i j hi _ h => ?_, fun i hi h => ?_⟩, ρ, ρ', T, .refl _ _, .refl _ _⟩
    · have := T.fresh.cell i hi; omega
    · have := T.fresh.cell i hi; omega
  | succ n ih =>
    obtain ⟨oa, R, σ, σ', U, A, A'⟩ := ih (by omega) (ok_renew ta (by omega) ok)
    have td := ((Stays.refl ta).renew pb (n := n) (by omega)).tab
    have nx := R.next
    rw [renew_succ] at ok ⊢
    generalize cfg_verify.renew_n a pb n = d at *
    by_cases k : words.at pb (32 + n) = 0
    · obtain ⟨c, hc, e⟩ := renew_new d k
      rw [e] at ok ⊢
      have c1 : c ≤ 1 := by have := clean_le (words.at d (16 + n)); omega
      obtain ⟨-, -, -, cl⟩ := U.reg (show n < 32 by omega)
      obtain ⟨-, -, s, hs, s1, w1, w0, w, V⟩ := set_new_two td U (S' := S) (i := n) (c := c) (x := m.g n) (x' := m'.g n) (by omega) c1 ok
        (fun j h => .inl h) (U.one.small.1 n) (U.two.small.1 n) (fun h => cl (by omega))
      rw [mset_reg_self m (by omega), mset_reg_self m' (by omega)] at V
      obtain ⟨j1, -, -, j4⟩ := just_parts s1 c1
      have cell : ∀ i, i < 64 → words.at (cfg_verify.set_new d n c) (16 + i) = if i = n then facts.just s c else words.at d (16 + i) := fun i hi => by
        split
        next e => rw [e, w1]
        next e => exact w _ (by omega) (by omega)
      have less : ∀ i, i < 64 → facts.sym (words.at d (16 + i)) < s := fun i hi => by rw [hs]; exact U.fresh.cell i hi
      refine ⟨oa, ⟨by rw [w0]; omega, fun i h0 hi => ?_, fun i hi h => ?_, fun i j hi hj h e => ?_, fun i hi h => ?_⟩, _, _, V, A.trans (by rw [hs]; exact agree_upd _ _ _) nx, A'.trans (by rw [hs]; exact agree_upd _ _ _) nx⟩
      · rw [w i h0 (by omega)]; exact R.rest i h0 hi
      · rw [cell i (by omega)]
        by_cases e : i = n
        · rw [ite_eq_left e, j1]; exact ⟨by omega, fun τ => j4 τ⟩
        · rw [ite_eq_right e]; exact R.var i (by omega) h
      · rw [cell i hi] at h e; rw [cell j hj] at e
        have li := less i hi; have lj := less j hj
        by_cases ei : i = n <;> by_cases ej : j = n
        · omega
        · rw [ite_eq_left ei, ite_eq_right ej, j1] at e; omega
        · rw [ite_eq_right ei, ite_eq_left ej, j1] at e; omega
        · rw [ite_eq_right ei] at h e; rw [ite_eq_right ej] at e; exact R.own i j hi hj h e
      · rw [cell i hi] at h
        by_cases e : i = n
        · exact ⟨by omega, by rw [e]; exact k⟩
        · rw [ite_eq_right e] at h
          exact ⟨by have := (R.only i hi h).1; omega, (R.only i hi h).2⟩
    · rw [renew_kept d k] at ok ⊢
      have less : ∀ i, i < n + 1 → words.at pb (32 + i) = 0 → i < n := fun i hi h => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l | l
        · exact l
        · rw [l] at h; exact absurd h k
      exact ⟨oa, ⟨nx, R.rest, fun i hi h => R.var i (less i hi h) h, R.own, fun i hi h => ⟨Nat.lt_succ_of_lt (R.only i hi h).1, (R.only i hi h).2⟩⟩, σ, σ', U, A, A'⟩

/-! ## Of them the claimed facts are known -/

theorem Stays.supposed (h : Stays a b) (pb : List Nat) (n : Nat) : Stays a (cfg_verify.suppose_n b pb n) := by
  induction n with
  | zero => rw [suppose_zero]; exact h
  | succ n ih => rw [suppose_succ]; exact ih.suppose _ _ _

theorem rel_none (x y : Int) : Rel 0 x y := by unfold Rel; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

theorem side_sym (F : Fresh (words.at a)) (s : Nat) : facts.sym (side (words.at a) s) < words.at a 0 := by
  have n := F.next
  unfold side; split
  · have := (fixed_parts (s := s) (Agree.refl 33 (fun _ => 0))).2; omega
  · exact F.cell _ (by omega)

theorem suppose_more_n (ta : Tab a) (F : Fresh (words.at a)) (n : Nat) (hn : n ≤ 4) :
    (∀ i, NoFact i → words.at (cfg_verify.suppose_n a pb n) i = words.at a i) ∧
    More (fun f => (∀ τ : Nat → Nat, (∀ k, k < 4 → Holds pb τ (words.at a) k) → Says τ f) ∧ f % 1024 < words.at a 0 ∧ f / 1024 % 1024 < words.at a 0) (words.at a) (words.at (cfg_verify.suppose_n a pb n)) := by
  induction n with
  | zero => rw [suppose_zero]; exact ⟨fun _ _ => rfl, .refl _ _⟩
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    have tc := ((Stays.refl ta).supposed pb n).tab
    rw [suppose_succ]
    unfold cfg_verify.suppose_one
    dsimp only [fn_proof.FACT]
    have sd : ∀ s, cfg_verify.side (cfg_verify.suppose_n a pb n) s = side (words.at a) s := fun s => by
      rw [side_eq]; unfold side; split
      · rfl
      · exact i1 _ (by unfold NoFact; omega)
    rw [sd, sd]
    refine ⟨fun i hi => by rw [at_suppose tc _ _ _ hi, i1 i hi], i2.trans ((suppose_more tc _ _ _).weaken fun f ⟨h, h1, h2⟩ => ⟨fun τ H => h τ ?_, ?_, ?_⟩)⟩
    · by_cases k : words.at pb (8 + 3 * n) = 0
      · rw [k]; exact rel_none _ _
      · exact H n (by omega) k
    · rcases h1 with h | h <;> rw [h] <;> exact side_sym F _
    · rcases h2 with h | h <;> rw [h] <;> exact side_sym F _

/-! ## At the head -/

/-- What `step_enter` leaves: the path c, without flags, marked, and remembered. -/
def entered (a c : List Nat) : List Nat := cfg_verify.no_flags (words.put (words.put (cfg_verify.copy_n c 928 16 64) 912 (words.at a 1)) 2 2)

theorem tab_entered {c : List Nat} (tc : Tab c) : Tab (entered a c) :=
  (grows_no_flags (((tab_copy tc 928 16 (n := 64) (by omega)).put (i := 912) (by omega) (words.at a 1)).put (i := 2) (by omega) 2)).tab

theorem at_entered (ta : Tab a) {c : List Nat} (tc : Tab c) (i : Nat) : words.at (entered a c) i =
    if i = 5 then 0 else if i = 2 then 2 else if i = 912 then words.at a 1 else if 928 ≤ i ∧ i < 928 + 64 then words.at c (16 + (i - 928)) else words.at c i := by
  have t1 := tab_copy tc 928 16 (n := 64) (by omega)
  have t2 := t1.put (i := 912) (by omega) (words.at a 1)
  have t3 := t2.put (i := 2) (by omega) 2
  unfold entered cfg_verify.no_flags cfg_verify.RIGHT
  rw [at_put t3 (by omega), at_put t2 (by omega), at_put t1 (by omega), at_copy tc (by omega) (by omega), Nat.mod_eq_of_lt (at_lt ta 1)]

/-- The path at the head stands for the two runs as they are there, and is remembered. -/
theorem entered_two (ta : Tab a) (T : Two m0 m0' (words.at a) ρ ρ' m m') (fo : cfg_verify.facts_ok_n a pb 4 ≠ 0) {c : List Nat}
    (ec : c = cfg_verify.suppose_n (cfg_verify.renew_n a pb 32) pb 4) (ok : Ok (cfg_verify.renew_n a pb 32)) :
    Fits pb (entered a c) (words.at (entered a c)) (words.at a 0) ∧
      ∃ σ σ', Two m0 m0' (words.at (entered a c)) σ σ' m m' ∧ Agree (words.at a 0) ρ σ ∧ Agree (words.at a 0) ρ' σ' := by
  obtain ⟨-, R, σ, σ', U, A, A'⟩ := renew_two ta T (Nat.le_refl 32) ok
  have low := T.fresh.next
  have td := ((Stays.refl ta).renew pb (Nat.le_refl 32)).tab
  generalize hd : cfg_verify.renew_n a pb 32 = d at *
  obtain ⟨e1, e2⟩ := suppose_more_n (pb := pb) td U.fresh 4 (by omega)
  have tc : Tab c := by rw [ec]; exact ((Stays.refl td).supposed pb 4).tab
  rw [← ec] at e1 e2
  have at' := at_entered ta tc
  have cell : ∀ i, i < 64 → words.at (entered a c) (16 + i) = words.at d (16 + i) := fun i hi => by
    rw [at', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), e1 _ (by unfold NoFact; omega)]
  have b0 : words.at (entered a c) 0 = words.at d 0 := by
    rw [at', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), e1 _ (by unfold NoFact; omega)]
  have b1 : words.at (entered a c) 1 = words.at a 1 := by
    rw [at', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), e1 _ (by unfold NoFact; omega), R.rest 1 (by omega) (by omega)]
  have b5 : words.at (entered a c) 5 = 0 := by rw [at', ite_eq_left rfl]
  have fact : ∀ i, i = 3 ∨ 80 ≤ i ∧ i < 128 → words.at (entered a c) i = words.at c i := fun i hi => by
    rw [at', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  -- a side means the same before and after the registers are renewed
  have sd : ∀ {m0 ρ σ m}, Inv m0 (fun i => words.at a 1 ≤ i) (words.at a) ρ m → Inv m0 (fun i => words.at a 1 ≤ i) (words.at d) σ m → Agree (words.at a 0) ρ σ →
      ∀ k, k < 4 → Holds pb σ (words.at d) k := fun {m0 ρ σ m} I J A k hk hne => by
    have r := fact_holds ta I.zero I.facts (facts_ok_all fo hk) hne
    have s : ∀ s, val σ (side (words.at d) s) = val ρ (side (words.at a) s) := fun s => by
      unfold side; split
      · exact (fixed_parts fun x hx => A x (by omega)).1
      · rw [← J.reg _ (Nat.mod_lt _ (by decide)), I.reg _ (Nat.mod_lt _ (by decide))]
    rw [s, s]; exact r
  -- the two runs
  have V : TwoS m0 m0' (fun i => words.at a 1 ≤ i) (words.at c) σ σ' m m' :=
    U.learned (fun i hi => e1 i hi) (e2.weaken fun f ⟨h, h1, h2⟩ => ⟨h σ (sd T.one U.one A), h σ' (sd T.two U.two A'), h1, h2⟩)
  have W : TwoS m0 m0' (fun i => words.at a 1 ≤ i) (words.at (entered a c)) σ σ' m m' := by
    have n := V.noFlags (w' := fun j => if j = 5 then 0 else words.at c j) (fun j _ => rfl) m.fl m'.fl
    exact n.congr fun i h1 h2 _ => by
      show words.at (entered a c) i = if i = 5 then 0 else words.at c i
      rw [at', ite_eq_right h2, ite_eq_right (show i ≠ 912 by omega), ite_eq_right (show ¬(928 ≤ i ∧ i < 928 + 64) by omega)]
  have side' : ∀ s, side (words.at (entered a c)) s = side (words.at d) s := fun s => by unfold side; split; rfl; exact cell _ (by omega)
  refine ⟨⟨⟨low, by rw [b0]; exact R.next, W.fresh, b5, fun i hi h => by rw [cell i (by omega)]; exact R.var i hi h, fun i j hi hj h e => ?_, fun i hi h => by rw [cell i hi] at h; exact R.only i hi h,
    fun σ τ f A2 h => ?_⟩, fun i hi => ?_, ?_⟩, σ, σ', ?_, A, A'⟩
  · rw [cell i hi] at h e; rw [cell j hj] at e; exact R.own i j hi hj h e
  · have h' : ∀ k, k < 4 → Holds pb τ (words.at d) k := fun k hk hne => by have := h k hk hne; rwa [side', side'] at this
    intro k hk hl
    rw [fact 3 (by omega)] at hl
    by_cases o : k < words.at a 3
    · obtain ⟨f1, f2⟩ := T.fresh.fact k hk o
      have o3 : k < words.at d 3 := by rw [R.rest 3 (by omega) (by omega)]; exact o
      have o' : words.at (entered a c) (80 + k) = words.at a (80 + k) := by
        rw [fact _ (by omega), e2.old k hk o3, R.rest _ (by omega) (by omega)]
      have g := f k hk (by rw [fact 3 (by omega)]; exact hl)
      rw [o'] at g ⊢
      exact (A2.says f1 f2).mpr g
    · rw [fact _ (by omega)]
      exact (e2.new k hk (by rw [R.rest 3 (by omega) (by omega)]; omega) hl).1 τ h'
  · rw [at', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, cell i hi, e1 _ (by unfold NoFact; omega)]
  · rw [at', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, b1]
  · show TwoS m0 m0' (fun i => words.at (entered a c) 1 ≤ i) _ σ σ' m m'
    rw [b1]; exact W

/-- Outside the loop nothing need be known of it. -/
theorem Good.outside {w : Nat → Nat} {pc : Nat} (G : Good E pb head m0 m0' b w pc) (h : w 2 = 0) : Good E pb head m0 m0' a w pc :=
  fun ρ ρ' m m' T u _ => G ρ ρ' m m' T u fun k => absurd h k

theorem ok_supposed (h : Tab a) {n : Nat} : Ok (cfg_verify.suppose_n a pb n) ↔ Ok a := by
  induction n with
  | zero => rw [suppose_zero]
  | succ n ih =>
    rw [suppose_succ]; unfold cfg_verify.suppose_one Ok; dsimp only
    rw [at_suppose ((Stays.refl h).supposed pb n).tab _ _ _ (by unfold NoFact; omega)]; exact ih

theorem ok_renewed (ta : Tab a) {n : Nat} (hn : n ≤ 32) (ok : Ok (cfg_verify.renew_n a pb n)) : Ok a := by
  induction n with
  | zero => rwa [renew_zero] at ok
  | succ n ih => exact ih (by omega) (ok_renew ta hn ok)

/-- **Into the loop.** -/
theorem enter_does (H : Held E head a) (on : words.at a 906 ≠ 0) (hpc : words.at a 905 = head) (l : words.at a 2 = 0) (ok : Ok (cfg_verify.step_enter a pb)) :
    Ok a ∧ Held E head (cfg_verify.step_enter a pb) ∧ (Goods E pb head m0 m0' (cfg_verify.step_enter a pb) → Goods E pb head m0 m0' a) := by
  have ta := H.tab
  unfold cfg_verify.step_enter at *
  dsimp only [cfg_verify.THEN, cfg_verify.REG, cfg_verify.SP_THEN, cfg_verify.SP, cfg_verify.LOOP] at *
  by_cases c1 : cfg_verify.facts_ok_n a pb 4 = 0
  · rw [ite_eq_left c1] at ok; exact absurd ok (fail_not_ok ta (by omega) (by omega))
  rw [ite_eq_right c1] at ok ⊢
  have S := ((Stays.refl ta).renew pb (Nat.le_refl 32)).supposed pb 4
  have td := ((Stays.refl ta).renew pb (Nat.le_refl 32)).tab
  generalize ec : cfg_verify.suppose_n (cfg_verify.renew_n a pb 32) pb 4 = c at *
  have tc := S.tab
  have tb := tab_entered (a := a) tc
  have at' := at_entered ta tc
  show Ok a ∧ Held E head (entered a c) ∧ (Goods E pb head m0 m0' (entered a c) → Goods E pb head m0 m0' a)
  have ok : Ok (entered a c) := ok
  have okc : Ok c := by unfold Ok at ok ⊢; rw [at', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at ok; exact ok
  have okd : Ok (cfg_verify.renew_n a pb 32) := (ok_supposed (pb := pb) td (n := 4)).mp (by rw [ec]; exact okc)
  have e : ∀ i, 128 ≤ i → i < 904 ∨ 905 ≤ i ∧ i < 912 → words.at (entered a c) i = words.at a i := fun i h1 h2 => by
    rw [at', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact S.rest i h1 (by omega)
  have b2 : words.at (entered a c) 2 = 2 := by rw [at', ite_eq_right (by omega), ite_eq_left rfl]
  have on' : words.at (entered a c) 906 ≠ 0 := by rw [e _ (by omega) (by omega)]; exact on
  have pc' : words.at (entered a c) 905 = head := by rw [e _ (by omega) (by omega)]; exact hpc
  have ht := H.top
  refine ⟨ok_renewed ta (Nat.le_refl 32) okd, H.till tb (fun i h1 h2 => e i h1 (by omega)) fun _ => ⟨on, fun _ => by rw [b2]; decide⟩, fun G => ⟨fun _ ρ ρ' m m' T u _ => ?_, fun j hj => ?_⟩⟩
  · obtain ⟨F, σ, σ', U, A, A'⟩ := entered_two ta T c1 ec.symm okd
    have B := grower_lt pb
    have all : ∀ N τ τ' y y', Two m0 m0' (words.at (entered a c)) τ τ' y y' → Agree (words.at a 0) ρ τ → Agree (words.at a 0) ρ' τ' → 8 * (32 - y.sp) < stack1 E.own →
        W64 - y.g (cfg_verify.grower pb) < N → Twin E m0 m0' head y y' := by
      intro N
      induction N with
      | zero => intro _ _ _ _ _ _ _ _ h; omega
      | succ N ih =>
        intro τ τ' y y' V C C' u h
        rw [← pc']
        refine G.followed on' τ τ' y y' V u fun _ => ⟨_, _, F, Nat.le_refl _, V.one.facts, V.two.facts, V.same, fun τ2 τ2' z z' V2 D D' g => ?_⟩
        rw [← V.one.reg _ B] at g
        have := V2.one.small.1 (cfg_verify.grower pb)
        exact ih τ2 τ2' z z' V2 (C.trans D (Nat.le_refl _)) (C'.trans D' (Nat.le_refl _)) (by rw [V2.one.sp, ← V.one.sp]; exact u) (by omega)
    rw [hpc]
    exact all _ σ σ' m m' U A A' u (Nat.lt_succ_self _)
  · have p2 : path a j 2 = 0 := by
      apply Classical.byContradiction; intro h; exact H.mark on j hj h l
    have g := G.aside j (by rw [e _ (by omega) (by omega)]; exact hj)
    rw [e _ (by omega) (by omega)] at g
    exact (Good.congr (fun i hi => (e _ (by omega) (by omega)).symm) g).outside p2

end

end OdeVerify
