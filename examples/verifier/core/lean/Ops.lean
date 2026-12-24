import Path
/-!
# The operations, on symbols and in two runs

For each operation: if the verifier's step gives no reason to refuse, the operation can be done in both runs, and afterwards the
path stands to the two runs as it did before (`Two`).
-/

namespace OdeVerify

/-! ## Cells -/

theorem cell_parts {x n c : Nat} (hx : x < 1024) (hn : n < 2199023255552) (hc : c ≤ 1) :
    facts.sym (facts.cell x n c) = x ∧ facts.num (facts.cell x n c) = n ∧ facts.clean (facts.cell x n c) = c ∧ facts.cell x n c < W64 := by
  unfold facts.sym facts.num facts.clean facts.cell; omega

theorem num_lt (v : Nat) : facts.num v < 2199023255552 := Nat.mod_lt _ (by decide)
theorem clean_le (v : Nat) : facts.clean v ≤ 1 := by unfold facts.clean; omega

theorem val_cell (ρ : Nat → Nat) {x n c : Nat} (hx : x < 1024) (hn : n < 2199023255552) (hc : c ≤ 1) :
    val ρ (facts.cell x n c) = ρ x + n - 1099511627776 := by
  obtain ⟨h1, h2, -, -⟩ := cell_parts hx hn hc
  unfold val; rw [h1, h2]

theorem just_parts {s c : Nat} (hs : s < 1024) (hc : c ≤ 1) :
    facts.sym (facts.just s c) = s ∧ facts.clean (facts.just s c) = c ∧ facts.just s c < W64 ∧ ∀ ρ : Nat → Nat, val ρ (facts.just s c) = ρ s := by
  unfold facts.just
  numbers
  obtain ⟨h1, h2, h3, h4⟩ := cell_parts hs (n := 1099511627776) (by omega) hc
  exact ⟨h1, h3, h4, fun ρ => by rw [val_cell ρ hs (by omega) hc]; omega⟩

theorem number_parts (k : Nat) :
    facts.sym (facts.number k) = 32 ∧ facts.clean (facts.number k) = 1 ∧ facts.number k < W64 ∧
      ∀ ρ : Nat → Nat, ρ 32 = 0 → val ρ (facts.number k) = (k % 1099511627776 : Nat) := by
  unfold facts.number
  numbers
  have hk : 1099511627776 + k % 1099511627776 < 2199023255552 := by omega
  obtain ⟨h1, h2, h3, h4⟩ := cell_parts (x := 32) (by omega) hk (c := 1) (by omega)
  exact ⟨h1, h3, h4, fun ρ h0 => by rw [val_cell ρ (by omega) hk (by omega), h0]; omega⟩

/-! ## Tables of a path that goes on -/

abbrev Ok (a : List Nat) : Prop := words.at a 904 = 0

/-- The table a' is a, gone on along its path: what is not of the path stands as it was, but for the reason to refuse. -/
structure Grows (a a' : List Nat) : Prop where
  tab : Tab a'
  rest : ∀ i, 128 ≤ i → i ≠ 904 → words.at a' i = words.at a i
  loop : words.at a' 2 = words.at a 2
  next : words.at a 0 ≤ words.at a' 0
  facts : More (fun _ => True) (words.at a) (words.at a')

theorem Grows.refl {a : List Nat} (ta : Tab a) : Grows a a := ⟨ta, fun _ _ _ => rfl, rfl, Nat.le_refl _, .refl _ _⟩
theorem Grows.trans {a b c : List Nat} (h : Grows a b) (h' : Grows b c) : Grows a c :=
  ⟨h'.tab, fun i h1 h2 => by rw [h'.rest i h1 h2, h.rest i h1 h2], by rw [h'.loop, h.loop], Nat.le_trans h.next h'.next, h.facts.trans h'.facts⟩

theorem More.same {w w' : Nat → Nat} (P : Nat → Prop) (h3 : w' 3 = w 3) (h : ∀ k, k < 48 → w' (80 + k) = w (80 + k)) : More P w w' :=
  ⟨by omega, fun k hk _ => h k hk, fun k _ h1 h2 => absurd h2 (by omega)⟩

theorem More.weaken {P Q : Nat → Prop} {w w' : Nat → Nat} (h : More P w w') (i : ∀ f, P f → Q f) : More Q w w' :=
  ⟨h.count, h.old, fun k a b c => i _ (h.new k a b c)⟩

/-- One word of a path is set: not its loop, not its facts, and its next symbol to no less. -/
theorem Grows.put {a : List Nat} (ta : Tab a) {i v : Nat} (hi : i < 128) (h2 : i ≠ 2) (hf : NoFact i) (h0 : i = 0 → words.at a 0 ≤ v ∧ v < W64) :
    Grows a (words.put a i v) := by
  obtain ⟨h3, h4⟩ := hf
  refine ⟨ta.put (by omega) v, fun j hj _ => by rw [at_put ta (by omega), ite_eq_right (by omega)], by rw [at_put ta (by omega), ite_eq_right (by omega)], ?_,
    .same _ (by rw [at_put ta (by omega), ite_eq_right (by omega)]) fun k _ => by rw [at_put ta (by omega), ite_eq_right (by omega)]⟩
  rw [at_put ta (by omega)]; split
  next e => have := h0 e.symm; rw [Nat.mod_eq_of_lt this.2]; exact this.1
  · exact Nat.le_refl _

theorem fail_not_ok {a : List Nat} (ta : Tab a) {why : Nat} (h : 0 < why) (h' : why < W64) : ¬ Ok (cfg_verify.fail a why) := by
  unfold Ok cfg_verify.fail cfg_verify.WHY
  rw [at_put ta (by omega)]; simp only [↓reduceIte]; rw [Nat.mod_eq_of_lt h']; omega

theorem ok_put {a : List Nat} (ta : Tab a) {i v : Nat} (hi : i < 1024) (h : i ≠ 904) : Ok (words.put a i v) ↔ Ok a := by
  unfold Ok; rw [at_put ta hi, ite_eq_right (Ne.symm h)]

theorem ok_learn {a : List Nat} (ta : Tab a) (v p u q : Nat) : Ok (facts.learn a v p u q) ↔ Ok a := by
  unfold Ok; rw [at_learn ta _ _ _ _ (by unfold NoFact; omega)]

/-- The step from a to a', which takes the runs from m, m' to m1, m1'. New symbols get their numbers; the old ones keep theirs. -/
def StepS (m0 m0' : M) (S' : Nat → Prop) (a a' : List Nat) (ρ ρ' : Nat → Nat) (m1 m1' : M) : Prop :=
  Grows a a' ∧ ∃ σ σ', TwoS m0 m0' S' (words.at a') σ σ' m1 m1' ∧ Agree (words.at a 0) ρ σ ∧ Agree (words.at a 0) ρ' σ'

abbrev Step (m0 m0' : M) (a a' : List Nat) (ρ ρ' : Nat → Nat) (m1 m1' : M) : Prop := StepS m0 m0' (fun i => words.at a' 1 ≤ i) a a' ρ ρ' m1 m1'

theorem StepS.now {m0 m0' : M} {S : Nat → Prop} {a a' : List Nat} {ρ ρ' : Nat → Nat} {m1 m1' : M} (g : Grows a a')
    (T : TwoS m0 m0' S (words.at a') ρ ρ' m1 m1') : StepS m0 m0' S a a' ρ ρ' m1 m1' := ⟨g, ρ, ρ', T, .refl _ _, .refl _ _⟩

section
variable {m0 m0' m m' : M} {S : Nat → Prop} {a : List Nat} {ρ ρ' : Nat → Nat}

theorem at_set (ta : Tab a) {i v : Nat} (hi : i < 64) (hv : v < W64) (j : Nat) : words.at (cfg_verify.set a i v) j = if j = 16 + i then v else words.at a j := by
  unfold cfg_verify.set cfg_verify.REG
  rw [at_put ta (by omega), Nat.mod_eq_of_lt hv]

theorem grows_set (ta : Tab a) {i v : Nat} (hi : i < 64) : Grows a (cfg_verify.set a i v) := by
  unfold cfg_verify.set cfg_verify.REG
  exact .put ta (by omega) (by omega) (by unfold NoFact; omega) (by omega)

theorem ok_set (ta : Tab a) {i v : Nat} (hi : i < 64) : Ok (cfg_verify.set a i v) ↔ Ok a := by
  unfold cfg_verify.set cfg_verify.REG; exact ok_put ta (by omega) (by omega)

theorem tab_set_new (ta : Tab a) {i : Nat} (hi : i < 64) (c : Nat) : Tab (cfg_verify.set_new a i c) := by
  unfold cfg_verify.set_new cfg_verify.fail cfg_verify.WHY cfg_verify.NEXT; dsimp only; split
  · exact ta.put (by omega) _
  · exact (grows_set ta hi).tab.put (by omega) _

/-- A register or a slot is set to what a cell says. -/
theorem set_two (ta : Tab a) (T : TwoS m0 m0' S (words.at a) ρ ρ' m m') {S' : Nat → Prop} {i v x x' : Nat} (hi : i < 64) (sv : v < W64)
    (hS : ∀ j, S' j → S j ∨ 32 + j = i) (hv : facts.sym v < words.at a 0) (hx : (x : Int) = val ρ v) (hx' : (x' : Int) = val ρ' v)
    (sx : x < W64) (sx' : x' < W64) (c : facts.clean v = 1 → x = x') :
    StepS m0 m0' S' a (cfg_verify.set a i v) ρ ρ' (mset m i x) (mset m' i x') :=
  .now (grows_set ta hi) (T.set hi (fun j _ => at_set ta hi sv j) hS hv hx hx' sx sx' c)

/-- It is set to any two numbers: a new symbol. -/
theorem set_new_two (ta : Tab a) (T : TwoS m0 m0' S (words.at a) ρ ρ' m m') {S' : Nat → Prop} {i c x x' : Nat} (hi : i < 64) (hc : c ≤ 1)
    (ok : Ok (cfg_verify.set_new a i c)) (hS : ∀ j, S' j → S j ∨ 32 + j = i) (sx : x < W64) (sx' : x' < W64) (same : c = 1 → x = x') :
    Ok a ∧ StepS m0 m0' S' a (cfg_verify.set_new a i c) ρ ρ' (mset m i x) (mset m' i x') ∧
      ∃ s, s = words.at a 0 ∧ s < 1024 ∧ words.at (cfg_verify.set_new a i c) (16 + i) = facts.just s c ∧ words.at (cfg_verify.set_new a i c) 0 = s + 1 ∧
        (∀ j, 0 < j → j ≠ 16 + i → words.at (cfg_verify.set_new a i c) j = words.at a j) ∧
        TwoS m0 m0' S' (words.at (cfg_verify.set_new a i c)) (upd ρ s x) (upd ρ' s x') (mset m i x) (mset m' i x') := by
  unfold cfg_verify.set_new cfg_verify.NEXT at *
  dsimp only at *
  by_cases h : words.at a 0 ≥ 1024
  · rw [ite_eq_left h] at ok; exact absurd ok (fail_not_ok ta (by omega) (by omega))
  rw [ite_eq_right h] at ok ⊢
  have n := T.fresh.next
  have hs : words.at a 0 < 1024 := by omega
  obtain ⟨j1, j2, j3, j4⟩ := just_parts hs hc
  have t1 : Tab (cfg_verify.set a i (facts.just (words.at a 0) c)) := (grows_set ta hi).tab
  have W : ∀ j, words.at (words.put (cfg_verify.set a i (facts.just (words.at a 0) c)) 0 (words.at a 0 + 1)) j =
      if j = 16 + i then facts.just (words.at a 0) c else if j = 0 then words.at a 0 + 1 else words.at a j := fun j => by
    rw [at_put t1 (by omega), at_set ta hi j3, Nat.mod_eq_of_lt (by omega)]
    by_cases e : j = 0
    · subst e; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
    · rw [ite_eq_right e, ite_eq_right e]
  have T1 := T.symbol (w' := fun j => if j = 0 then words.at a 0 + 1 else words.at a j) (fun j _ => rfl) sx sx'
  have T2 : TwoS m0 m0' S' (words.at (words.put (cfg_verify.set a i (facts.just (words.at a 0) c)) 0 (words.at a 0 + 1)))
      (upd ρ (words.at a 0) x) (upd ρ' (words.at a 0) x') (mset m i x) (mset m' i x') :=
    T1.set hi (fun j _ => W j) hS (by rw [j1]; simp) (by rw [j4]; simp) (by rw [j4]; simp) sx sx' (by rw [j2]; exact same)
  have g : Grows a (words.put (cfg_verify.set a i (facts.just (words.at a 0) c)) 0 (words.at a 0 + 1)) :=
    (grows_set ta hi).trans (.put t1 (by omega) (by omega) (by unfold NoFact; omega) fun _ => by
      rw [at_set ta hi j3, ite_eq_right (by omega)]; omega)
  refine ⟨(ok_set ta hi).mp ((ok_put t1 (by omega) (by omega)).mp ok), ⟨g, _, _, T2, agree_upd _ _ _, agree_upd _ _ _⟩, _, rfl, hs, by rw [W]; simp,
    by rw [W]; rw [ite_eq_right (by omega), ite_eq_left rfl], fun j h0 hj => by rw [W, ite_eq_right hj, ite_eq_right (by omega)], T2⟩

/-! ## Arithmetic -/

theorem Inv.nat {w : Nat → Nat} {S : Nat → Prop} (I : Inv m0 S w ρ m) (r : Nat) (hr : r < 32) : (m.g r : Int) = val ρ (w (16 + r)) := I.reg r hr

theorem known_eq {ρ : Nat → Nat} (h0 : ρ 32 = 0) {v x : Nat} (hs : facts.sym v = 32) (hx : (x : Int) = val ρ v) : facts.known v = x ∧ x < 1099511627776 := by
  have := num_lt v
  unfold val at hx; rw [hs, h0] at hx
  unfold facts.known; omega

/-- The flags are given up: what every operation does that may change them. -/
theorem no_flags_two (ta : Tab a) (T : TwoS m0 m0' S (words.at a) ρ ρ' m m') (f f' : Option (Nat × Nat)) :
    StepS m0 m0' S a (cfg_verify.no_flags a) ρ ρ' { m with fl := f } { m' with fl := f' } := by
  unfold cfg_verify.no_flags cfg_verify.RIGHT
  refine .now (.put ta (by omega) (by omega) (by unfold NoFact; omega) (by omega)) (T.noFlags (fun j _ => ?_) f f')
  rw [at_put ta (by omega)]

theorem grows_no_flags (ta : Tab a) : Grows a (cfg_verify.no_flags a) := by
  unfold cfg_verify.no_flags cfg_verify.RIGHT
  exact .put ta (by omega) (by omega) (by unfold NoFact; omega) (by omega)

theorem at_no_flags (ta : Tab a) {j : Nat} (hj : j ≠ 5) : words.at (cfg_verify.no_flags a) j = words.at a j := by
  unfold cfg_verify.no_flags cfg_verify.RIGHT; rw [at_put ta (by omega), ite_eq_right hj]

theorem ok_no_flags (ta : Tab a) : Ok (cfg_verify.no_flags a) ↔ Ok a := by unfold Ok; rw [at_no_flags ta (by omega)]

/-- d := v + k, for a number k. -/
theorem add_number_two (ta : Tab a) (T : TwoS m0 m0' S (words.at a) ρ ρ' m m') {d v k x x' : Nat} (hd : d < 32) (hv : facts.sym v < words.at a 0)
    (hx : (x : Int) = val ρ v) (hx' : (x' : Int) = val ρ' v) (c : facts.clean v = 1 → x = x') (ok : Ok (cfg_verify.add_number a 0 d v k)) :
    Ok a ∧ StepS m0 m0' S a (cfg_verify.add_number a 0 d v k) ρ ρ' (mset m d ((x + k) % W64)) (mset m' d ((x' + k) % W64)) := by
  have nv := num_lt v; have cv := clean_le v; have sv := sym_lt v
  have low := T.one.low (facts.sym v); have low' := T.two.low (facts.sym v)
  have hS : ∀ j, S j → S j ∨ 32 + j = d := fun j h => .inl h
  unfold cfg_verify.add_number at *
  dsimp only at *
  rw [ite_eq_left rfl] at ok ⊢
  have cl : ∀ {n : Nat}, n < 2199023255552 → (x + k : Int) = ρ (facts.sym v) + n - 1099511627776 → (x' + k : Int) = ρ' (facts.sym v) + n - 1099511627776 →
      x + k < W64 → x' + k < W64 → Ok (cfg_verify.set a d (facts.cell (facts.sym v) n (facts.clean v))) →
      Ok a ∧ StepS m0 m0' S a (cfg_verify.set a d (facts.cell (facts.sym v) n (facts.clean v))) ρ ρ' (mset m d ((x + k) % W64)) (mset m' d ((x' + k) % W64)) := by
    intro n hn e e' l l' ok
    obtain ⟨p1, -, p3, p4⟩ := cell_parts sv hn cv
    refine ⟨(ok_set ta (by omega)).mp ok, set_two ta T (by omega) p4 hS (by rw [p1]; exact hv) ?_ ?_ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ?_⟩
    · rw [val_cell ρ sv hn cv, Nat.mod_eq_of_lt l]; omega
    · rw [val_cell ρ' sv hn cv, Nat.mod_eq_of_lt l']; omega
    · rw [p3]; intro h; rw [c h]
  unfold val at hx hx'
  numbers
  split at ok
  next h => rw [ite_eq_left h]; exact cl (by omega) (by omega) (by omega) (by omega) (by omega) ok
  next h =>
    rw [ite_eq_right h]
    split at ok
    next h2 =>
      rw [ite_eq_left h2]
      have hn : facts.num v + k < 2199023255552 := by omega
      have b := le_sound T.one.zero ta T.one.facts h2.2
      have b' := le_sound T.two.zero ta T.two.facts h2.2
      rw [val_cell ρ sv hn cv, (number_parts _).2.2.2 ρ T.one.zero] at b
      rw [val_cell ρ' sv hn cv, (number_parts _).2.2.2 ρ' T.two.zero] at b'
      exact cl hn (by omega) (by omega) (by omega) (by omega) ok
    next h2 =>
      rw [ite_eq_right h2]
      obtain ⟨o, st, -⟩ := set_new_two ta T (by omega) cv ok hS (x := (x + k) % W64) (x' := (x' + k) % W64) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (fun h => by rw [c h])
      exact ⟨o, st⟩

/-- d := v - k, for a number k. -/
theorem sub_number_two (ta : Tab a) (T : TwoS m0 m0' S (words.at a) ρ ρ' m m') {d v k x x' : Nat} (hd : d < 32) (hv : facts.sym v < words.at a 0)
    (hx : (x : Int) = val ρ v) (hx' : (x' : Int) = val ρ' v) (sx : x < W64) (sx' : x' < W64) (c : facts.clean v = 1 → x = x')
    (ok : Ok (cfg_verify.add_number a 1 d v k)) :
    Ok a ∧ StepS m0 m0' S a (cfg_verify.add_number a 1 d v k) ρ ρ' (mset m d ((x + W64 - k) % W64)) (mset m' d ((x' + W64 - k) % W64)) := by
  have nv := num_lt v; have cv := clean_le v; have sv := sym_lt v
  have hS : ∀ j, S j → S j ∨ 32 + j = d := fun j h => .inl h
  unfold cfg_verify.add_number at *
  dsimp only at *
  rw [ite_eq_right (by decide)] at ok ⊢
  have cl : ∀ {n : Nat}, n < 2199023255552 → (x - k : Int) = ρ (facts.sym v) + n - 1099511627776 → (x' - k : Int) = ρ' (facts.sym v) + n - 1099511627776 →
      k ≤ x → k ≤ x' → Ok (cfg_verify.set a d (facts.cell (facts.sym v) n (facts.clean v))) →
      Ok a ∧ StepS m0 m0' S a (cfg_verify.set a d (facts.cell (facts.sym v) n (facts.clean v))) ρ ρ' (mset m d ((x + W64 - k) % W64)) (mset m' d ((x' + W64 - k) % W64)) := by
    intro n hn e e' l l' ok
    obtain ⟨p1, -, p3, p4⟩ := cell_parts sv hn cv
    refine ⟨(ok_set ta (by omega)).mp ok, set_two ta T (by omega) p4 hS (by rw [p1]; exact hv) ?_ ?_ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ?_⟩
    · rw [val_cell ρ sv hn cv, ← e]; omega
    · rw [val_cell ρ' sv hn cv, ← e']; omega
    · rw [p3]; intro h; rw [c h]
  unfold val at hx hx'
  numbers
  split at ok
  next h => rw [ite_eq_left h]; exact cl (by omega) (by omega) (by omega) (by omega) (by omega) ok
  next h =>
    rw [ite_eq_right h]
    split at ok
    next h2 =>
      rw [ite_eq_left h2]
      have hn : facts.num v - k < 2199023255552 := by omega
      have b := le_sound T.one.zero ta T.one.facts h2.2
      have b' := le_sound T.two.zero ta T.two.facts h2.2
      rw [val_cell ρ sv hn cv, (number_parts _).2.2.2 ρ T.one.zero] at b
      rw [val_cell ρ' sv hn cv, (number_parts _).2.2.2 ρ' T.two.zero] at b'
      have := h2.1
      exact cl hn (by omega) (by omega) (by omega) (by omega) ok
    next h2 =>
      rw [ite_eq_right h2]
      obtain ⟨o, st, -⟩ := set_new_two ta T (by omega) cv ok hS (x := (x + W64 - k) % W64) (x' := (x' + W64 - k) % W64) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (fun h => by rw [c h])
      exact ⟨o, st⟩

theorem most_le (a : List Nat) (x y : Nat) : facts.most a x y ≤ 4611686018427387904 := by
  unfold facts.most; numbers; rw [least_eq]; omega

/-- A fact is learned that is true in both runs, or that is too weak to be kept. -/
theorem learn_two (ta : Tab a) (T : TwoS m0 m0' S (words.at a) ρ ρ' m m') {v p u q : Nat} (hv : facts.sym v < words.at a 0) (hu : facts.sym u < words.at a 0)
    (h : facts.num v + p + 8796093022208 ≤ 4398046511104 + facts.num u + q ∨ (val ρ v + p ≤ val ρ u + q ∧ val ρ' v + p ≤ val ρ' u + q)) :
    Grows a (facts.learn a v p u q) ∧ TwoS m0 m0' S (words.at (facts.learn a v p u q)) ρ ρ' m m' := by
  have g : Grows a (facts.learn a v p u q) :=
    ⟨ta.learn _ _ _ _, fun i h1 _ => at_learn ta _ _ _ _ (by unfold NoFact; omega), at_learn ta _ _ _ _ (by unfold NoFact; omega),
      by rw [at_learn ta _ _ _ _ (by unfold NoFact; omega)]; exact Nat.le_refl _, (learn_more ta v p u q).weaken fun _ _ => trivial⟩
  refine ⟨g, ?_⟩
  rcases h with h | ⟨h1, h2⟩
  · have : facts.learn a v p u q = a := by
      unfold facts.learn; dsimp only; rw [ite_eq_left]; numbers; omega
    rw [this]; exact T
  · exact T.learned (fun i hi => at_learn ta _ _ _ _ hi) ((learn_more ta v p u q).weaken fun f ⟨so, s1, s2⟩ =>
      ⟨(so ρ).mpr h1, (so ρ').mpr h2, by rw [s1]; exact hv, by rw [s2]; exact hu⟩)

theorem both_eq (v u : Nat) : cfg_verify.both v u ≤ 1 ∧ (cfg_verify.both v u = 1 ↔ facts.clean v = 1 ∧ facts.clean u = 1) := by
  unfold cfg_verify.both; split
  next h => exact ⟨by omega, by simp [h]⟩
  next h => exact ⟨by omega, by simp [h]⟩

theorem sub_mod {x y z : Nat} (h : (x + W64 - y) % W64 = z) (l : (y : Int) ≤ x) (sx : x < W64) : (z : Int) = x - y := by omega

/-- d := v + u (sub = 0) or v - u, of two cells. -/
theorem add_cell_two (ta : Tab a) (T : TwoS m0 m0' S (words.at a) ρ ρ' m m') {sub d v u x y x' y' : Nat} (hd : d < 32)
    (hv : facts.sym v < words.at a 0)
    (hx : (x : Int) = val ρ v) (hx' : (x' : Int) = val ρ' v) (hy : (y : Int) = val ρ u) (hy' : (y' : Int) = val ρ' u)
    (cx : facts.clean v = 1 → x = x') (cy : facts.clean u = 1 → y = y') (sx : x < W64) (sx' : x' < W64)
    (ok : Ok (cfg_verify.add_cell a sub d v u)) :
    Ok a ∧ StepS m0 m0' S a (cfg_verify.add_cell a sub d v u) ρ ρ'
      (mset m d (if sub = 0 then (x + y) % W64 else (x + W64 - y) % W64)) (mset m' d (if sub = 0 then (x' + y') % W64 else (x' + W64 - y') % W64)) := by
  have hS : ∀ j, S j → S j ∨ 32 + j = d := fun j h => .inl h
  obtain ⟨cb, ce⟩ := both_eq v u
  have su := sym_lt u; have nu := num_lt u; have nv := num_lt v
  have hiu := most_le a (facts.sym u) 32; have lou := most_le a 32 (facts.sym u)
  have hi1 := most_sound (x := facts.sym u) (y := 32) T.one.zero ta T.one.facts su (by omega)
  have hi2 := most_sound (x := facts.sym u) (y := 32) T.two.zero ta T.two.facts su (by omega)
  have lo1 := most_sound (x := 32) (y := facts.sym u) T.one.zero ta T.one.facts (by omega) su
  have lo2 := most_sound (x := 32) (y := facts.sym u) T.two.zero ta T.two.facts (by omega) su
  rw [T.one.zero] at hi1 lo1; rw [T.two.zero] at hi2 lo2
  generalize hz : (if sub = 0 then (x + y) % W64 else (x + W64 - y) % W64) = z
  generalize hz' : (if sub = 0 then (x' + y') % W64 else (x' + W64 - y') % W64) = z'
  have sz : z < W64 := by rw [← hz]; split <;> exact Nat.mod_lt _ (by decide)
  have sz' : z' < W64 := by rw [← hz']; split <;> exact Nat.mod_lt _ (by decide)
  have cz : cfg_verify.both v u = 1 → z = z' := fun h => by
    obtain ⟨a, b⟩ := ce.mp h; rw [← hz, ← hz', cx a, cy b]
  have hvx := hx; have hvx' := hx'; have huy := hy; have huy' := hy'
  unfold val at hvx hvx' huy huy'
  unfold cfg_verify.add_cell at *
  numbers
  -- the new symbol; then what is learned of it
  have fin : ∀ {p1 q1 p2 q2 : Nat} {s : Nat}, s = words.at a 0 → s < 1024 → Tab (cfg_verify.set_new a d (cfg_verify.both v u)) →
      Grows a (cfg_verify.set_new a d (cfg_verify.both v u)) →
      words.at (cfg_verify.set_new a d (cfg_verify.both v u)) (16 + d) = facts.just s (cfg_verify.both v u) →
      words.at (cfg_verify.set_new a d (cfg_verify.both v u)) 0 = s + 1 →
      TwoS m0 m0' S (words.at (cfg_verify.set_new a d (cfg_verify.both v u))) (upd ρ s z) (upd ρ' s z') (mset m d z) (mset m' d z') →
      (1099511627776 + p1 + 8796093022208 ≤ 4398046511104 + facts.num v + q1 ∨ ((z : Int) + p1 ≤ x + q1 ∧ (z' : Int) + p1 ≤ x' + q1)) →
      (facts.num v + p2 + 8796093022208 ≤ 4398046511104 + 1099511627776 + q2 ∨ ((x : Int) + p2 ≤ z + q2 ∧ (x' : Int) + p2 ≤ z' + q2)) →
      StepS m0 m0' S a (facts.learn (facts.learn (cfg_verify.set_new a d (cfg_verify.both v u)) (cfg_verify.cell (cfg_verify.set_new a d (cfg_verify.both v u)) d) p1 v q1) v p2
        (cfg_verify.cell (cfg_verify.set_new a d (cfg_verify.both v u)) d) q2) ρ ρ' (mset m d z) (mset m' d z') := by
    intro p1 q1 p2 q2 s es hs t1 g cel nxt T1 h1 h2
    have ec : cfg_verify.cell (cfg_verify.set_new a d (cfg_verify.both v u)) d = facts.just s (cfg_verify.both v u) := cel
    rw [ec]
    obtain ⟨j1, j2, j3, j4⟩ := just_parts hs cb
    have jn : facts.num (facts.just s (cfg_verify.both v u)) = 1099511627776 := by
      unfold facts.just; exact (cell_parts hs (by decide) cb).2.1
    have A := agree_upd ρ s z; have A' := agree_upd ρ' s z'
    have e1 : val (upd ρ s z) (facts.just s (cfg_verify.both v u)) = z := by rw [j4]; simp
    have e2 : val (upd ρ' s z') (facts.just s (cfg_verify.both v u)) = z' := by rw [j4]; simp
    have e3 : val (upd ρ s z) v = x := by rw [A.val (by omega), hx]
    have e4 : val (upd ρ' s z') v = x' := by rw [A'.val (by omega), hx']
    obtain ⟨g1, U1⟩ := learn_two t1 T1 (v := facts.just s (cfg_verify.both v u)) (p := p1) (u := v) (q := q1) (by rw [j1, nxt]; omega) (by rw [nxt]; omega)
      (by rw [jn, e1, e2, e3, e4]; exact h1)
    obtain ⟨g2, U2⟩ := learn_two g1.tab U1 (v := v) (p := p2) (u := facts.just s (cfg_verify.both v u)) (q := q2)
      (by rw [at_learn t1 _ _ _ _ (by unfold NoFact; omega), nxt]; omega) (by rw [at_learn t1 _ _ _ _ (by unfold NoFact; omega), j1, nxt]; omega)
      (by rw [jn, e1, e2, e3, e4]; exact h2)
    exact ⟨(g.trans g1).trans g2, _, _, U2, by rw [← es]; exact A, by rw [← es]; exact A'⟩
  have t1 := tab_set_new ta (i := d) (by omega) (cfg_verify.both v u)
  have new := fun ok => set_new_two ta T (i := d) (c := cfg_verify.both v u) (by omega) cb ok hS sz sz' cz
  have ok2 : ∀ {v1 p1 u1 q1 v2 p2 u2 q2 : Nat}, Ok (facts.learn (facts.learn (cfg_verify.set_new a d (cfg_verify.both v u)) v1 p1 u1 q1) v2 p2 u2 q2) →
      Ok (cfg_verify.set_new a d (cfg_verify.both v u)) := fun ok => (ok_learn t1 _ _ _ _).mp ((ok_learn (t1.learn _ _ _ _) _ _ _ _).mp ok)
  -- the number 0 is no more than u, by as much as is known
  have low : ∀ {y : Nat} {ρ : Nat → Nat}, (y : Int) = ρ (facts.sym u) + facts.num u - 1099511627776 →
      (facts.most a 32 (facts.sym u) < 4611686018427387904 → ((0 : Nat) : Int) ≤ ρ (facts.sym u) + facts.most a 32 (facts.sym u) - 4398046511104) →
      (4398046511104 + facts.num u : Int) ≤ y + facts.most a 32 (facts.sym u) + 1099511627776 := fun {y ρ} hy lo => by
    by_cases hl : facts.most a 32 (facts.sym u) < 4611686018427387904
    · have := lo hl; omega
    · omega
  have l1 := low huy lo1; have l2 := low huy' lo2
  split at ok
  next h0 =>
    rw [ite_eq_left h0]
    rw [ite_eq_left h0] at hz hz'
    split at ok
    next h =>
      rw [ite_eq_left h]
      obtain ⟨o, st, s, es, hs, cel, nxt, -, T1⟩ := new (ok2 ok)
      have b := le_sound T.one.zero ta T.one.facts h.2
      have b' := le_sound T.two.zero ta T.two.facts h.2
      rw [← hx, (number_parts _).2.2.2 ρ T.one.zero] at b
      rw [← hx', (number_parts _).2.2.2 ρ' T.two.zero] at b'
      have r1 := hi1 h.1; have r2 := hi2 h.1
      have w1 : z = x + y := by omega
      have w2 : z' = x' + y' := by omega
      exact ⟨o, fin es hs st.1.tab st.1 cel nxt T1 (.inr ⟨by omega, by omega⟩) (.inr ⟨by omega, by omega⟩)⟩
    next h =>
      rw [ite_eq_right h]
      obtain ⟨o, st, -⟩ := new ok
      exact ⟨o, st⟩
  next h0 =>
    rw [ite_eq_right h0]
    rw [ite_eq_right h0] at hz hz'
    split at ok
    next h =>
      rw [ite_eq_left h]
      obtain ⟨o, st, s, es, hs, cel, nxt, -, T1⟩ := new (ok2 ok)
      have b := le_sound T.one.zero ta T.one.facts h
      have b' := le_sound T.two.zero ta T.two.facts h
      rw [← hx, ← hy] at b
      rw [← hx', ← hy'] at b'
      have w1 := sub_mod hz (by simpa using b) sx
      have w2 := sub_mod hz' (by simpa using b') sx'
      refine ⟨o, fin es hs st.1.tab st.1 cel nxt T1 (.inr ⟨by omega, by omega⟩) ?_⟩
      by_cases hh : facts.most a (facts.sym u) 32 < 4611686018427387904
      · have r1 := hi1 hh; have r2 := hi2 hh
        exact .inr ⟨by omega, by omega⟩
      · exact .inl (by omega)
    next h =>
      rw [ite_eq_right h]
      obtain ⟨o, st, -⟩ := new ok
      exact ⟨o, st⟩

end

end OdeVerify
