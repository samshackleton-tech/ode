import Good
/-!
# One instruction

`act`: if the step for an instruction gives no reason to refuse, and all paths after it are good, then all paths before it are.
-/

namespace OdeVerify

section
variable {E : Fn} {pb : List Nat} {head : Nat} {m0 m0' m m' : M} {a b : List Nat} {ρ ρ' σ σ' : Nat → Nat}

/-- A step that leaves what is put aside, and what is set at the start. -/
theorem Held.till (H : Held E head a) (tb : Tab b) (e : ∀ i, 128 ≤ i → i < 904 ∨ 907 ≤ i ∧ i < 912 → words.at b i = words.at a i)
    (on : words.at b 906 ≠ 0 → words.at a 906 ≠ 0 ∧ (words.at a 2 ≠ 0 → words.at b 2 ≠ 0)) : Held E head b := by
  have t : words.at b 907 = words.at a 907 := e _ (by omega) (by omega)
  have ht := H.top
  have p : ∀ j, j < words.at a 907 → path b j 2 = path a j 2 := fun j hj => e _ (by omega) (by omega)
  refine ⟨tb, by rw [e _ (by omega) (by omega)]; exact H.mach, by rw [e _ (by omega) (by omega)]; exact H.head, by rw [e _ (by omega) (by omega)]; exact H.want,
    by rw [e _ (by omega) (by omega)]; exact H.stack, by rw [t]; exact ht, fun i j h1 h2 => ?_, fun h j h1 h2 => ?_⟩
  · rw [t] at h2; rw [p i (by omega), p j h2]; exact H.marks i j h1 h2
  · rw [t] at h1; rw [p j h1] at h2; exact (on h).2 (H.mark (on h).1 j h1 h2)

theorem Held.same (H : Held E head a) (tb : Tab b) (e : ∀ i, 128 ≤ i → i < 904 ∨ 907 ≤ i → words.at b i = words.at a i)
    (on : words.at b 906 ≠ 0 → words.at a 906 ≠ 0 ∧ (words.at a 2 ≠ 0 → words.at b 2 ≠ 0)) : Held E head b := H.till tb (fun i h1 h2 => e i h1 (by omega)) on

/-- And the paths put aside are as good before it as after it. -/
theorem Goods.asides (H : Held E head a) (e : ∀ i, 128 ≤ i → i < 904 ∨ 907 ≤ i → words.at b i = words.at a i) (G : Goods E pb head m0 m0' b) (j : Nat) (hj : j < words.at a 907) :
    Good E pb head m0 m0' a (path a j) (words.at a (896 + j)) := by
  have ht := H.top
  have g := G.aside j (by rw [e _ (by omega) (by omega)]; exact hj)
  rw [e _ (by omega) (by omega)] at g
  exact (Good.congr (fun i hi => (e _ (by omega) (by omega)).symm) g).asBefore fun i h1 h2 => e i (by omega) (by omega)

/-- The path that is followed, handed on to a table with the same path. -/
theorem followed (G : Goods E pb head m0 m0' b) (on : words.at b 906 ≠ 0) {c : List Nat} (e : ∀ i, i < 128 → words.at b i = words.at c i)
    (T : Two m0 m0' (words.at c) σ σ' m m') (u : 8 * (32 - m.sp) < stack1 E.own) (C : Ctx E pb head m0 m0' b (words.at c) σ σ') : Twin E m0 m0' (words.at b 905) m m' :=
  Good.congr (w := words.at b) (w' := words.at c) (fun i hi => (e i hi).symm) (G.followed on) σ σ' m m' T u C

/-! ## The return -/

theorem kept_all {mach n : Nat} (h : cfg_verify.kept_n a mach n ≠ 0) {r : Nat} (hr : r < n) (k : cfg_verify.is_kept mach r = 1) : words.at a (16 + r) = facts.just r 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cfg_verify.kept_n] at h
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one, Nat.lt_add_one, ↓reduceDIte] at h
    split at h
    · exact absurd rfl h
    next c =>
      by_cases e : r = n
      · subst e
        unfold cfg_verify.kept at h
        split at h
        next q =>
          rcases q with q | q
          · omega
          · exact q
        · exact absurd rfl h
      · exact ih c (by omega)

theorem shown_one {kind v u : Nat} (h : facts.shown a kind v u ≠ 0) : facts.shown a kind v u = 1 := by
  unfold facts.shown at *
  revert h
  split; · split <;> simp
  split; · split <;> simp
  split; · exact le_one
  split; · exact le_one
  split; · exact le_one
  split; · exact le_one
  simp

/-- What is to be returned, as a cell: what the contract says of the arguments. -/
theorem wanted_is {own : List Nat} {mach : Nat} (I : ∀ r, r < 16 → ρ r = m0.g r) (h0 : ρ 16 = 0) :
    ((Result mach own m0 : Nat) : Int) = val ρ (cfg_verify.wanted own mach) ∧ (words.at own 8 % 2 = 1 → facts.clean (cfg_verify.wanted own mach) = 1) := by
  unfold cfg_verify.wanted Result param
  dsimp only [fn_contract.RESULT, fn_contract.VALUE, fn_contract.KIND, facts.ZERO]
  have c : words.at own 8 % 2 ≤ 1 := by omega
  by_cases k : words.at own 3 = 0
  · rw [ite_eq_left k, ite_eq_left k]
    obtain ⟨-, n2, n3, n4⟩ := number_parts (words.at own 4)
    obtain ⟨p1, p2, p3, -⟩ := cell_parts (x := 16) (by omega) (num_lt (facts.number (words.at own 4))) c
    refine ⟨?_, fun h => by rw [p3]; exact h⟩
    have := n4 ρ h0
    unfold val at this ⊢
    obtain ⟨n1, -⟩ := number_parts (words.at own 4)
    rw [n1] at this
    rw [p1, p2]; exact this.symm
  · rw [ite_eq_right k, ite_eq_right k]
    have l := arg_reg_lt mach (k := words.at own 4 % 4) (Nat.mod_lt _ (by decide))
    obtain ⟨-, j2, -, j4⟩ := just_parts (s := fn_contract.arg_reg mach (words.at own 4 % 4)) (by omega) c
    exact ⟨by rw [j4, I _ l], fun h => by rw [j2]; exact h⟩

theorem return_does (H : Held E head a) (hn : words.at a 905 < E.n) (h18 : E.op (words.at a 905) = 18) (ok : Ok (cfg_verify.step_return a)) :
    Ok a ∧ Held E head (cfg_verify.step_return a) ∧ (Goods E pb head m0 m0' (cfg_verify.step_return a) → Goods E pb head m0 m0' a) := by
  have ta := H.tab
  unfold cfg_verify.step_return at *
  dsimp only [cfg_verify.WANT, cfg_verify.SP, cfg_verify.MACH] at *
  rw [H.want, H.mach, show cfg_verify.cell a 0 = words.at a 16 from rfl] at ok ⊢
  by_cases c1 : words.at a 1 ≠ 32 ∨ cfg_verify.kept_n a E.mach 16 = 0
  · rw [ite_eq_left c1] at ok; exact absurd ok (fail_not_ok ta (by omega) (by omega))
  rw [ite_eq_right c1] at ok ⊢
  by_cases c2 : facts.clean (cfg_verify.wanted E.own E.mach) = 1 ∧ facts.clean (words.at a 16) = 0
  · rw [ite_eq_left c2] at ok; exact absurd ok (fail_not_ok ta (by omega) (by omega))
  rw [ite_eq_right c2] at ok ⊢
  by_cases c3 : facts.shown a 1 (words.at a 16) (cfg_verify.wanted E.own E.mach) = 0
  · rw [ite_eq_left c3] at ok; exact absurd ok (fail_not_ok ta (by omega) (by omega))
  rw [ite_eq_right c3] at ok ⊢
  unfold cfg_verify.end_path cfg_verify.ON at *
  have e : ∀ i, i ≠ 906 → words.at (words.put a 906 0) i = words.at a i := fun i hi => by rw [at_put ta (by omega), ite_eq_right hi]
  have e' : ∀ i, 128 ≤ i → i < 904 ∨ 907 ≤ i → words.at (words.put a 906 0) i = words.at a i := fun i _ _ => e i (by omega)
  refine ⟨(ok_put ta (by omega) (by omega)).mp ok, H.same (ta.put (by omega) _) e' fun h => absurd (by rw [at_put ta (by omega), ite_eq_left rfl]) h, fun G => ⟨fun _ => ?_, G.asides H e'⟩⟩
  intro ρ ρ' m m' T u C
  have sp : words.at a 1 = 32 := by omega
  have k : cfg_verify.kept_n a E.mach 16 ≠ 0 := fun h => c1 (.inr h)
  obtain ⟨w1, w2⟩ := wanted_is (own := E.own) (mach := E.mach) T.one.entry T.one.zero
  obtain ⟨w1', -⟩ := wanted_is (own := E.own) (mach := E.mach) T.two.entry T.two.zero
  have r := (shown_sound T.one.zero ta T.one.facts (shown_one c3)).1 rfl
  have r' := (shown_sound T.two.zero ta T.two.facts (shown_one c3)).1 rfl
  have g0 := T.one.reg 0 (by omega); have g0' := T.two.reg 0 (by omega)
  rw [Nat.add_zero] at g0 g0'
  have back : ∀ {m0 ρ m}, Inv m0 (fun i => words.at a 1 ≤ i) (words.at a) ρ m → (m.g 0 : Int) = ((Result E.mach E.own m0 : Nat) : Int) → Back E m0 m := fun {m0 ρ m} I e => by
    refine ⟨by rw [I.sp, sp], fun r hr kr => ?_, by omega⟩
    have := I.reg r hr
    rw [kept_all k hr kr, (just_parts (s := r) (by omega) (c := 0) (by omega)).2.2.2 ρ, I.entry r hr] at this
    omega
  refine .back hn h18 (back T.one (by omega)) (back T.two (by omega)) fun s => ?_
  have c := T.same.cell 0 (by omega) (clean_one fun h => c2 ⟨w2 s, h⟩)
  rw [Nat.add_zero] at c
  omega

/-! ## Where an instruction goes on -/

theorem jump_does (H : Held E head a) (on : words.at a 906 ≠ 0) (hn : words.at a 905 < E.n) (h22 : E.op (words.at a 905) = 22) (ok : Ok (words.put a 905 (E.x (words.at a 905)))) :
    Ok a ∧ Held E head (words.put a 905 (E.x (words.at a 905))) ∧ (Goods E pb head m0 m0' (words.put a 905 (E.x (words.at a 905))) → Goods E pb head m0 m0' a) := by
  have ta := H.tab
  have lx : E.x (words.at a 905) < W64 := by unfold Fn.x; omega
  have e : ∀ i, i ≠ 905 → words.at (words.put a 905 (E.x (words.at a 905))) i = words.at a i := fun i hi => by rw [at_put ta (by omega), ite_eq_right hi]
  have e' : ∀ i, 128 ≤ i → i < 904 ∨ 907 ≤ i → words.at (words.put a 905 (E.x (words.at a 905))) i = words.at a i := fun i _ _ => e i (by omega)
  have pc : words.at (words.put a 905 (E.x (words.at a 905))) 905 = E.x (words.at a 905) := by rw [at_put ta (by omega), ite_eq_left rfl, Nat.mod_eq_of_lt lx]
  refine ⟨(ok_put ta (by omega) (by omega)).mp ok, H.same (ta.put (by omega) _) e' fun _ => ⟨on, by rw [e 2 (by omega)]; exact id⟩, fun G => ⟨fun _ ρ ρ' m m' T u C => ?_, G.asides H e'⟩⟩
  refine twin_jump E hn h22 T.one.small T.two.small ?_
  rw [← pc]
  exact followed G (by rw [e 906 (by omega)]; exact on) (fun i hi => e i (by omega)) T u (C.on id (Nat.le_refl _) (.refl _ _) (.refl _ _) fun i _ _ => e' i (by omega) (by omega))

theorem plain_does (H : Held E head a) (on : words.at a 906 ≠ 0) (hn : words.at a 905 < E.n) (tp : Tab E.prog) (h18 : E.op (words.at a 905) ≠ 18) (h20 : E.op (words.at a 905) ≠ 20)
    (h22 : E.op (words.at a 905) ≠ 22) {c : List Nat} (ec : c = cfg_verify.step_plain a (E.op (words.at a 905)) (E.x (words.at a 905)) (E.y (words.at a 905)) (E.z (words.at a 905)) E.cal)
    (ok : Ok (words.put c 905 (words.at a 905 + 1))) (lp : words.at a 905 + 1 < W64) :
    Held E head (words.put c 905 (words.at a 905 + 1)) ∧ (Goods E pb head m0 m0' (words.put c 905 (words.at a 905 + 1)) → Goods E pb head m0 m0' a) := by
  have ta := H.tab
  have S : Stays a c := by rw [ec]; exact stays_plain ta _ _ _ _ _
  have tc := S.tab
  have okc := (ok_put tc (by omega) (by omega)).mp ok
  have e : ∀ i, i ≠ 905 → words.at (words.put c 905 (words.at a 905 + 1)) i = words.at c i := fun i hi => by rw [at_put tc (by omega), ite_eq_right hi]
  have e' : ∀ i, 128 ≤ i → i < 904 ∨ 907 ≤ i → words.at (words.put c 905 (words.at a 905 + 1)) i = words.at a i := fun i h1 h2 => by rw [e i (by omega), S.rest i h1 (by omega)]
  have pc : words.at (words.put c 905 (words.at a 905 + 1)) 905 = words.at a 905 + 1 := by rw [at_put tc (by omega), ite_eq_left rfl, Nat.mod_eq_of_lt lp]
  refine ⟨H.same (tc.put (by omega) _) e' fun _ => ⟨on, by rw [e 2 (by omega), S.loop]; exact id⟩, fun G => ⟨fun _ ρ ρ' m m' T u C => ?_, G.asides H e'⟩⟩
  have next : ∀ m1 m1', Step m0 m0' a c ρ ρ' m1 m1' → 8 * (32 - m1.sp) < stack1 E.own → Twin E m0 m0' (words.at a 905 + 1) m1 m1' := fun m1 m1' s u1 => by
    obtain ⟨g, σ, σ', U, A, A'⟩ := s
    rw [← pc]
    refine followed G (by rw [e 906 (by omega), S.rest 906 (by omega) (by omega)]; exact on) (fun i hi => e i (by omega)) U u1 ?_
    exact C.on (by rw [S.loop]; exact id) g.next A A' fun i _ _ => e' i (by omega) (by omega)
  by_cases h23 : E.op (words.at a 905) = 23
  · have ec' : c = cfg_verify.step_call a E.cal := by rw [ec, h23, v23]
    rw [ec'] at next okc
    exact twin_call E ta T hn h23 H.mach H.stack u okc next
  · rw [ec] at next okc
    exact twin_plain E ta tp T hn h18 h20 h22 h23 H.stack u okc next

/-! ## The branch -/

theorem held_way (H : Held E head a) (on : words.at a 906 ≠ 0) {kind to : Nat} (W : Way a kind to b) : Held E head b := by
  have ht := H.top
  have e : ∀ i, 905 ≤ i → i ≠ 907 → words.at b i = words.at a i := fun i h1 h2 => W.same i (by omega)
  have e2 : words.at b 2 = words.at a 2 := W.same 2 (by omega)
  have p : ∀ j, j < words.at a 907 → path b j 2 = path a j 2 := fun j hj => W.same _ (by omega)
  have q : ∀ j, j < words.at b 907 → words.at a 907 ≤ j → path b j 2 = words.at a 2 := fun j h1 h2 => by
    rcases W.way with ⟨-, h⟩ | ⟨-, h, -, h'⟩
    · omega
    · obtain rfl : j = words.at a 907 := by omega
      rw [h' 2 (by omega), at_suppose H.tab _ _ _ (by unfold NoFact; omega)]
  refine ⟨W.tab, by rw [e _ (by omega) (by omega)]; exact H.mach, by rw [e _ (by omega) (by omega)]; exact H.head, by rw [e _ (by omega) (by omega)]; exact H.want,
    by rw [e _ (by omega) (by omega)]; exact H.stack, ?_, fun i j h1 h2 h3 => ?_, fun _ j h1 h2 => ?_⟩
  · rcases W.way with ⟨-, h⟩ | ⟨h1, h, -⟩ <;> omega
  · by_cases c : j < words.at a 907
    · rw [p j c]; rw [p i (by omega)] at h3; exact H.marks i j h1 c h3
    · rw [q j h2 (by omega)]
      by_cases c' : i < words.at a 907
      · rw [p i c'] at h3; exact H.mark on i c' h3
      · rw [q i (by omega) (by omega)] at h3; exact h3
  · rw [e2]
    by_cases c : j < words.at a 907
    · rw [p j c] at h2; exact H.mark on j c h2
    · rw [q j h1 (by omega)] at h2; exact h2

/-- On the way that is taken there is a path, or the opposite of its condition would hold. -/
theorem way_twin (H : Held E head a) {c : List Nat} {kind to : Nat} (k1 : 1 ≤ kind) (k6 : kind ≤ 6) (W : Way a kind to b) (T : Two m0 m0' (words.at a) ρ ρ' m m')
    (u : 8 * (32 - m.sp) < stack1 E.own) (C : Ctx E pb head m0 m0' a (words.at a) ρ ρ') (h5 : words.at a 5 ≠ 0)
    (r : Rel kind (val ρ (words.at a 4)) (val ρ (words.at a 5))) (r' : Rel kind (val ρ' (words.at a 4)) (val ρ' (words.at a 5)))
    (G : Goods E pb head m0 m0' c) (top : words.at b 907 ≤ words.at c 907) (e : ∀ i, 128 ≤ i → i < 128 + 128 * words.at b 907 → words.at c i = words.at b i)
    (e' : ∀ i, 896 ≤ i → i < 896 + words.at b 907 → words.at c i = words.at b i) (e'' : ∀ i, 912 ≤ i → i < 976 → words.at c i = words.at b i) : Twin E m0 m0' to m m' := by
  have ta := H.tab
  rcases W.way with ⟨s, -⟩ | ⟨-, h1, h2, h3⟩
  · exact absurd r ((rel_opposite k1 k6 _ _).mp (shown_sound T.one.zero ta T.one.facts s))
  have g := G.aside (words.at a 907) (by omega)
  rw [e' _ (by omega) (by omega), h2] at g
  have g := Good.congr (w' := words.at (facts.suppose a kind (words.at a 4) (words.at a 5))) (fun i hi => by rw [← h3 i hi]; exact (e _ (by omega) (by omega)).symm) g
  have s1 : words.at (facts.suppose a kind (words.at a 4) (words.at a 5)) 1 = words.at a 1 := at_suppose ta _ _ _ (by unfold NoFact; omega)
  have s0 : words.at (facts.suppose a kind (words.at a 4) (words.at a 5)) 0 = words.at a 0 := at_suppose ta _ _ _ (by unfold NoFact; omega)
  have s2 : words.at (facts.suppose a kind (words.at a 4) (words.at a 5)) 2 = words.at a 2 := at_suppose ta _ _ _ (by unfold NoFact; omega)
  obtain ⟨f4, f5⟩ := T.fresh.flag h5
  refine g ρ ρ' m m' ?_ u (C.on (by rw [s2]; exact id) (by rw [s0]; exact Nat.le_refl _) (.refl _ _) (.refl _ _) fun i h h' => by rw [e'' i h h', W.same i (by omega)])
  have := T.learned (w' := words.at (facts.suppose a kind (words.at a 4) (words.at a 5))) (fun i hi => at_suppose ta _ _ _ hi)
    ((suppose_more ta kind (words.at a 4) (words.at a 5)).weaken fun f ⟨h, h1, h2⟩ => ⟨h ρ r, h ρ' r', by rcases h1 with h | h <;> rw [h] <;> assumption, by rcases h2 with h | h <;> rw [h] <;> assumption⟩)
  show TwoS m0 m0' (fun i => words.at (facts.suppose a kind (words.at a 4) (words.at a 5)) 1 ≤ i) _ ρ ρ' m m'
  rw [s1]; exact this

theorem branch_does (H : Held E head a) (on : words.at a 906 ≠ 0) (hn : words.at a 905 < E.n) (tp : Tab E.prog) (h20 : E.op (words.at a 905) = 20)
    (ok : Ok (cfg_verify.step_branch a (E.x (words.at a 905)) (E.y (words.at a 905)) (E.z (words.at a 905)))) :
    Ok a ∧ Held E head (cfg_verify.step_branch a (E.x (words.at a 905)) (E.y (words.at a 905)) (E.z (words.at a 905))) ∧
      (Goods E pb head m0 m0' (cfg_verify.step_branch a (E.x (words.at a 905)) (E.y (words.at a 905)) (E.z (words.at a 905))) → Goods E pb head m0 m0' a) := by
  have ta := H.tab
  have ly : E.y (words.at a 905) < W64 := by unfold Fn.y; omega
  have lz : E.z (words.at a 905) < W64 := Nat.lt_trans (z_lt tp (words.at a 905)) (by decide)
  have ht := H.top
  generalize hk : E.x (words.at a 905) = kind at *
  generalize hy : E.y (words.at a 905) = to at *
  generalize hz : E.z (words.at a 905) = past at *
  unfold cfg_verify.step_branch at *
  dsimp only [cfg_verify.RIGHT, cfg_verify.LEFT] at *
  by_cases c1 : (words.at a 5 = 0 ∨ kind = 0) ∨ kind > 6
  · rw [ite_eq_left c1] at ok; exact absurd ok (fail_not_ok ta (by omega) (by omega))
  rw [ite_eq_right c1] at ok ⊢
  by_cases c2 : cfg_verify.both (words.at a 4) (words.at a 5) = 0
  · rw [ite_eq_left c2] at ok; exact absurd ok (fail_not_ok ta (by omega) (by omega))
  rw [ite_eq_right c2] at ok ⊢
  unfold cfg_verify.end_path cfg_verify.ON at *
  have h5 : words.at a 5 ≠ 0 := fun h => c1 (.inl (.inl h))
  have k1 : 1 ≤ kind := by omega
  have k6 : kind ≤ 6 := by omega
  have o16 : 1 ≤ facts.opposite kind ∧ facts.opposite kind ≤ 6 := by unfold facts.opposite; (repeat' split) <;> omega
  -- both ways, one after the other
  obtain ⟨t1, p1⟩ := one_way_tab ta ht (kind := kind) (to := to) ly
  generalize e1 : cfg_verify.one_way a kind to = a1 at *
  obtain ⟨t2, p2⟩ := one_way_tab t1 p1 (kind := facts.opposite kind) (to := past) lz
  generalize e2 : cfg_verify.one_way a1 (facts.opposite kind) past = a2 at *
  have ok2 := (ok_put t2 (by omega) (by omega)).mp ok
  obtain ⟨ok1, W2⟩ := one_way_does t1 (kind := facts.opposite kind) (to := past) p1 lz (by rw [e2]; exact ok2)
  obtain ⟨ok0, W1⟩ := one_way_does ta (kind := kind) (to := to) ht ly (by rw [e1]; exact ok1)
  rw [e2] at W2; rw [e1] at W1
  have H1 := held_way H on W1
  have on1 : words.at a1 906 ≠ 0 := by rw [W1.same 906 (by omega)]; exact on
  have H2 := held_way H1 on1 W2
  have e : ∀ i, i ≠ 906 → words.at (words.put a2 906 0) i = words.at a2 i := fun i hi => by rw [at_put t2 (by omega), ite_eq_right hi]
  have off : words.at (words.put a2 906 0) 906 = 0 := by rw [at_put t2 (by omega), ite_eq_left rfl]
  have top1 : words.at a 907 ≤ words.at a1 907 := by rcases W1.way with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
  have top2 : words.at a1 907 ≤ words.at a2 907 := by rcases W2.way with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
  have w4 := W1.same 4 (by omega); have w5 := W1.same 5 (by omega); have w0 := W1.same 0 (by omega); have w1 := W1.same 1 (by omega); have w2 := W1.same 2 (by omega)
  refine ⟨ok0, H2.same (t2.put (by omega) _) (fun i _ _ => e i (by omega)) fun h => absurd off h, fun G => ⟨fun _ ρ ρ' m m' T u C => ?_, fun j hj => ?_⟩⟩
  · obtain ⟨p, q, f, fp, fq⟩ := T.one.flag h5
    obtain ⟨p', q', f', fp', fq'⟩ := T.two.flag h5
    obtain ⟨c4, c5⟩ := (both_eq _ _).2.mp (show cfg_verify.both (words.at a 4) (words.at a 5) = 1 by have := (both_eq (words.at a 4) (words.at a 5)).1; omega)
    obtain ⟨s4, s5⟩ := T.same.flag h5
    have ep : p' = p := by have := s4 c4; omega
    have eq : q' = q := by have := s5 c5; omega
    rw [ep, eq] at f'
    rw [ep] at fp'; rw [eq] at fq'
    have T1 : Two m0 m0' (words.at a1) ρ ρ' m m' := by
      show TwoS m0 m0' (fun i => words.at a1 1 ≤ i) _ ρ ρ' m m'
      rw [w1]; exact T.congr fun i h1 h2 h3 => W1.same i (by omega)
    have C1 : Ctx E pb head m0 m0' a1 (words.at a1) ρ ρ' :=
      C.on (by rw [w2]; exact id) (Nat.le_of_eq w0.symm) (.refl _ _) (.refl _ _) fun i h1 h2 => W1.same i (by omega)
    refine twin_branch E hn h20 T.one.small T.two.small f f' (fun h => ?_) fun h => ?_
    · rw [hk] at h; rw [hy]
      have r := (holds_rel k1 k6 p q).mp h
      refine way_twin H k1 k6 W1 T u C h5 (by rw [← fp, ← fq]; exact r) (by rw [← fp', ← fq']; exact r) G (by rw [e _ (by omega)]; exact top2) (fun i h1 h2 => ?_) (fun i h1 h2 => ?_) fun i h1 h2 => ?_
      · rw [e i (by omega)]; exact W2.same i (by omega)
      · rw [e i (by omega)]; exact W2.same i (by omega)
      · rw [e i (by omega)]; exact W2.same i (by omega)
    · rw [hk] at h; rw [hz]
      have r : Rel (facts.opposite kind) (p : Int) q := (rel_opposite k1 k6 _ _).mpr fun r => h ((holds_rel k1 k6 p q).mpr r)
      exact way_twin H1 o16.1 o16.2 W2 T1 u C1 (by rw [w5]; exact h5) (by rw [w4, w5, ← fp, ← fq]; exact r) (by rw [w4, w5, ← fp', ← fq']; exact r) G
        (by rw [e _ (by omega)]; exact Nat.le_refl _) (fun i h1 h2 => e i (by omega)) (fun i h1 h2 => e i (by omega)) fun i h1 h2 => e i (by omega)
  · have same : ∀ i, (128 ≤ i ∧ i < 128 + 128 * words.at a 907 ∨ 896 ≤ i ∧ i < 896 + words.at a 907 ∨ 912 ≤ i ∧ i < 976) → words.at (words.put a2 906 0) i = words.at a i := fun i hi => by
      rw [e i (by omega), W2.same i (by omega), W1.same i (by omega)]
    have g := G.aside j (by rw [e _ (by omega)]; omega)
    rw [same _ (by omega)] at g
    exact (Good.congr (fun i hi => (same _ (by omega)).symm) g).asBefore fun i h1 h2 => same i (by omega)

end

end OdeVerify
