import Enter
/-!
# All paths

`cfg_sound`: **if `verify_cfg` says 0, the function keeps its contract** (`Keeps`), given that the one it calls keeps its own.
-/

namespace OdeVerify

section
variable {E : Fn} {pb : List Nat} {head : Nat} {m0 m0' m m' : M} {S : Nat → Prop} {a b : List Nat} {ρ ρ' σ σ' : Nat → Nat}

/-! ## One step -/

/-- An instruction, with the path marked as it is. -/
theorem at_does (H : Held E head a) (on : words.at a 906 ≠ 0) (hn : words.at a 905 < E.n) (h1024 : E.n ≤ 1024) (tp : Tab E.prog)
    (ok : Ok (cfg_verify.step_at a (words.at E.prog (words.at a 905)) (words.at a 905) E.cal)) :
    Held E head (cfg_verify.step_at a (words.at E.prog (words.at a 905)) (words.at a 905) E.cal) ∧
      (Goods E pb head m0 m0' (cfg_verify.step_at a (words.at E.prog (words.at a 905)) (words.at a 905) E.cal) → Goods E pb head m0 m0' a) := by
  have e : cfg_verify.step_at a (words.at E.prog (words.at a 905)) (words.at a 905) E.cal =
      if E.op (words.at a 905) = 18 then cfg_verify.step_return a
      else if E.op (words.at a 905) = 20 then cfg_verify.step_branch a (E.x (words.at a 905)) (E.y (words.at a 905)) (E.z (words.at a 905))
      else if E.op (words.at a 905) = 22 then words.put a 905 (E.x (words.at a 905))
      else words.put (cfg_verify.step_plain a (E.op (words.at a 905)) (E.x (words.at a 905)) (E.y (words.at a 905)) (E.z (words.at a 905)) E.cal) 905 (words.at a 905 + 1) := rfl
  rw [e] at ok ⊢
  by_cases h18 : E.op (words.at a 905) = 18
  · rw [ite_eq_left h18] at ok ⊢; exact (return_does H hn h18 ok).2
  rw [ite_eq_right h18] at ok ⊢
  by_cases h20 : E.op (words.at a 905) = 20
  · rw [ite_eq_left h20] at ok ⊢; exact (branch_does H on hn tp h20 ok).2
  rw [ite_eq_right h20] at ok ⊢
  by_cases h22 : E.op (words.at a 905) = 22
  · rw [ite_eq_left h22] at ok ⊢; exact (jump_does H on hn h22 ok).2
  rw [ite_eq_right h22] at ok ⊢
  exact plain_does H on hn tp h18 h20 h22 rfl ok (Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hn h1024)) (by decide))

/-- **One step** of the verifier, whatever it does. -/
theorem step_does (H : Held E head a) (h1024 : E.n ≤ 1024) (tp : Tab E.prog) (ok : Ok (cfg_verify.step a E.prog E.n pb E.cal)) :
    (words.at a 906 = 0 ∧ words.at a 907 = 0) ∨
      Held E head (cfg_verify.step a E.prog E.n pb E.cal) ∧ (Goods E pb head m0 m0' (cfg_verify.step a E.prog E.n pb E.cal) → Goods E pb head m0 m0' a) := by
  have ta := H.tab
  unfold cfg_verify.step at *
  dsimp only [cfg_verify.PC, cfg_verify.LOOP, cfg_verify.WHY, cfg_verify.ON, cfg_verify.HEAD] at *
  by_cases c1 : words.at a 904 ≠ 0
  · rw [ite_eq_left c1] at ok; exact absurd ok c1
  rw [ite_eq_right c1] at ok ⊢
  by_cases c2 : words.at a 906 = 0
  · rw [ite_eq_left c2] at ok ⊢
    by_cases t : words.at a 907 = 0
    · exact .inl ⟨c2, t⟩
    · exact .inr ⟨held_take_up H t, goods_take_up H c2 t⟩
  rw [ite_eq_right c2] at ok ⊢
  by_cases c3 : words.at a 905 ≥ E.n
  · rw [ite_eq_left c3] at ok; exact absurd ok (fail_not_ok ta (by omega) (by omega))
  rw [ite_eq_right c3] at ok ⊢
  have hn : words.at a 905 < E.n := by omega
  right
  by_cases c4 : words.at a 905 = words.at a 909 ∧ words.at a 2 = 0
  · rw [ite_eq_left c4] at ok ⊢; exact (enter_does H c2 (by rw [c4.1, H.head]) c4.2 ok).2
  rw [ite_eq_right c4] at ok ⊢
  by_cases c5 : words.at a 905 = words.at a 909 ∧ words.at a 2 = 1
  · rw [ite_eq_left c5] at ok ⊢; exact (again_does H (by rw [c5.1, H.head]) (by omega) ok).2
  rw [ite_eq_right c5] at ok ⊢
  by_cases c6 : words.at a 2 = 2
  · rw [ite_eq_left c6] at ok ⊢
    have t1 := ta.put (i := 2) (by omega) 1
    have e : ∀ i, i ≠ 2 → words.at (words.put a 2 1) i = words.at a i := fun i hi => by rw [at_put ta (by omega), ite_eq_right hi]
    have e2 : words.at (words.put a 2 1) 2 = 1 := by rw [at_put ta (by omega), ite_eq_left rfl]
    have H1 : Held E head (words.put a 2 1) := H.same t1 (fun i _ _ => e i (by omega)) fun _ => ⟨c2, fun _ => by rw [e2]; decide⟩
    rw [← e 905 (by omega)] at ok hn ⊢
    obtain ⟨h1, h2⟩ := at_does (pb := pb) (m0 := m0) (m0' := m0') H1 (by rw [e _ (by omega)]; exact c2) hn h1024 tp ok
    refine ⟨h1, fun G => ?_⟩
    have G1 := h2 G
    refine ⟨fun _ ρ ρ' m m' T u C => ?_, G1.asides H fun i _ _ => e i (by omega)⟩
    rw [← e 905 (by omega)]
    refine G1.followed (by rw [e _ (by omega)]; exact c2) ρ ρ' m m' ?_ u (C.on (fun _ => by rw [c6]; decide) (by rw [e _ (by omega)]; exact Nat.le_refl _) (.refl _ _) (.refl _ _) fun i _ _ => e i (by omega))
    show TwoS m0 m0' (fun i => words.at (words.put a 2 1) 1 ≤ i) _ ρ ρ' m m'
    rw [e 1 (by omega)]
    exact T.congr fun i _ h _ => e i h
  · rw [ite_eq_right c6] at ok ⊢
    exact at_does H c2 hn h1024 tp ok

/-! ## All of them -/

theorem steps_zero (a prog pb cal : List Nat) (n : Nat) : cfg_verify.steps a prog n pb cal 0 = a := by rw [cfg_verify.steps]; simp
theorem steps_succ (a prog pb cal : List Nat) (n k : Nat) : cfg_verify.steps a prog n pb cal (k + 1) = cfg_verify.step (cfg_verify.steps a prog n pb cal k) prog n pb cal := by
  rw [cfg_verify.steps]; simp
theorem steps_first (a prog pb cal : List Nat) (n k : Nat) : cfg_verify.steps a prog n pb cal (k + 1) = cfg_verify.steps (cfg_verify.step a prog n pb cal) prog n pb cal k := by
  induction k with
  | zero => rw [steps_succ, steps_zero, steps_zero]
  | succ k ih => rw [steps_succ, ih, ← steps_succ]

theorem ok_steps {prog pb cal : List Nat} {n k : Nat} (ok : Ok (cfg_verify.steps a prog n pb cal k)) : Ok a := by
  induction k with
  | zero => rwa [steps_zero] at ok
  | succ k ih =>
    rw [steps_succ] at ok
    refine ih (Classical.not_not.mp fun h => ?_)
    unfold cfg_verify.step at ok; dsimp only [cfg_verify.WHY] at ok
    rw [ite_eq_left h] at ok; exact h ok

/-- If no path is left in the end, and nothing was refused, every path was good. -/
theorem all_good (h1024 : E.n ≤ 1024) (tp : Tab E.prog) (k : Nat) : ∀ a, Held E head a → Ok (cfg_verify.steps a E.prog E.n pb E.cal k) →
    words.at (cfg_verify.steps a E.prog E.n pb E.cal k) 906 = 0 → words.at (cfg_verify.steps a E.prog E.n pb E.cal k) 907 = 0 → Goods E pb head m0 m0' a := by
  induction k with
  | zero =>
    intro a _ _ off top
    rw [steps_zero] at off top
    exact ⟨fun on => absurd off on, fun j hj => by omega⟩
  | succ k ih =>
    intro a H ok off top
    rw [steps_first] at ok off top
    rcases step_does (m0 := m0) (m0' := m0') H h1024 tp (ok_steps ok) with ⟨o, t⟩ | ⟨H1, back⟩
    · exact ⟨fun on => absurd o on, fun j hj => by omega⟩
    · exact back (ih _ H1 ok off top)

/-! ## The start -/

theorem entry_zero (a : List Nat) : cfg_verify.entry_n a 0 = a := by rw [cfg_verify.entry_n]; simp
theorem entry_succ (a : List Nat) (n : Nat) : cfg_verify.entry_n a (n + 1) = cfg_verify.set (cfg_verify.entry_n a n) n (facts.just n 0) := by rw [cfg_verify.entry_n]; simp
theorem params_zero (a own : List Nat) (mach : Nat) : cfg_verify.entry_params_n a mach own 0 = a := by rw [cfg_verify.entry_params_n]; simp
theorem params_succ (a own : List Nat) (mach n : Nat) : cfg_verify.entry_params_n a mach own (n + 1) = cfg_verify.entry_param (cfg_verify.entry_params_n a mach own n) mach own n := by
  rw [cfg_verify.entry_params_n]; simp

theorem at_entry (ta : Tab a) {n : Nat} (hn : n ≤ 16) : Tab (cfg_verify.entry_n a n) ∧ ∀ i, words.at (cfg_verify.entry_n a n) i = if 16 ≤ i ∧ i < 16 + n then facts.just (i - 16) 0 else words.at a i := by
  induction n with
  | zero => rw [entry_zero]; exact ⟨ta, fun i => by rw [ite_eq_right (by omega)]⟩
  | succ n ih =>
    obtain ⟨t, e⟩ := ih (by omega)
    rw [entry_succ]
    refine ⟨(grows_set t (by omega)).tab, fun i => ?_⟩
    rw [at_set t (by omega) (just_parts (by omega) (by omega)).2.2.1, e]
    by_cases c : i = 16 + n
    · rw [ite_eq_left c, ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right c]
      by_cases d : 16 ≤ i ∧ i < 16 + n
      · rw [ite_eq_left d, ite_eq_left (by omega)]
      · rw [ite_eq_right d, ite_eq_right (by omega)]

theorem Stays.params (h : Stays a b) {mach : Nat} (own : List Nat) {n : Nat} (hn : n ≤ 4) : Stays a (cfg_verify.entry_params_n b mach own n) := by
  induction n with
  | zero => rw [params_zero]; exact h
  | succ n ih =>
    have l := arg_reg_lt mach (k := n) (by omega)
    rw [params_succ]; unfold cfg_verify.entry_param; dsimp only
    split
    · exact (ih (by omega)).set (by omega) _
    · exact (((ih (by omega)).set (by omega) _).learn _ _ _ _).learn _ _ _ _

/-- The parameters: which may show, and in what range they are. -/
theorem params_two (I : Entry E m0) (I' : Entry E m0') (sh : shown E.mach E.own m0 = shown E.mach E.own m0') (ta : Tab a) (T : TwoS m0 m0' S (words.at a) ρ ρ' m0 m0') {n : Nat} (hn : n ≤ 4) :
    words.at (cfg_verify.entry_params_n a E.mach E.own n) 0 = words.at a 0 ∧ TwoS m0 m0' S (words.at (cfg_verify.entry_params_n a E.mach E.own n)) ρ ρ' m0 m0' := by
  induction n with
  | zero => rw [params_zero]; exact ⟨rfl, T⟩
  | succ n ih =>
    obtain ⟨n0, U⟩ := ih (by omega)
    have tb := ((Stays.refl ta).params (mach := E.mach) E.own (n := n) (by omega)).tab
    have low := U.fresh.next
    have l := arg_reg_lt E.mach (k := n) (by omega)
    rw [params_succ]
    unfold cfg_verify.entry_param
    dsimp only [fn_contract.PARAM]
    generalize cfg_verify.entry_params_n a E.mach E.own n = b at *
    have c2 : words.at E.own (12 + 4 * n) % 2 ≤ 1 := by omega
    obtain ⟨j1, j2, j3, j4⟩ := just_parts (s := fn_contract.arg_reg E.mach n) (c := words.at E.own (12 + 4 * n) % 2) (by omega) c2
    have v1 := j4 ρ; have v2 := j4 ρ'
    rw [U.one.entry _ l] at v1; rw [U.two.entry _ l] at v2
    have same : facts.clean (facts.just (fn_contract.arg_reg E.mach n) (words.at E.own (12 + 4 * n) % 2)) = 1 → m0.g (fn_contract.arg_reg E.mach n) = m0'.g (fn_contract.arg_reg E.mach n) := fun h => by
      rw [j2] at h
      have := List.map_inj_left.mp sh n (List.mem_range.mpr (by omega))
      rwa [ite_eq_right (by omega), ite_eq_right (by omega)] at this
    have tc : Tab (cfg_verify.set b (fn_contract.arg_reg E.mach n) (facts.just (fn_contract.arg_reg E.mach n) (words.at E.own (12 + 4 * n) % 2))) := (grows_set tb (by omega)).tab
    have V := U.set (S' := S) (i := fn_contract.arg_reg E.mach n) (by omega) (fun j _ => at_set tb (by omega) j3 j) (fun _ h => .inl h) (by rw [j1]; omega) v1.symm v2.symm (I.small.1 _) (I'.small.1 _) same
    rw [mset_reg_self m0 l, mset_reg_self m0' l] at V
    have c0 : words.at (cfg_verify.set b (fn_contract.arg_reg E.mach n) (facts.just (fn_contract.arg_reg E.mach n) (words.at E.own (12 + 4 * n) % 2))) 0 = words.at a 0 := by
      rw [at_set tb (by omega) j3, ite_eq_right (by omega), n0]
    generalize facts.just (fn_contract.arg_reg E.mach n) (words.at E.own (12 + 4 * n) % 2) = v at *
    generalize cfg_verify.set b (fn_contract.arg_reg E.mach n) v = c at *
    split
    · exact ⟨c0, V⟩
    next r =>
      obtain ⟨r1, r2⟩ := I.args n (by omega) r
      obtain ⟨r1', r2'⟩ := I'.args n (by omega) r
      unfold param at r1 r2 r1' r2'
      have num := fun k => number_parts k
      have sv : facts.sym v < words.at c 0 := by rw [j1, c0, ← n0]; omega
      have sn : ∀ k, facts.sym (facts.number k) < words.at c 0 := fun k => by rw [(num k).1, c0, ← n0]; omega
      obtain ⟨g1, V1⟩ := learn_two tc V (v := facts.number (words.at E.own (12 + 4 * n + 2))) (p := 0) (u := v) (q := 0) (sn _) sv
        (.inr ⟨by rw [(num _).2.2.2 ρ U.one.zero, v1]; omega, by rw [(num _).2.2.2 ρ' U.two.zero, v2]; omega⟩)
      have k1 : words.at (facts.learn c (facts.number (words.at E.own (12 + 4 * n + 2))) 0 v 0) 0 = words.at c 0 := at_learn tc _ _ _ _ (by unfold NoFact; omega)
      obtain ⟨g2, V2⟩ := learn_two g1.tab V1 (v := v) (p := 0) (u := facts.number (words.at E.own (12 + 4 * n + 3))) (q := 0) (by rw [k1]; exact sv) (by rw [k1]; exact sn _)
        (.inr ⟨by rw [(num _).2.2.2 ρ U.one.zero, v1]; omega, by rw [(num _).2.2.2 ρ' U.two.zero, v2]; omega⟩)
      exact ⟨by rw [at_learn g1.tab _ _ _ _ (by unfold NoFact; omega), k1, c0], V2⟩

/-- The numbers at the start: those of the registers. -/
def first (m0 : M) : Nat → Nat := fun s => if s < 16 then m0.g s else 0

/-- The table at the start, before the parameters. -/
theorem first_two (I : Entry E m0) (I' : Entry E m0') :
    ∃ a, a = words.put (words.put (cfg_verify.entry_n words.clear 16) 0 32) 1 32 ∧ Tab a ∧ (∀ i, 64 ≤ i ∨ i = 2 → words.at a i = 0) ∧ words.at a 1 = 32 ∧
      TwoS m0 m0' (fun i => 32 ≤ i) (words.at a) (first m0) (first m0') m0 m0' := by
  obtain ⟨t1, e1⟩ := at_entry tab_clear (n := 16) (by omega)
  have t2 := t1.put (i := 0) (by omega) 32
  have t3 := t2.put (i := 1) (by omega) 32
  have W : ∀ i, words.at (words.put (words.put (cfg_verify.entry_n words.clear 16) 0 32) 1 32) i = if i = 1 then 32 else if i = 0 then 32 else if 16 ≤ i ∧ i < 32 then facts.just (i - 16) 0 else 0 := fun i => by
    rw [at_put t2 (by omega), at_put t1 (by omega), e1, at_clear]
  refine ⟨_, rfl, t3, fun i hi => by rw [W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)], by rw [W, ite_eq_left rfl], ?_⟩
  have w0 : words.at (words.put (words.put (cfg_verify.entry_n words.clear 16) 0 32) 1 32) 0 = 32 := by rw [W, ite_eq_right (by omega), ite_eq_left rfl]
  have w1 : words.at (words.put (words.put (cfg_verify.entry_n words.clear 16) 0 32) 1 32) 1 = 32 := by rw [W, ite_eq_left rfl]
  have w3 : words.at (words.put (words.put (cfg_verify.entry_n words.clear 16) 0 32) 1 32) 3 = 0 := by rw [W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have w5 : words.at (words.put (words.put (cfg_verify.entry_n words.clear 16) 0 32) 1 32) 5 = 0 := by rw [W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have reg : ∀ r, r < 16 → words.at (words.put (words.put (cfg_verify.entry_n words.clear 16) 0 32) 1 32) (16 + r) = facts.just r 0 := fun r hr => by
    rw [W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have slot : ∀ i, 16 ≤ i → i < 48 → words.at (words.put (words.put (cfg_verify.entry_n words.clear 16) 0 32) 1 32) (16 + i) = 0 := fun i h1 h2 => by
    rw [W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  generalize words.put (words.put (cfg_verify.entry_n words.clear 16) 0 32) 1 32 = a at *
  have inv : ∀ {m0}, Entry E m0 → Inv m0 (fun i => 32 ≤ i) (words.at a) (first m0) m0 := fun {m0} I =>
    ⟨by simp [first], fun s => by unfold first; split; exact I.small.1 _; omega, fun r hr => by simp [first, hr], by rw [I.sp, w1],
      fun r hr => by rw [reg r hr, (just_parts (by omega) (by omega)).2.2.2]; simp [first, hr], fun i hi h => by omega, fun h => absurd w5 h, fun k _ h => by omega, I.small⟩
  refine ⟨⟨by omega, by omega, fun i hi => ?_, fun h => absurd w5 h, fun k _ h => by omega⟩, inv I, inv I', ⟨fun i hi c => ?_, fun h => absurd w5 h⟩⟩
  · by_cases h : i < 16
    · rw [reg i h, (just_parts (by omega) (by omega)).1]; omega
    · rw [slot i (by omega) hi, w0]; decide
  · by_cases h : i < 16
    · rw [reg i h, (just_parts (by omega) (by omega)).2.1] at c; omega
    · rw [slot i (by omega) hi] at c; exact absurd c (by decide)

theorem wanted_lt (own : List Nat) (mach : Nat) : cfg_verify.wanted own mach < W64 := by
  unfold cfg_verify.wanted
  dsimp only [fn_contract.RESULT, fn_contract.VALUE, fn_contract.KIND, facts.ZERO]
  split
  · exact (cell_parts (by omega) (num_lt _) (by omega)).2.2.2
  · have := arg_reg_lt mach (k := words.at own 4 % 4) (by omega)
    exact (just_parts (by omega) (by omega)).2.2.1

theorem begin_does (to : Tab E.own) (hm : E.mach < W64) (hh : head < W64) (I : Entry E m0) (I' : Entry E m0') (sh : shown E.mach E.own m0 = shown E.mach E.own m0') :
    Held E head (cfg_verify.begin words.clear E.own E.mach head) ∧ words.at (cfg_verify.begin words.clear E.own E.mach head) 906 ≠ 0 ∧
      words.at (cfg_verify.begin words.clear E.own E.mach head) 905 = 0 ∧ words.at (cfg_verify.begin words.clear E.own E.mach head) 2 = 0 ∧
      ∃ ρ ρ', Two m0 m0' (words.at (cfg_verify.begin words.clear E.own E.mach head)) ρ ρ' m0 m0' := by
  obtain ⟨a, ea, ta, zero, a1, T⟩ := first_two I I'
  have S := (Stays.refl ta).params (mach := E.mach) E.own (n := 4) (by omega)
  obtain ⟨-, U⟩ := params_two I I' sh ta T (n := 4) (by omega)
  unfold cfg_verify.begin
  dsimp only [cfg_verify.NEXT, cfg_verify.SP, cfg_verify.ON, cfg_verify.MACH, cfg_verify.HEAD, cfg_verify.WANT, cfg_verify.STACK, fn_contract.STACK]
  rw [← ea]
  generalize cfg_verify.entry_params_n a E.mach E.own 4 = b at *
  have t0 := S.tab
  have t1 := t0.put (i := 906) (by omega) 1
  have t2 := t1.put (i := 908) (by omega) E.mach
  have t3 := t2.put (i := 909) (by omega) head
  have t4 := t3.put (i := 910) (by omega) (cfg_verify.wanted E.own E.mach)
  have t5 := t4.put (i := 911) (by omega) (words.at E.own 5)
  have W : ∀ i, words.at (words.put (words.put (words.put (words.put (words.put b 906 1) 908 E.mach) 909 head) 910 (cfg_verify.wanted E.own E.mach)) 911 (words.at E.own 5)) i =
      if i = 911 then words.at E.own 5 else if i = 910 then cfg_verify.wanted E.own E.mach else if i = 909 then head else if i = 908 then E.mach else if i = 906 then 1 else words.at b i := fun i => by
    rw [at_put t4 (by omega), at_put t3 (by omega), at_put t2 (by omega), at_put t1 (by omega), at_put t0 (by omega), Nat.mod_eq_of_lt (wanted_lt _ _), Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hm,
      Nat.mod_eq_of_lt (at_lt to 5)]
  generalize words.put (words.put (words.put (words.put (words.put b 906 1) 908 E.mach) 909 head) 910 (cfg_verify.wanted E.own E.mach)) 911 (words.at E.own 5) = c at *
  have low : ∀ i, i < 906 → words.at c i = words.at b i := fun i hi => by
    rw [W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have top : words.at c 907 = 0 := by
    rw [W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), S.rest _ (by omega) (by omega), zero _ (by omega)]
  refine ⟨⟨t5, by rw [W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl], by rw [W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl],
    by rw [W, ite_eq_right (by omega), ite_eq_left rfl], by rw [W, ite_eq_left rfl]; rfl, by omega, fun i j _ h => by omega, fun _ j h => by omega⟩, ?_, ?_, ?_, first m0, first m0', ?_⟩
  · rw [W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; decide
  · rw [low _ (by omega), S.rest _ (by omega) (by omega), zero _ (by omega)]
  · rw [low _ (by omega), S.loop, zero _ (by omega)]
  · have b1 : words.at c 1 = 32 := by rw [low 1 (by omega), ← U.one.sp, I.sp]
    show TwoS m0 m0' (fun i => words.at c 1 ≤ i) _ _ _ m0 m0'
    rw [b1]
    exact U.congr fun i hi _ _ => low i (by omega)

end

/-- **If `verify_cfg` says 0, the function keeps its contract.** `prog` is a table of n operations, `own` the record of its contract, `cal` that of
the function it calls; `head` and `pb` are what the proof says of the loop, and may be anything. -/
theorem cfg_sound {prog own cal pb : List Nat} {n mach head : Nat} (tp : Tab prog) (to : Tab own) (hn : n ≤ 1024) (hm : mach < W64) (hh : head < W64) (hs : 0 < words.at own 5)
    (v : cfg_verify.verify_cfg prog n mach head pb own cal = 0) : Keeps ⟨mach, prog, n, own, cal⟩ := by
  unfold cfg_verify.verify_cfg cfg_verify.verdict at v
  dsimp only [cfg_verify.WHY, cfg_verify.ON, cfg_verify.TOP] at v
  split at v
  next h => exact absurd v h
  next h =>
    split at v
    · cases v
    next h2 =>
      have twins : ∀ m m', Entry ⟨mach, prog, n, own, cal⟩ m → Entry ⟨mach, prog, n, own, cal⟩ m' → shown mach own m = shown mach own m' → Twin ⟨mach, prog, n, own, cal⟩ m m' 0 m m' := by
        intro m m' I I' s
        obtain ⟨H, on, pc, l, ρ, ρ', T⟩ := begin_does (E := ⟨mach, prog, n, own, cal⟩) to hm hh I I' s
        have G := all_good (E := ⟨mach, prog, n, own, cal⟩) (pb := pb) (m0 := m) (m0' := m') hn tp 256 _ H (Classical.not_not.mp h) (Classical.not_not.mp fun k => h2 (.inl k)) (Classical.not_not.mp fun k => h2 (.inr k))
        have g := G.followed on ρ ρ' m m' T (by rw [I.sp]; exact hs) fun h => absurd l h
        rwa [pc] at g
      exact ⟨fun m I => (twins m m I I rfl).one, fun m m' I I' s => (twins m m' I I' s).same⟩

end OdeVerify
