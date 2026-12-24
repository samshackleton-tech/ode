import Each
/-!
# A call

The verifier asks that the arguments are in the ranges of the contract of the function called, and that what that contract lets
show is the same in both runs. Afterwards it knows what the contract says: the result, and which registers are kept.
-/

namespace OdeVerify

section
variable {m0 m0' m m' : M} {S : Nat → Prop} {a : List Nat} {ρ ρ' : Nat → Nat}

/-- A path knows nothing of the flags, of the slots not in use, and of registers that there are not. -/
theorem TwoS.other (T : TwoS m0 m0' S (words.at a) ρ ρ' m m') (h5 : words.at a 5 = 0) {m1 m1' : M}
    (h : m1.sp = m.sp ∧ (∀ r, r < 16 → m1.g r = m.g r) ∧ (∀ i, S i → m1.sl i = m.sl i) ∧ (∀ r, m1.g r < W64) ∧ ∀ i, m1.sl i < W64)
    (h' : m1'.sp = m'.sp ∧ (∀ r, r < 16 → m1'.g r = m'.g r) ∧ (∀ i, S i → m1'.sl i = m'.sl i) ∧ (∀ r, m1'.g r < W64) ∧ ∀ i, m1'.sl i < W64) :
    TwoS m0 m0' S (words.at a) ρ ρ' m1 m1' :=
  ⟨T.fresh, { T.one with sp := by rw [h.1]; exact T.one.sp, reg := fun r hr => by rw [h.2.1 r hr]; exact T.one.reg r hr, slot := fun i hi hS => by rw [h.2.2.1 i hS]; exact T.one.slot i hi hS,
                         flag := fun f => absurd h5 f, small := h.2.2.2 },
    { T.two with sp := by rw [h'.1]; exact T.two.sp, reg := fun r hr => by rw [h'.2.1 r hr]; exact T.two.reg r hr, slot := fun i hi hS => by rw [h'.2.2.1 i hS]; exact T.two.slot i hi hS,
                 flag := fun f => absurd h5 f, small := h'.2.2.2 }, T.same⟩

theorem lose_zero (a : List Nat) (mach : Nat) : cfg_verify.lose_n a mach 0 = a := by rw [cfg_verify.lose_n]; simp
theorem lose_succ (a : List Nat) (mach n : Nat) : cfg_verify.lose_n a mach (n + 1) =
    if cfg_verify.outlives_call mach n = 1 then cfg_verify.lose_n a mach n else cfg_verify.set_new (cfg_verify.lose_n a mach n) n 0 := by
  rw [cfg_verify.lose_n]; simp

theorem tab_lose (ta : Tab a) (mach : Nat) {n : Nat} (h : n ≤ 16) : Tab (cfg_verify.lose_n a mach n) := by
  induction n with
  | zero => rw [lose_zero]; exact ta
  | succ n ih =>
    rw [lose_succ]; split
    · exact ih (by omega)
    · exact tab_set_new (ih (by omega)) (by omega) 0

/-- m, but the first n registers, where a call may change them, as they are in m1. -/
def lost (mach : Nat) (m m1 : M) (n : Nat) : M := { m with g := fun r => if r < n ∧ cfg_verify.outlives_call mach r ≠ 1 then m1.g r else m.g r }

theorem lost_zero (mach : Nat) (m m1 : M) : lost mach m m1 0 = m := by simp [lost]
theorem lost_same {mach n : Nat} (m m1 : M) (h : cfg_verify.outlives_call mach n = 1) : lost mach m m1 (n + 1) = lost mach m m1 n := by
  unfold lost; congr; funext r
  by_cases e : r = n
  · subst e; simp [h]
  · by_cases l : r < n
    · simp [l, Nat.lt_succ_of_lt l]
    · have : ¬ r < n + 1 := by omega
      simp [l, this]
theorem lost_set {mach n : Nat} (hn : n < 16) (m m1 : M) (h : cfg_verify.outlives_call mach n ≠ 1) : lost mach m m1 (n + 1) = mset (lost mach m m1 n) n (m1.g n) := by
  rw [mset_reg hn]
  unfold lost upd; congr; funext r
  by_cases e : r = n
  · subst e; simp [h]
  · by_cases l : r < n
    · simp [l, Nat.lt_succ_of_lt l, e]
    · have : ¬ r < n + 1 := by omega
      simp [l, this, e]

/-- What the registers hold that a call may change is not known: new symbols. -/
theorem lose_two (ta : Tab a) (T : TwoS m0 m0' S (words.at a) ρ ρ' m m') (mach : Nat) {m1 m1' : M} (s1 : ∀ r, m1.g r < W64) (s1' : ∀ r, m1'.g r < W64) {n : Nat} (h : n ≤ 16)
    (ok : Ok (cfg_verify.lose_n a mach n)) : Ok a ∧ StepS m0 m0' S a (cfg_verify.lose_n a mach n) ρ ρ' (lost mach m m1 n) (lost mach m' m1' n) := by
  induction n with
  | zero => rw [lose_zero] at ok ⊢; rw [lost_zero, lost_zero]; exact ⟨ok, .now (.refl ta) T⟩
  | succ n ih =>
    rw [lose_succ] at ok ⊢
    by_cases o : cfg_verify.outlives_call mach n = 1
    · rw [ite_eq_left o] at ok ⊢; rw [lost_same m m1 o, lost_same m' m1' o]; exact ih (by omega) ok
    · rw [ite_eq_right o] at ok ⊢
      have tb := tab_lose ta mach (n := n) (by omega)
      obtain ⟨k, st⟩ := ih (by omega) (ok_of_set_new tb (by omega) ok)
      refine ⟨k, st.trans fun σ σ' U => ?_⟩
      rw [lost_set (by omega) m m1 o, lost_set (by omega) m' m1' o]
      exact (set_new_two tb U (c := 0) (by omega) (by omega) ok (fun j h => .inl h) (s1 _) (s1' _) (by omega)).2.1

theorem le_one {v p u q : Nat} (h : facts.le a v p u q ≠ 0) : facts.le a v p u q = 1 := by
  unfold facts.le at *
  dsimp only at *
  split at h
  next c => rw [ite_eq_left c]
  · exact absurd rfl h

theorem clean_one {v : Nat} (h : facts.clean v ≠ 0) : facts.clean v = 1 := by have := clean_le v; omega

theorem args_ok_all {cal : List Nat} {n : Nat} (h : cfg_verify.args_ok_n a cal n ≠ 0) {k : Nat} (hk : k < n) : cfg_verify.arg_ok a cal k ≠ 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cfg_verify.args_ok_n] at h
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one, Nat.lt_add_one, ↓reduceDIte] at h
    split at h
    · exact absurd rfl h
    next c =>
      by_cases e : k = n
      · subst e; exact h
      · exact ih c (by omega)

theorem arg_reg_lt (mach : Nat) {k : Nat} (h : k < 4) : fn_contract.arg_reg mach k < 16 := by unfold fn_contract.arg_reg; split; (repeat' split) <;> omega; omega

/-- What `arg_ok` asks of an argument. -/
theorem arg_ok_two (ta : Tab a) (T : TwoS m0 m0' S (words.at a) ρ ρ' m m') {cal : List Nat} {k mach : Nat} (hm : words.at a 908 = mach) (hk : k < 4) (h : cfg_verify.arg_ok a cal k ≠ 0) :
    (words.at cal (12 + 4 * k) ≠ 0 → m.g (param mach k) = m'.g (param mach k)) ∧
    (words.at cal (12 + 4 * k + 1) ≠ 0 →
      (words.at cal (12 + 4 * k + 2) % 1099511627776 ≤ m.g (param mach k) ∧ m.g (param mach k) ≤ words.at cal (12 + 4 * k + 3) % 1099511627776) ∧
      (words.at cal (12 + 4 * k + 2) % 1099511627776 ≤ m'.g (param mach k) ∧ m'.g (param mach k) ≤ words.at cal (12 + 4 * k + 3) % 1099511627776)) := by
  obtain ⟨-, h1, h2, h3⟩ := T.reg (arg_reg_lt mach hk)
  unfold cfg_verify.arg_ok at h
  dsimp only [cfg_verify.cell, cfg_verify.REG, cfg_verify.MACH, fn_contract.PARAM] at h
  rw [hm] at h
  unfold param
  generalize words.at a (16 + fn_contract.arg_reg mach k) = v at *
  split at h
  · exact absurd rfl h
  next c1 =>
    refine ⟨fun hs => h3 (clean_one fun e => c1 ⟨hs, e⟩), fun hr => ?_⟩
    rw [ite_eq_right hr] at h
    split at h
    · exact absurd rfl h
    next c2 =>
      have l1 := le_one c2; have l2 := le_one h
      have p := fun k => (number_parts k).2.2.2
      have a1 := le_sound T.one.zero ta T.one.facts l1; have a2 := le_sound T.one.zero ta T.one.facts l2
      have b1 := le_sound T.two.zero ta T.two.facts l1; have b2 := le_sound T.two.zero ta T.two.facts l2
      rw [p _ ρ T.one.zero] at a1 a2
      rw [p _ ρ' T.two.zero] at b1 b2
      omega

/-- **A call.** If the verifier does not refuse, both runs can make it, with arguments that look the same where they may show; and however the function
called does what its contract says, the path goes on beside the two runs. -/
theorem call_two (E : Fn) (ta : Tab a) (T : Two m0 m0' (words.at a) ρ ρ' m m') (hm : words.at a 908 = E.mach) (ok : Ok (cfg_verify.step_call a E.cal)) :
    Ok a ∧ (InRange E.mach E.cal m ∧ InRange E.mach E.cal m' ∧ shown E.mach E.cal m = shown E.mach E.cal m') ∧
    8 * (32 - m.sp) + cfg_verify.link_bytes E.mach + stack1 E.cal % 1099511627776 ≤ words.at a 911 ∧
    ∀ m1 m1', Called E m m1 → Called E m' m1' → Step m0 m0' a (cfg_verify.step_call a E.cal) ρ ρ' m1 m1' := by
  have nx := T.fresh.next
  unfold cfg_verify.step_call at *
  dsimp only [cfg_verify.MACH, cfg_verify.SP, cfg_verify.STACK, fn_contract.STACK, facts.NONE_ADDED] at *
  rw [hm] at ok ⊢
  by_cases c1 : words.at a 1 > 32 ∨ 8 * (32 - words.at a 1) + cfg_verify.link_bytes E.mach + words.at E.cal 5 % 1099511627776 > words.at a 911
  · rw [ite_eq_left c1] at ok; exact absurd ok (fail_not_ok ta (by omega) (by omega))
  rw [ite_eq_right c1] at ok ⊢
  by_cases c2 : cfg_verify.args_ok_n a E.cal 4 = 0
  · rw [ite_eq_left c2] at ok; exact absurd ok (fail_not_ok ta (by decide) (by decide))
  rw [ite_eq_right c2] at ok ⊢
  have arg := fun k (hk : k < 4) => arg_ok_two ta T hm hk (args_ok_all c2 hk)
  have tb := tab_lose ta E.mach (n := 16) (by omega)
  have tc : Tab (cfg_verify.set (cfg_verify.lose_n a E.mach 16) 0 (cfg_verify.returned a E.cal E.mach)) := (grows_set tb (by omega)).tab
  have okb : Ok (cfg_verify.lose_n a E.mach 16) := (ok_set tb (by omega)).mp ((ok_no_flags tc).mp ok)
  clear ok
  -- the result, as a cell of the path before the call
  have R : ∃ v, v = cfg_verify.returned a E.cal E.mach ∧ v < W64 ∧ facts.sym v < words.at a 0 ∧ ((Result E.mach E.cal m : Nat) : Int) = val ρ v ∧
      ((Result E.mach E.cal m' : Nat) : Int) = val ρ' v ∧ (facts.clean v = 1 → Result E.mach E.cal m = Result E.mach E.cal m') := by
    unfold cfg_verify.returned Result param
    dsimp only [fn_contract.VALUE, fn_contract.KIND, cfg_verify.cell, cfg_verify.REG]
    by_cases k : words.at E.cal 3 = 0
    · rw [ite_eq_left k, ite_eq_left k, ite_eq_left k]
      obtain ⟨n1, n2, n3, n4⟩ := number_parts (words.at E.cal 4)
      exact ⟨_, rfl, n3, by rw [n1]; omega, (n4 ρ T.one.zero).symm, (n4 ρ' T.two.zero).symm, fun _ => rfl⟩
    · rw [ite_eq_right k, ite_eq_right k, ite_eq_right k]
      obtain ⟨h0, h1, h2, h3⟩ := T.reg (arg_reg_lt E.mach (k := words.at E.cal 4 % 4) (Nat.mod_lt _ (by decide)))
      exact ⟨_, rfl, at_lt ta _, h0, h1, h2, h3⟩
  obtain ⟨v, ev, lv, sv, v1, v2, v3⟩ := R
  rw [← ev] at tc ⊢
  refine ⟨?_, ⟨fun k hk h => ((arg k hk).2 h).1, fun k hk h => ((arg k hk).2 h).2, ?_⟩, by rw [T.one.sp]; exact Nat.le_of_not_lt fun h => c1 (.inr h), fun m1 m1' C C' => ?_⟩
  · exact (lose_two ta T E.mach (m1 := m) (m1' := m') T.one.small.1 T.two.small.1 (Nat.le_refl 16) okb).1
  · unfold shown
    refine List.map_congr_left fun k hk => ?_
    split
    · rfl
    next h => exact (arg k (List.mem_range.mp hk)).1 h
  · obtain ⟨-, g, σ, σ', U, A, A'⟩ := lose_two ta T E.mach (m1 := m1) (m1' := m1') C.small.1 C'.small.1 (Nat.le_refl 16) okb
    have st := set_two tb U (S' := fun i => words.at a 1 ≤ i) (i := 0) (v := v) (x := m1.g 0) (x' := m1'.g 0) (by omega) lv (fun _ h => .inl h) (Nat.lt_of_lt_of_le sv g.next)
      (by rw [A.val sv, C.result]; exact v1) (by rw [A'.val sv, C'.result]; exact v2) (C.small.1 0) (C'.small.1 0) (fun c => by rw [C.result, C'.result]; exact v3 c)
    obtain ⟨g2, τ, τ', V, B, B'⟩ := st.noFlags none none
    have h5 : words.at (cfg_verify.no_flags (cfg_verify.set (cfg_verify.lose_n a E.mach 16) 0 v)) 5 = 0 := by
      unfold cfg_verify.no_flags cfg_verify.RIGHT; rw [at_put tc (by omega), ite_eq_left rfl]
    have regs : ∀ {m m1 : M}, Called E m m1 → ∀ r, r < 16 → m1.g r = ({ mset (lost E.mach m m1 16) 0 (m1.g 0) with fl := none } : M).g r := fun {m m1} C r hr => by
      rw [mset_reg (by omega)]
      show m1.g r = upd (lost E.mach m m1 16).g 0 (m1.g 0) r
      unfold upd lost
      by_cases e : r = 0
      · rw [ite_eq_left e, e]
      · rw [ite_eq_right e]
        by_cases o : cfg_verify.outlives_call E.mach r = 1
        · simp [o, C.kept r hr o]
        · simp [o, hr]
    have W := V.other h5 (m1 := m1) (m1' := m1')
      ⟨by rw [C.sp]; simp [lost], regs C, fun i (h : words.at a 1 ≤ i) => by rw [C.slots i (by rw [T.one.sp]; exact h)]; simp [mset, lost], C.small⟩
      ⟨by rw [C'.sp]; simp [lost], regs C', fun i (h : words.at a 1 ≤ i) => by rw [C'.slots i (by rw [T.two.sp]; exact h)]; simp [mset, lost], C'.small⟩
    have e1 : words.at (cfg_verify.no_flags (cfg_verify.set (cfg_verify.lose_n a E.mach 16) 0 v)) 1 = words.at a 1 := by rw [← W.one.sp, C.sp, T.one.sp]
    unfold Step
    rw [e1]
    exact ⟨g.trans g2, τ, τ', W, A.trans B g.next, A'.trans B' g.next⟩

end

end OdeVerify
