import Call
/-!
# Two runs from one place

`Twin E m0 m0' pc m m'`: from instruction pc on, in the states m and m', the function comes to a return, keeps its contract, and the two
runs look the same. If that holds of every pair of states that one instruction leads to, and the instruction looks the same in both,
it holds of the pair before it.
-/

namespace OdeVerify

/-- From here both runs come to a return as the contract says, and look the same. -/
structure Twin (E : Fn) (m0 m0' : M) (pc : Nat) (m m' : M) : Prop where
  one : Safe E (Back E m0) pc m
  two : Safe E (Back E m0') pc m'
  same : ∀ t e t' e', Run E pc m t e → Run E pc m' t' e' → t = t' ∧ (words.at E.own 8 % 2 = 1 → e.g 0 = e'.g 0)

/-- What can be run goes on somewhere. The function called may return, as its contract says. -/
theorem goes_on {E : Fn} {pc : Nat} {m : M} (c : Can E pc m) (s : (∀ r, m.g r < W64) ∧ ∀ i, m.sl i < W64) : ∃ t pc' m', Goes E pc m t pc' m' := by
  unfold Can at c
  split at c
  next h =>
    cases f : m.fl with
    | none => exact absurd f c
    | some f' => exact ⟨_, _, _, .branch h f⟩
  split at c
  next h => exact ⟨_, _, _, .jump h⟩
  split at c
  next h =>
    refine ⟨_, _, _, .call (m' := { m with g := upd m.g 0 (Result E.mach E.cal m) }) h ⟨rfl, fun _ _ => rfl, fun r _ o => ?_, by simp, upd_lt s.1 ?_, s.2⟩⟩
    · refine upd_other _ _ fun e => ?_
      subst e; unfold cfg_verify.outlives_call at o; revert o; split <;> simp
    · unfold Result; split
      · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      · exact s.1 _
  · obtain ⟨m', h, -⟩ := c
    exact ⟨_, _, _, .plain h⟩

/-- **The step back.** -/
theorem Twin.before {E : Fn} {m0 m0' : M} {pc : Nat} {m m' : M} (hn : pc < E.n) (h18 : E.op pc ≠ 18) (c : Can E pc m) (c' : Can E pc m')
    (s : (∀ r, m.g r < W64) ∧ ∀ i, m.sl i < W64) (s' : (∀ r, m'.g r < W64) ∧ ∀ i, m'.sl i < W64)
    (h : ∀ t p x t' p' x', Goes E pc m t p x → Goes E pc m' t' p' x' → t = t' ∧ p = p' ∧ Twin E m0 m0' p x x') : Twin E m0 m0' pc m m' := by
  obtain ⟨t1, p1, x1, g1⟩ := goes_on c s
  obtain ⟨t2, p2, x2, g2⟩ := goes_on c' s'
  refine ⟨.on hn h18 c fun t p x g => (h _ _ _ _ _ _ g g2).2.2.one, .on hn h18 c' fun t p x g => ?_, fun t e t' e' r r' => ?_⟩
  · obtain ⟨-, e, w⟩ := h _ _ _ _ _ _ g1 g
    rw [← e]; exact w.two
  · cases r with
    | back h => exact absurd h h18
    | on _ g r =>
      cases r' with
      | back h => exact absurd h h18
      | on _ g' r' =>
        obtain ⟨e1, e2, w⟩ := h _ _ _ _ _ _ g g'
        subst e2
        obtain ⟨e3, e4⟩ := w.same _ _ _ _ r r'
        exact ⟨by rw [e1, e3], e4⟩

/-- At a return both have to be as the contract says. -/
theorem Twin.back {E : Fn} {m0 m0' : M} {pc : Nat} {m m' : M} (hn : pc < E.n) (h18 : E.op pc = 18) (b : Back E m0 m) (b' : Back E m0' m')
    (s : words.at E.own 8 % 2 = 1 → m.g 0 = m'.g 0) : Twin E m0 m0' pc m m' := by
  refine ⟨.back hn h18 b, .back hn h18 b', fun t e t' e' r r' => ?_⟩
  cases r with
  | on h => exact absurd h18 h
  | back =>
    cases r' with
    | on h => exact absurd h18 h
    | back => exact ⟨rfl, s⟩

/-! ## The instructions that go on to the next -/

section
variable {m0 m0' m m' : M} {a : List Nat} {ρ ρ' : Nat → Nat}

theorem z_lt {E : Fn} (tp : Tab E.prog) (pc : Nat) : E.z pc < 1099511627776 := by
  have := at_lt tp pc; unfold Fn.z; omega

/-- An operation that neither branches nor calls, nor returns. -/
theorem twin_plain (E : Fn) (ta : Tab a) (tp : Tab E.prog) (T : Two m0 m0' (words.at a) ρ ρ' m m') {pc : Nat} (hn : pc < E.n)
    (h18 : E.op pc ≠ 18) (h20 : E.op pc ≠ 20) (h22 : E.op pc ≠ 22) (h23 : E.op pc ≠ 23) (st : words.at a 911 = stack1 E.own) (used : 8 * (32 - m.sp) < stack1 E.own)
    (ok : Ok (cfg_verify.step_plain a (E.op pc) (E.x pc) (E.y pc) (E.z pc) E.cal))
    (next : ∀ m1 m1', Step m0 m0' a (cfg_verify.step_plain a (E.op pc) (E.x pc) (E.y pc) (E.z pc) E.cal) ρ ρ' m1 m1' → 8 * (32 - m1.sp) < stack1 E.own → Twin E m0 m0' (pc + 1) m1 m1') :
    Twin E m0 m0' pc m m' := by
  obtain ⟨-, m1, m1', e, e', step, sp⟩ := plain_two ta T (z_lt tp pc) h23 ok
  rw [st] at sp
  have sp1 : 8 * (32 - m1.sp) < stack1 E.own := by omega
  have spe : m'.sp = m.sp := by rw [T.one.sp, T.two.sp]
  have sp1e : m1'.sp = m1.sp := by obtain ⟨-, σ, σ', U, -⟩ := step; rw [U.one.sp, U.two.sp]
  have can : ∀ {m m1 : M}, plain (E.op pc) (E.x pc) (E.y pc) (E.z pc) m = some m1 → 8 * (32 - m1.sp) < stack1 E.own → Can E pc m := fun e s => by
    unfold Can; rw [ite_eq_right h20, ite_eq_right h22, ite_eq_right h23]; exact ⟨_, e, s⟩
  refine .before hn h18 (can e sp1) (can e' (by rw [sp1e]; exact sp1)) T.one.small T.two.small fun t p x t' p' x' g g' => ?_
  cases g with
  | branch h => exact absurd h h20
  | jump h => exact absurd h h22
  | call h => exact absurd h h23
  | plain h =>
    cases g' with
    | branch h => exact absurd h h20
    | jump h => exact absurd h h22
    | call h => exact absurd h h23
    | plain h' =>
      rw [e] at h; rw [e'] at h'
      cases h; cases h'
      exact ⟨by unfold touched; rw [spe], rfl, next _ _ step sp1⟩

/-- A call. -/
theorem twin_call (E : Fn) (ta : Tab a) (T : Two m0 m0' (words.at a) ρ ρ' m m') {pc : Nat} (hn : pc < E.n)
    (h23 : E.op pc = 23) (mach : words.at a 908 = E.mach) (st : words.at a 911 = stack1 E.own) (used : 8 * (32 - m.sp) < stack1 E.own)
    (ok : Ok (cfg_verify.step_call a E.cal))
    (next : ∀ m1 m1', Step m0 m0' a (cfg_verify.step_call a E.cal) ρ ρ' m1 m1' → 8 * (32 - m1.sp) < stack1 E.own → Twin E m0 m0' (pc + 1) m1 m1') :
    Twin E m0 m0' pc m m' := by
  obtain ⟨-, ⟨r, r', s⟩, u, after⟩ := call_two E ta T mach ok
  rw [st] at u
  have spe : m'.sp = m.sp := by rw [T.one.sp, T.two.sp]
  have can : ∀ {m : M}, InRange E.mach E.cal m → 8 * (32 - m.sp) + cfg_verify.link_bytes E.mach + stack1 E.cal % 1099511627776 ≤ stack1 E.own → Can E pc m := fun a b => by
    unfold Can; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h23]; exact ⟨a, b⟩
  refine .before hn (by omega) (can r u) (can r' (by rw [spe]; exact u)) T.one.small T.two.small fun t p x t' p' x' g g' => ?_
  cases g with
  | branch h => omega
  | jump h => omega
  | plain h => rw [h23] at h; exact absurd h (by unfold plain; simp)
  | call h c =>
    cases g' with
    | branch h => omega
    | jump h => omega
    | plain h => rw [h23] at h; exact absurd h (by unfold plain; simp)
    | call h' c' => exact ⟨by rw [s], rfl, next _ _ (after _ _ c c') (by rw [c.sp]; exact used)⟩

/-- A jump. -/
theorem twin_jump (E : Fn) {pc : Nat} (hn : pc < E.n) (h22 : E.op pc = 22) (s : (∀ r, m.g r < W64) ∧ ∀ i, m.sl i < W64) (s' : (∀ r, m'.g r < W64) ∧ ∀ i, m'.sl i < W64)
    (next : Twin E m0 m0' (E.x pc) m m') : Twin E m0 m0' pc m m' := by
  have can : ∀ m, Can E pc m := fun m => by unfold Can; rw [ite_eq_right (by omega), ite_eq_left h22]; trivial
  refine .before hn (by omega) (can m) (can m') s s' fun t p x t' p' x' g g' => ?_
  cases g with
  | branch h => omega
  | call h => omega
  | plain h => rw [h22] at h; exact absurd h (by unfold plain; simp)
  | jump h =>
    cases g' with
    | branch h => omega
    | call h => omega
    | plain h => rw [h22] at h; exact absurd h (by unfold plain; simp)
    | jump h' => exact ⟨rfl, rfl, next⟩

/-- A branch, on numbers that are the same in both runs. -/
theorem twin_branch (E : Fn) {pc : Nat} (hn : pc < E.n) (h20 : E.op pc = 20) (s : (∀ r, m.g r < W64) ∧ ∀ i, m.sl i < W64) (s' : (∀ r, m'.g r < W64) ∧ ∀ i, m'.sl i < W64)
    {f : Nat × Nat} (e : m.fl = some f) (e' : m'.fl = some f)
    (yes : holds (E.x pc) f.1 f.2 = true → Twin E m0 m0' (E.y pc) m m') (no : ¬ holds (E.x pc) f.1 f.2 = true → Twin E m0 m0' (E.z pc) m m') : Twin E m0 m0' pc m m' := by
  have can : ∀ {m : M}, m.fl = some f → Can E pc m := fun e => by unfold Can; rw [ite_eq_left h20, e]; simp
  refine .before hn (by omega) (can e) (can e') s s' fun t p x t' p' x' g g' => ?_
  cases g with
  | jump h => omega
  | call h => omega
  | plain h => rw [h20] at h; exact absurd h (by unfold plain; simp)
  | branch h k =>
    cases g' with
    | jump h => omega
    | call h => omega
    | plain h => rw [h20] at h; exact absurd h (by unfold plain; simp)
    | branch h' k' =>
      rw [e] at k; rw [e'] at k'
      cases k; cases k'
      refine ⟨rfl, rfl, ?_⟩
      split
      next h => exact yes h
      next h => exact no h

end

end OdeVerify
