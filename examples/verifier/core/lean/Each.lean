import Ops
/-!
# Each operation

`plain_two`: an operation that neither branches nor calls, by its number.
-/

namespace OdeVerify

section
variable {m0 m0' m m' : M} {S : Nat → Prop} {a : List Nat} {ρ ρ' : Nat → Nat}

theorem StepS.after {S' : Nat → Prop} {b c : List Nat} {m1 m1' : M} (g : Grows a b) (h : words.at b 0 = words.at a 0)
    (st : StepS m0 m0' S' b c ρ ρ' m1 m1') : StepS m0 m0' S' a c ρ ρ' m1 m1' := by
  obtain ⟨g', σ, σ', T, A, A'⟩ := st
  rw [h] at A A'
  exact ⟨g.trans g', σ, σ', T, A, A'⟩

/-- A cell's number, in both runs. -/
theorem TwoS.reg {w : Nat → Nat} (T : TwoS m0 m0' S w ρ ρ' m m') {r : Nat} (hr : r < 32) :
    facts.sym (w (16 + r)) < w 0 ∧ (m.g r : Int) = val ρ (w (16 + r)) ∧ (m'.g r : Int) = val ρ' (w (16 + r)) ∧ (facts.clean (w (16 + r)) = 1 → m.g r = m'.g r) := by
  refine ⟨T.fresh.cell r (by omega), T.one.reg r hr, T.two.reg r hr, fun c => ?_⟩
  have := T.same.cell r (by omega) c
  rw [← T.one.reg r hr, ← T.two.reg r hr] at this; omega

theorem TwoS.slot {w : Nat → Nat} (T : TwoS m0 m0' S w ρ ρ' m m') {i : Nat} (hi : i < 32) (hS : S i) :
    facts.sym (w (48 + i)) < w 0 ∧ (m.sl i : Int) = val ρ (w (48 + i)) ∧ (m'.sl i : Int) = val ρ' (w (48 + i)) ∧ (facts.clean (w (48 + i)) = 1 → m.sl i = m'.sl i) := by
  have h1 := T.fresh.cell (32 + i) (by omega); have h2 := T.same.cell (32 + i) (by omega)
  rw [← Nat.add_assoc] at h1 h2
  refine ⟨h1, T.one.slot i hi hS, T.two.slot i hi hS, fun c => ?_⟩
  have := h2 c
  rw [← T.one.slot i hi hS, ← T.two.slot i hi hS] at this; omega

/-- d := v + u or v - u, and the flags may be anything. -/
theorem step_add_two (ta : Tab a) (T : TwoS m0 m0' S (words.at a) ρ ρ' m m') {sub d v u x y x' y' : Nat} (hs : sub ≤ 1) (hd : d < 32)
    (hv : facts.sym v < words.at a 0) (hu : facts.sym u < words.at a 0)
    (hx : (x : Int) = val ρ v) (hx' : (x' : Int) = val ρ' v) (hy : (y : Int) = val ρ u) (hy' : (y' : Int) = val ρ' u)
    (cx : facts.clean v = 1 → x = x') (cy : facts.clean u = 1 → y = y') (sx : x < W64) (sx' : x' < W64)
    (ok : Ok (cfg_verify.step_add a sub d v u)) :
    Ok a ∧ StepS m0 m0' S a (cfg_verify.step_add a sub d v u) ρ ρ'
      (mset { m with fl := none } d (if sub = 0 then (x + y) % W64 else (x + W64 - y) % W64))
      (mset { m' with fl := none } d (if sub = 0 then (x' + y') % W64 else (x' + W64 - y') % W64)) := by
  have g := grows_no_flags ta
  have e0 : words.at (cfg_verify.no_flags a) 0 = words.at a 0 := at_no_flags ta (by omega)
  have T1 : TwoS m0 m0' S (words.at (cfg_verify.no_flags a)) ρ ρ' { m with fl := none } { m' with fl := none } := by
    refine T.noFlags (fun j _ => ?_) none none
    unfold cfg_verify.no_flags cfg_verify.RIGHT; rw [at_put ta (by omega)]
  rw [← e0] at hv hu
  unfold cfg_verify.step_add at *
  dsimp only at *
  have done : ∀ {b n n'}, Ok (cfg_verify.no_flags a) ∧ StepS m0 m0' S (cfg_verify.no_flags a) b ρ ρ' (mset { m with fl := none } d n) (mset { m' with fl := none } d n') →
      Ok a ∧ StepS m0 m0' S a b ρ ρ' (mset { m with fl := none } d n) (mset { m' with fl := none } d n') := fun h => ⟨(ok_no_flags ta).mp h.1, h.2.after g e0⟩
  have hS : ∀ j, S j → S j ∨ 32 + j = d := fun j h => .inl h
  split at ok
  next h =>
    rw [ite_eq_left h]
    obtain ⟨h1, h2⟩ := h
    subst h2 h1
    have ex : x = y := by omega
    have ex' : x' = y' := by omega
    obtain ⟨p1, p2, p3, p4⟩ := number_parts 0
    refine done ⟨(ok_set g.tab (by omega)).mp ok, set_two g.tab T1 (by omega) p3 hS (by rw [p1]; have := T1.fresh.next; omega) ?_ ?_ ?_ ?_ ?_⟩
    · rw [p4 ρ T.one.zero]; simp; omega
    · rw [p4 ρ' T.two.zero]; simp; omega
    · simp; omega
    · simp; omega
    · intro _; simp; omega
  next h =>
    rw [ite_eq_right h]
    split at ok
    next h2 =>
      rw [ite_eq_left h2]
      obtain ⟨k1, k2⟩ := known_eq T.one.zero h2 hy
      obtain ⟨k1', -⟩ := known_eq T.two.zero h2 hy'
      have hsub : sub = 0 ∨ sub = 1 := by omega
      rcases hsub with rfl | rfl
      · rw [ite_eq_left rfl, ite_eq_left rfl]
        have := add_number_two g.tab T1 (k := facts.known u) hd hv hx hx' cx ok
        refine done ⟨this.1, ?_⟩
        have t := this.2
        generalize cfg_verify.add_number (cfg_verify.no_flags a) 0 d v (facts.known u) = b at t ⊢
        rw [k1] at t k1'
        subst k1'; exact t
      · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
        have := sub_number_two g.tab T1 (k := facts.known u) hd hv hx hx' sx sx' cx ok
        refine done ⟨this.1, ?_⟩
        have t := this.2
        generalize cfg_verify.add_number (cfg_verify.no_flags a) 1 d v (facts.known u) = b at t ⊢
        rw [k1] at t k1'
        subst k1'; exact t
    next h2 =>
      rw [ite_eq_right h2]
      split at ok
      next h3 =>
        rw [ite_eq_left h3]
        obtain ⟨h3, rfl⟩ := h3
        obtain ⟨k1, k2⟩ := known_eq T.one.zero h3 hx
        obtain ⟨k1', -⟩ := known_eq T.two.zero h3 hx'
        rw [ite_eq_left rfl, ite_eq_left rfl]
        have := add_number_two g.tab T1 (k := facts.known v) hd hu hy hy' cy ok
        refine done ⟨this.1, ?_⟩
        have t := this.2
        generalize cfg_verify.add_number (cfg_verify.no_flags a) 0 d u (facts.known v) = b at t ⊢
        rw [k1] at t k1'
        subst k1'; rw [Nat.add_comm x y, Nat.add_comm x y']; exact t
      next h3 =>
        rw [ite_eq_right h3]
        exact done (add_cell_two g.tab T1 hd hv hx hx' hy hy' cx cy sx sx' ok)

/-- d := v and, or, exclusive or u, and the flags may be anything. -/
theorem step_bits_two (ta : Tab a) (T : TwoS m0 m0' S (words.at a) ρ ρ' m m') {op d v u x y x' y' : Nat} (hop : op = 6 ∨ op = 7 ∨ op = 8) (hd : d < 32)
    (hx : (x : Int) = val ρ v) (hx' : (x' : Int) = val ρ' v) (hy : (y : Int) = val ρ u) (hy' : (y' : Int) = val ρ' u)
    (cx : facts.clean v = 1 → x = x') (cy : facts.clean u = 1 → y = y') (sx : x < W64) (sx' : x' < W64) (sy : y < W64) (sy' : y' < W64)
    (ok : Ok (cfg_verify.step_bits a op d v u)) :
    Ok a ∧ StepS m0 m0' S a (cfg_verify.step_bits a op d v u) ρ ρ'
      (mset { m with fl := none } d (if op = 6 then x ^^^ y else if op = 7 then x &&& y else x ||| y))
      (mset { m' with fl := none } d (if op = 6 then x' ^^^ y' else if op = 7 then x' &&& y' else x' ||| y')) := by
  have g := grows_no_flags ta
  have e0 : words.at (cfg_verify.no_flags a) 0 = words.at a 0 := at_no_flags ta (by omega)
  have T1 : TwoS m0 m0' S (words.at (cfg_verify.no_flags a)) ρ ρ' { m with fl := none } { m' with fl := none } := by
    refine T.noFlags (fun j _ => ?_) none none
    unfold cfg_verify.no_flags cfg_verify.RIGHT; rw [at_put ta (by omega)]
  have hS : ∀ j, S j → S j ∨ 32 + j = d := fun j h => .inl h
  have n := T1.fresh.next
  have small : ∀ {x y b : Nat}, x < 2 ^ b → y < 2 ^ b → (if op = 6 then x ^^^ y else if op = 7 then x &&& y else x ||| y) < 2 ^ b := by
    intro x y b h1 h2
    split
    · exact Nat.xor_lt_two_pow h1 h2
    split
    · exact Nat.and_lt_two_pow x h2
    · exact Nat.or_lt_two_pow h1 h2
  have s1 := small (b := 64) sx sy; have s2 := small (b := 64) sx' sy'
  have num : ∀ {k}, k = (if op = 6 then x ^^^ y else if op = 7 then x &&& y else x ||| y) → k = (if op = 6 then x' ^^^ y' else if op = 7 then x' &&& y' else x' ||| y') →
      k < 1099511627776 → Ok (cfg_verify.set (cfg_verify.no_flags a) d (facts.number k)) → Ok a ∧ StepS m0 m0' S a (cfg_verify.set (cfg_verify.no_flags a) d (facts.number k)) ρ ρ'
        (mset { m with fl := none } d (if op = 6 then x ^^^ y else if op = 7 then x &&& y else x ||| y))
        (mset { m' with fl := none } d (if op = 6 then x' ^^^ y' else if op = 7 then x' &&& y' else x' ||| y')) := by
    intro k h1 h2 hk ok
    obtain ⟨p1, p2, p3, p4⟩ := number_parts k
    rw [← h1, ← h2]
    exact ⟨(ok_no_flags ta).mp ((ok_set g.tab (by omega)).mp ok), (set_two g.tab T1 (by omega) p3 hS (by rw [p1]; omega)
      (by rw [p4 ρ T.one.zero, Nat.mod_eq_of_lt hk]) (by rw [p4 ρ' T.two.zero, Nat.mod_eq_of_lt hk]) (by omega) (by omega) (fun _ => rfl)).after g e0⟩
  unfold cfg_verify.step_bits at *
  dsimp only at *
  split at ok
  next h =>
    rw [ite_eq_left h]
    obtain ⟨h1, h2⟩ := h
    subst h2 h1
    have ex : x = y := by omega
    have ex' : x' = y' := by omega
    exact num (by simp [ex]) (by simp [ex']) (by omega) ok
  next h =>
    rw [ite_eq_right h]
    split at ok
    next h2 =>
      rw [ite_eq_left h2]
      obtain ⟨cb, ce⟩ := both_eq v u
      obtain ⟨o, st, -⟩ := set_new_two g.tab T1 (i := d) (by omega) cb ok hS s1 s2 (fun h => by obtain ⟨a, b⟩ := ce.mp h; rw [cx a, cy b])
      exact ⟨(ok_no_flags ta).mp o, st.after g e0⟩
    next h2 =>
      rw [ite_eq_right h2]
      simp only [not_or, ne_eq, Decidable.not_not] at h2
      obtain ⟨k1, k2⟩ := known_eq T.one.zero h2.1 hx
      obtain ⟨k1', -⟩ := known_eq T.two.zero h2.1 hx'
      obtain ⟨l1, l2⟩ := known_eq T.one.zero h2.2 hy
      obtain ⟨l1', -⟩ := known_eq T.two.zero h2.2 hy'
      have b := small (b := 40) k2 l2
      rcases hop with rfl | rfl | rfl
      · rw [ite_eq_left rfl] at ok ⊢
        exact num (by rw [k1, l1]; simp) (by rw [k1', l1']; simp) (by rw [k1, l1]; simpa using b) ok
      · rw [ite_eq_right (by decide), ite_eq_left rfl] at ok ⊢
        exact num (by rw [k1, l1]; simp) (by rw [k1', l1']; simp) (by rw [k1, l1]; simpa using b) ok
      · rw [ite_eq_right (by decide), ite_eq_right (by decide)] at ok ⊢
        exact num (by rw [k1, l1]; simp) (by rw [k1', l1']; simp) (by rw [k1, l1]; simpa using b) ok

/-- d := v if the condition holds, else u. The numbers are those of the cells v and u; l and r are what was compared. -/
theorem step_select_two (ta : Tab a) (T : TwoS m0 m0' S (words.at a) ρ ρ' m m') {d v u x y x' y' kind : Nat} (hd : d < 32)
    (hv : facts.sym v < words.at a 0) (hu : facts.sym u < words.at a 0) (lv : v < W64) (lu : u < W64)
    (hx : (x : Int) = val ρ v) (hx' : (x' : Int) = val ρ' v) (hy : (y : Int) = val ρ u) (hy' : (y' : Int) = val ρ' u)
    (cx : facts.clean v = 1 → x = x') (cy : facts.clean u = 1 → y = y') (sx : x < W64) (sx' : x' < W64) (sy : y < W64) (sy' : y' < W64)
    (ok : Ok (cfg_verify.step_select a d v u kind)) :
    Ok a ∧ ∃ f f', m.fl = some f ∧ m'.fl = some f' ∧ StepS m0 m0' S a (cfg_verify.step_select a d v u kind) ρ ρ'
      (mset m d (if holds kind f.1 f.2 then x else y)) (mset m' d (if holds kind f'.1 f'.2 then x' else y')) := by
  have hS : ∀ j, S j → S j ∨ 32 + j = d := fun j h => .inl h
  unfold cfg_verify.step_select at *
  dsimp only [cfg_verify.LEFT, cfg_verify.RIGHT] at *
  by_cases h : (words.at a 5 = 0 ∨ kind = 0) ∨ kind > 6
  · rw [ite_eq_left h] at ok; exact absurd ok (fail_not_ok ta (by omega) (by omega))
  rw [ite_eq_right h] at ok ⊢
  have h5 : words.at a 5 ≠ 0 := by omega
  obtain ⟨p, q, e, ep, eq⟩ := T.one.flag h5
  obtain ⟨p', q', e', ep', eq'⟩ := T.two.flag h5
  have k1 : 1 ≤ kind := by omega
  have k6 : kind ≤ 6 := by omega
  have yes : ∀ {k}, facts.shown a k (words.at a 4) (words.at a 5) = 1 → Rel k p q ∧ Rel k p' q' := fun h => by
    have r := shown_sound T.one.zero ta T.one.facts h; have r' := shown_sound T.two.zero ta T.two.facts h
    rw [← ep, ← eq] at r; rw [← ep', ← eq'] at r'; exact ⟨r, r'⟩
  by_cases h1 : facts.shown a kind (words.at a 4) (words.at a 5) = 1
  · rw [ite_eq_left h1] at ok ⊢
    obtain ⟨r, r'⟩ := yes h1
    refine ⟨(ok_set ta (by omega)).mp ok, (p, q), (p', q'), e, e', ?_⟩
    dsimp only
    rw [ite_eq_left ((holds_rel k1 k6 p q).mpr r), ite_eq_left ((holds_rel k1 k6 p' q').mpr r')]
    exact set_two ta T (by omega) lv hS hv hx hx' sx sx' cx
  rw [ite_eq_right h1] at ok ⊢
  by_cases h2 : facts.shown a (facts.opposite kind) (words.at a 4) (words.at a 5) = 1
  · rw [ite_eq_left h2] at ok ⊢
    obtain ⟨r, r'⟩ := yes h2
    rw [rel_opposite k1 k6] at r r'
    refine ⟨(ok_set ta (by omega)).mp ok, (p, q), (p', q'), e, e', ?_⟩
    dsimp only
    rw [ite_eq_right (fun h => r ((holds_rel k1 k6 p q).mp h)), ite_eq_right (fun h => r' ((holds_rel k1 k6 p' q').mp h))]
    exact set_two ta T (by omega) lu hS hu hy hy' sy sy' cy
  rw [ite_eq_right h2] at ok ⊢
  have s1 : (if holds kind p q then x else y) < W64 := by split <;> assumption
  have s2 : (if holds kind p' q' then x' else y') < W64 := by split <;> assumption
  by_cases h3 : cfg_verify.both v u = 1 ∧ cfg_verify.both (words.at a 4) (words.at a 5) = 1
  · rw [ite_eq_left h3] at ok ⊢
    obtain ⟨c1, c2⟩ := (both_eq v u).2.mp h3.1
    obtain ⟨c3, c4⟩ := (both_eq _ _).2.mp h3.2
    obtain ⟨f1, f2⟩ := T.same.flag h5
    have ep2 : p = p' := by have := f1 c3; rw [← ep, ← ep'] at this; omega
    have eq2 : q = q' := by have := f2 c4; rw [← eq, ← eq'] at this; omega
    obtain ⟨o, st, -⟩ := set_new_two ta T (i := d) (by omega) (by omega) ok hS s1 s2 (fun _ => by rw [ep2, eq2, cx c1, cy c2])
    exact ⟨o, (p, q), (p', q'), e, e', st⟩
  · rw [ite_eq_right h3] at ok ⊢
    obtain ⟨o, st, -⟩ := set_new_two ta T (i := d) (by omega) (by omega) ok hS s1 s2 (fun h => absurd h (by omega))
    exact ⟨o, (p, q), (p', q'), e, e', st⟩

theorem step_compare_two (ta : Tab a) (T : TwoS m0 m0' S (words.at a) ρ ρ' m m') {v u x y x' y' : Nat}
    (hv : facts.sym v < words.at a 0) (hu : facts.sym u < words.at a 0) (lv : v < W64) (lu : u < W64)
    (hx : (x : Int) = val ρ v) (hx' : (x' : Int) = val ρ' v) (hy : (y : Int) = val ρ u) (hy' : (y' : Int) = val ρ' u)
    (cx : facts.clean v = 1 → x = x') (cy : facts.clean u = 1 → y = y') (ok : Ok (cfg_verify.step_compare a v u)) :
    Ok a ∧ StepS m0 m0' S a (cfg_verify.step_compare a v u) ρ ρ' { m with fl := some (x, y) } { m' with fl := some (x', y') } := by
  unfold cfg_verify.step_compare cfg_verify.LEFT cfg_verify.RIGHT at *
  have t1 := ta.put (i := 4) (by omega) v
  refine ⟨(ok_put ta (by omega) (by omega)).mp ((ok_put t1 (by omega) (by omega)).mp ok), .now
    ((Grows.put ta (by omega) (by omega) (by unfold NoFact; omega) (by omega)).trans (.put t1 (by omega) (by omega) (by unfold NoFact; omega) (by omega)))
    (T.compared (fun j _ => ?_) hv hu hx hy hx' hy' cx cy)⟩
  rw [at_put t1 (by omega), at_put ta (by omega), Nat.mod_eq_of_lt lv, Nat.mod_eq_of_lt lu]

/-- The stack pointer of a path, set to k. -/
theorem sp_two (ta : Tab a) (T : TwoS m0 m0' S (words.at a) ρ ρ' m m') {S' : Nat → Prop} {k : Nat} (hk : k ≤ 32) (hS : ∀ i, S' i → S i) :
    StepS m0 m0' S' a (words.put a 1 k) ρ ρ' { m with sp := k } { m' with sp := k } := by
  refine .now (.put ta (by omega) (by omega) (by unfold NoFact; omega) (by omega)) (T.moved (fun j _ => ?_) hk hS)
  rw [at_put ta (by omega), Nat.mod_eq_of_lt (by omega)]

theorem StepS.trans {S1 S2 : Nat → Prop} {b c : List Nat} {m1 m1' m2 m2' : M} (st : StepS m0 m0' S1 a b ρ ρ' m1 m1')
    (next : ∀ σ σ', TwoS m0 m0' S1 (words.at b) σ σ' m1 m1' → StepS m0 m0' S2 b c σ σ' m2 m2') : StepS m0 m0' S2 a c ρ ρ' m2 m2' := by
  obtain ⟨g, σ, σ', T, A, A'⟩ := st
  obtain ⟨g', τ, τ', T', B, B'⟩ := next σ σ' T
  exact ⟨g.trans g', τ, τ', T', A.trans B g.next, A'.trans B' g.next⟩

theorem mset_slot_self (m : M) (i : Nat) : mset m (32 + i) (m.sl i) = m := by
  rw [mset_slot]; congr; funext j; unfold upd; split
  next h => rw [h]
  · rfl

theorem new_slots_zero (a : List Nat) (i : Nat) : cfg_verify.new_slots_n a i 0 = a := by rw [cfg_verify.new_slots_n]; simp
theorem new_slots_succ (a : List Nat) (i n : Nat) : cfg_verify.new_slots_n a i (n + 1) = cfg_verify.set_new (cfg_verify.new_slots_n a i n) (32 + i + n) 0 := by
  rw [cfg_verify.new_slots_n]; simp [cfg_verify.SLOT]

theorem tab_new_slots (ta : Tab a) {i n : Nat} (h : i + n ≤ 32) : Tab (cfg_verify.new_slots_n a i n) := by
  induction n with
  | zero => rw [new_slots_zero]; exact ta
  | succ n ih => rw [new_slots_succ]; exact tab_set_new (ih (by omega)) (by omega) 0

theorem ok_of_set_new (ta : Tab a) {i c : Nat} (hi : i < 64) (ok : Ok (cfg_verify.set_new a i c)) : Ok a := by
  unfold cfg_verify.set_new cfg_verify.set at ok
  dsimp only [cfg_verify.NEXT, cfg_verify.REG] at ok
  split at ok
  · exact absurd ok (fail_not_ok ta (by omega) (by omega))
  · exact (ok_put ta (by omega) (by omega)).mp ((ok_put (ta.put (by omega) _) (by omega) (by omega)).mp ok)

/-- n slots from i on, of which nothing is known: what they hold are new symbols. -/
theorem new_slots_two (ta : Tab a) (T : TwoS m0 m0' S (words.at a) ρ ρ' m m') {i n : Nat} (h : i + n ≤ 32) (ok : Ok (cfg_verify.new_slots_n a i n)) :
    Ok a ∧ StepS m0 m0' (fun j => S j ∨ i ≤ j ∧ j < i + n) a (cfg_verify.new_slots_n a i n) ρ ρ' m m' := by
  induction n with
  | zero =>
    rw [new_slots_zero] at ok ⊢
    exact ⟨ok, .now (.refl ta) ⟨T.fresh, { T.one with slot := fun j hj h => T.one.slot j hj (h.resolve_right (by omega)) },
      { T.two with slot := fun j hj h => T.two.slot j hj (h.resolve_right (by omega)) }, T.same⟩⟩
  | succ n ih =>
    rw [new_slots_succ, Nat.add_assoc] at ok ⊢
    have tb := tab_new_slots ta (i := i) (n := n) (by omega)
    obtain ⟨o, st⟩ := ih (by omega) (ok_of_set_new tb (by omega) ok)
    refine ⟨o, st.trans fun σ σ' U => ?_⟩
    have := (set_new_two tb U (S' := fun j => S j ∨ i ≤ j ∧ j < i + (n + 1)) (i := 32 + (i + n)) (c := 0) (x := m.sl (i + n)) (x' := m'.sl (i + n)) (by omega) (by omega) ok
      (fun j hj => by
        rcases hj with hj | hj
        · exact .inl (.inl hj)
        · by_cases e : j = i + n
          · exact .inr (by omega)
          · exact .inl (.inr (by omega))) (U.one.small.2 _) (U.two.small.2 _) (by omega)).2.1
    rwa [mset_slot_self, mset_slot_self] at this

/-! ## All of them -/

/-- The operation can be done in both runs, within the stack, and the path goes on beside them. -/
def Does (m0 m0' : M) (a b : List Nat) (ρ ρ' : Nat → Nat) (m : M) (o o' : Option M) : Prop :=
  Ok a ∧ ∃ m1 m1', o = some m1 ∧ o' = some m1' ∧ Step m0 m0' a b ρ ρ' m1 m1' ∧ (m.sp ≤ m1.sp ∨ 8 * (32 - m1.sp) < words.at a 911)

/-- Where the stack pointer stays, the same slots are in use. -/
theorem same_sp (T : Two m0 m0' (words.at a) ρ ρ' m m') {b : List Nat} {m1 m1' : M} (e : m1.sp = m.sp)
    (st : StepS m0 m0' (fun i => words.at a 1 ≤ i) a b ρ ρ' m1 m1') : Step m0 m0' a b ρ ρ' m1 m1' := by
  have : words.at b 1 = words.at a 1 := by obtain ⟨-, σ, σ', U, -⟩ := st; rw [← U.one.sp, e, T.one.sp]
  unfold Step; rw [this]; exact st

theorem does (T : Two m0 m0' (words.at a) ρ ρ' m m') {b : List Nat} {m1 m1' : M} (e : m1.sp = m.sp)
    (h : Ok a ∧ StepS m0 m0' (fun i => words.at a 1 ≤ i) a b ρ ρ' m1 m1') : Does m0 m0' a b ρ ρ' m (some m1) (some m1') :=
  ⟨h.1, _, _, rfl, rfl, same_sp T e h.2, .inl (Nat.le_of_eq e.symm)⟩

theorem does_set (ta : Tab a) (T : Two m0 m0' (words.at a) ρ ρ' m m') {d v x x' : Nat} (hd : d < 32) (sv : v < W64) (hv : facts.sym v < words.at a 0)
    (hx : (x : Int) = val ρ v) (hx' : (x' : Int) = val ρ' v) (sx : x < W64) (sx' : x' < W64) (c : facts.clean v = 1 → x = x') (ok : Ok (cfg_verify.set a d v)) :
    Does m0 m0' a (cfg_verify.set a d v) ρ ρ' m (some { m with g := upd m.g d x }) (some { m' with g := upd m'.g d x' }) := by
  have st := set_two ta T (S' := fun i => words.at a 1 ≤ i) (i := d) (by omega) sv (fun _ h => .inl h) hv hx hx' sx sx' c
  rw [mset_reg hd, mset_reg hd] at st
  exact does T rfl ⟨(ok_set ta (by omega)).mp ok, st⟩

theorem does_store (ta : Tab a) (T : Two m0 m0' (words.at a) ρ ρ' m m') {d y : Nat} (hd : d < 32) (ok : Ok (cfg_verify.step_store a d y)) :
    Does m0 m0' a (cfg_verify.step_store a d y) ρ ρ' m (if m.sp + y < 32 then some { m with sl := upd m.sl (m.sp + y) (m.g d) } else none)
      (if m'.sp + y < 32 then some { m' with sl := upd m'.sl (m'.sp + y) (m'.g d) } else none) := by
  obtain ⟨h1, h2, h3, h4⟩ := T.reg hd
  have sp := T.one.sp; have sp' := T.two.sp
  unfold cfg_verify.step_store at *
  dsimp only [cfg_verify.SP, cfg_verify.cell, cfg_verify.REG, cfg_verify.SLOT] at *
  by_cases h : words.at a 1 > 32 ∨ y ≥ 32 - words.at a 1
  · rw [ite_eq_left h] at ok; exact absurd ok (fail_not_ok ta (by omega) (by omega))
  rw [ite_eq_right h, Nat.add_assoc] at ok ⊢
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  have st := set_two ta T (S' := fun i => words.at a 1 ≤ i) (i := 32 + (words.at a 1 + y)) (by omega) (at_lt ta _) (fun _ h => .inl h) h1 h2 h3 (T.one.small.1 _) (T.two.small.1 _) h4
  rw [mset_slot, mset_slot] at st
  rw [show m.sp + y = words.at a 1 + y by omega, show m'.sp + y = words.at a 1 + y by omega]
  exact does T rfl ⟨(ok_set ta (by omega)).mp ok, st⟩

theorem does_load (ta : Tab a) (T : Two m0 m0' (words.at a) ρ ρ' m m') {d y : Nat} (hd : d < 32) (ok : Ok (cfg_verify.step_load a d y)) :
    Does m0 m0' a (cfg_verify.step_load a d y) ρ ρ' m (if m.sp + y < 32 then some { m with g := upd m.g d (m.sl (m.sp + y)) } else none)
      (if m'.sp + y < 32 then some { m' with g := upd m'.g d (m'.sl (m'.sp + y)) } else none) := by
  have sp := T.one.sp; have sp' := T.two.sp
  unfold cfg_verify.step_load at *
  dsimp only [cfg_verify.SP, cfg_verify.cell, cfg_verify.REG, cfg_verify.SLOT] at *
  by_cases h : words.at a 1 > 32 ∨ y ≥ 32 - words.at a 1
  · rw [ite_eq_left h] at ok; exact absurd ok (fail_not_ok ta (by omega) (by omega))
  rw [ite_eq_right h, show 16 + (32 + words.at a 1 + y) = 48 + (words.at a 1 + y) by omega] at ok ⊢
  obtain ⟨h1, h2, h3, h4⟩ := T.slot (i := words.at a 1 + y) (by omega) (by omega)
  rw [ite_eq_left (by omega), ite_eq_left (by omega), show m.sp + y = words.at a 1 + y by omega, show m'.sp + y = words.at a 1 + y by omega]
  exact does_set ta T hd (at_lt ta _) h1 h2 h3 (T.one.small.2 _) (T.two.small.2 _) h4 ok

theorem does_push (ta : Tab a) (T : Two m0 m0' (words.at a) ρ ρ' m m') {d : Nat} (hd : d < 32) (ok : Ok (cfg_verify.step_push a d)) :
    Does m0 m0' a (cfg_verify.step_push a d) ρ ρ' m (if m.sp = 0 then none else some { m with sp := m.sp - 1, sl := upd m.sl (m.sp - 1) (m.g d) })
      (if m'.sp = 0 then none else some { m' with sp := m'.sp - 1, sl := upd m'.sl (m'.sp - 1) (m'.g d) }) := by
  obtain ⟨h1, h2, h3, h4⟩ := T.reg hd
  have sp := T.one.sp; have sp' := T.two.sp
  unfold cfg_verify.step_push at *
  dsimp only [cfg_verify.SP, cfg_verify.STACK, cfg_verify.cell, cfg_verify.REG, cfg_verify.SLOT] at *
  by_cases h : (words.at a 1 = 0 ∨ words.at a 1 > 32) ∨ 8 * (33 - words.at a 1) ≥ words.at a 911
  · rw [ite_eq_left h] at ok; exact absurd ok (fail_not_ok ta (by omega) (by omega))
  rw [ite_eq_right h] at ok ⊢
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have st := set_two ta T (S' := fun i => words.at a 1 - 1 ≤ i) (i := 32 + (words.at a 1 - 1)) (by omega) (at_lt ta _) (fun j (h : words.at a 1 - 1 ≤ j) => by omega) h1 h2 h3
    (T.one.small.1 _) (T.two.small.1 _) h4
  rw [mset_slot, mset_slot] at st
  have tb := (grows_set ta (i := 32 + (words.at a 1 - 1)) (v := words.at a (16 + d)) (by omega)).tab
  have st2 := st.trans fun σ σ' U => sp_two tb U (S' := fun i => words.at a 1 - 1 ≤ i) (k := words.at a 1 - 1) (by omega) (fun _ h => h)
  rw [sp, sp']
  refine ⟨(ok_set ta (by omega)).mp ((ok_put tb (by omega) (by omega)).mp ok), _, _, rfl, rfl, ?_, .inr (by dsimp only; omega)⟩
  unfold Step
  rw [show words.at (words.put (cfg_verify.set a (32 + (words.at a 1 - 1)) (words.at a (16 + d))) 1 (words.at a 1 - 1)) 1 = words.at a 1 - 1 by
    rw [at_put tb (by omega), ite_eq_left rfl, Nat.mod_eq_of_lt (by omega)]]
  exact st2

theorem does_pop (ta : Tab a) (T : Two m0 m0' (words.at a) ρ ρ' m m') {d : Nat} (hd : d < 32) (ok : Ok (cfg_verify.step_pop a d)) :
    Does m0 m0' a (cfg_verify.step_pop a d) ρ ρ' m (if m.sp < 32 then some { m with g := upd m.g d (m.sl m.sp), sp := m.sp + 1 } else none)
      (if m'.sp < 32 then some { m' with g := upd m'.g d (m'.sl m'.sp), sp := m'.sp + 1 } else none) := by
  have sp := T.one.sp; have sp' := T.two.sp
  unfold cfg_verify.step_pop at *
  dsimp only [cfg_verify.SP, cfg_verify.cell, cfg_verify.REG, cfg_verify.SLOT] at *
  by_cases h : words.at a 1 ≥ 32
  · rw [ite_eq_left h] at ok; exact absurd ok (fail_not_ok ta (by omega) (by omega))
  rw [ite_eq_right h, show 16 + (32 + words.at a 1) = 48 + words.at a 1 by omega] at ok ⊢
  obtain ⟨h1, h2, h3, h4⟩ := T.slot (i := words.at a 1) (by omega) (by omega)
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  have st := set_two ta T (S' := fun i => words.at a 1 ≤ i) (i := d) (by omega) (at_lt ta _) (fun _ h => .inl h) h1 h2 h3 (T.one.small.2 _) (T.two.small.2 _) h4
  rw [mset_reg hd, mset_reg hd] at st
  have tb := (grows_set ta (i := d) (v := words.at a (48 + words.at a 1)) (by omega)).tab
  have st2 := st.trans fun σ σ' U => sp_two tb U (S' := fun i => words.at a 1 + 1 ≤ i) (k := words.at a 1 + 1) (by omega) (fun i (h : words.at a 1 + 1 ≤ i) => by omega)
  rw [sp, sp']
  refine ⟨(ok_set ta (by omega)).mp ((ok_put tb (by omega) (by omega)).mp ok), _, _, rfl, rfl, ?_, .inl (by dsimp only; omega)⟩
  unfold Step
  rw [show words.at (words.put (cfg_verify.set a d (words.at a (48 + words.at a 1))) 1 (words.at a 1 + 1)) 1 = words.at a 1 + 1 by
    rw [at_put tb (by omega), ite_eq_left rfl, Nat.mod_eq_of_lt (by omega)]]
  exact st2

theorem no_flags_sp (ta : Tab a) : words.at (cfg_verify.no_flags a) 1 = words.at a 1 := at_no_flags ta (by omega)

/-- The flags may be anything, and the slots in use are the same. -/
theorem StepS.noFlags {S' : Nat → Prop} {b : List Nat} {m1 m1' : M} (st : StepS m0 m0' S' a b ρ ρ' m1 m1') (f f' : Option (Nat × Nat)) :
    StepS m0 m0' S' a (cfg_verify.no_flags b) ρ ρ' { m1 with fl := f } { m1' with fl := f' } := by
  have tb := st.1.tab
  exact st.trans fun σ σ' U => no_flags_two tb U f f'

theorem does_down (ta : Tab a) (T : Two m0 m0' (words.at a) ρ ρ' m m') {x : Nat} (ok : Ok (cfg_verify.step_down a x)) :
    Does m0 m0' a (cfg_verify.step_down a x) ρ ρ' m (if x ≤ m.sp then some { m with sp := m.sp - x, fl := none } else none)
      (if x ≤ m'.sp then some { m' with sp := m'.sp - x, fl := none } else none) := by
  have sp := T.one.sp; have sp' := T.two.sp
  unfold cfg_verify.step_down at *
  dsimp only [cfg_verify.SP, cfg_verify.STACK] at *
  by_cases h : (words.at a 1 > 32 ∨ x > words.at a 1) ∨ 8 * (32 - (words.at a 1 - x)) ≥ words.at a 911
  · rw [ite_eq_left h] at ok; exact absurd ok (fail_not_ok ta (by omega) (by omega))
  rw [ite_eq_right h] at ok ⊢
  rw [ite_eq_left (by omega), ite_eq_left (by omega), sp, sp']
  have tb := tab_new_slots ta (i := words.at a 1 - x) (n := x) (by omega)
  have tc := tb.put (i := 1) (by omega) (words.at a 1 - x)
  obtain ⟨o, st⟩ := new_slots_two ta T (i := words.at a 1 - x) (n := x) (by omega) ((ok_put tb (by omega) (by omega)).mp ((ok_no_flags tc).mp ok))
  have st2 := (st.trans fun σ σ' U => sp_two tb U (S' := fun i => words.at a 1 - x ≤ i) (k := words.at a 1 - x) (by omega)
    (fun i (h : words.at a 1 - x ≤ i) => by omega)).noFlags none none
  refine ⟨o, _, _, rfl, rfl, ?_, .inr (by dsimp only; omega)⟩
  unfold Step
  rw [show words.at (cfg_verify.no_flags (words.put (cfg_verify.new_slots_n a (words.at a 1 - x) x) 1 (words.at a 1 - x))) 1 = words.at a 1 - x by
    rw [no_flags_sp tc, at_put tb (by omega), ite_eq_left rfl, Nat.mod_eq_of_lt (by omega)]]
  exact st2

theorem does_up (ta : Tab a) (T : Two m0 m0' (words.at a) ρ ρ' m m') {x : Nat} (ok : Ok (cfg_verify.step_up a x)) :
    Does m0 m0' a (cfg_verify.step_up a x) ρ ρ' m (if m.sp + x ≤ 32 then some { m with sp := m.sp + x, fl := none } else none)
      (if m'.sp + x ≤ 32 then some { m' with sp := m'.sp + x, fl := none } else none) := by
  have sp := T.one.sp; have sp' := T.two.sp
  unfold cfg_verify.step_up at *
  dsimp only [cfg_verify.SP] at *
  by_cases h : words.at a 1 > 32 ∨ x > 32 - words.at a 1
  · rw [ite_eq_left h] at ok; exact absurd ok (fail_not_ok ta (by omega) (by omega))
  rw [ite_eq_right h] at ok ⊢
  rw [ite_eq_left (by omega), ite_eq_left (by omega), sp, sp']
  have tc := ta.put (i := 1) (by omega) (words.at a 1 + x)
  have st := (sp_two ta T (S' := fun i => words.at a 1 + x ≤ i) (k := words.at a 1 + x) (by omega) (fun i (h : words.at a 1 + x ≤ i) => by omega)).noFlags none none
  refine ⟨(ok_put ta (by omega) (by omega)).mp ((ok_no_flags tc).mp ok), _, _, rfl, rfl, ?_, .inl (by dsimp only; omega)⟩
  unfold Step
  rw [show words.at (cfg_verify.no_flags (words.put a 1 (words.at a 1 + x))) 1 = words.at a 1 + x by
    rw [no_flags_sp tc, at_put ta (by omega), ite_eq_left rfl, Nat.mod_eq_of_lt (by omega)]]
  exact st

/-! What `step_plain` and `plain` say of each operation. -/

section
set_option linter.unusedSimpArgs false
variable (a : List Nat) (x y z : Nat) (cal : List Nat) (m : M)
theorem v1 : cfg_verify.step_plain a 1 x y z cal = cfg_verify.set a (x % 32) (facts.number z) := by
  unfold cfg_verify.step_plain; simp only [↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, or_false, cfg_verify.cell]
theorem v3 : cfg_verify.step_plain a 3 x y z cal = cfg_verify.set a (x % 32) (words.at a (16 + y % 32)) := by
  unfold cfg_verify.step_plain; simp only [↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, or_false, cfg_verify.cell]
theorem v6 : cfg_verify.step_plain a 6 x y z cal = cfg_verify.step_bits a 6 (x % 32) (words.at a (16 + y % 32)) (words.at a (16 + z % 32)) := by
  unfold cfg_verify.step_plain; simp only [↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, or_false, cfg_verify.cell]
theorem v7 : cfg_verify.step_plain a 7 x y z cal = cfg_verify.step_bits a 7 (x % 32) (words.at a (16 + y % 32)) (words.at a (16 + z % 32)) := by
  unfold cfg_verify.step_plain; simp only [↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, or_false, cfg_verify.cell]
theorem v8 : cfg_verify.step_plain a 8 x y z cal = cfg_verify.step_bits a 8 (x % 32) (words.at a (16 + y % 32)) (words.at a (16 + z % 32)) := by
  unfold cfg_verify.step_plain; simp only [↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, or_false, cfg_verify.cell]
theorem v9 : cfg_verify.step_plain a 9 x y z cal = cfg_verify.step_select a (x % 32) (words.at a (16 + y % 32)) (words.at a (16 + z / 256 % 32)) (z % 256) := by
  unfold cfg_verify.step_plain; simp only [↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, or_false, cfg_verify.cell]
theorem v10 : cfg_verify.step_plain a 10 x y z cal = cfg_verify.step_compare a (words.at a (16 + x % 32)) (words.at a (16 + y % 32)) := by
  unfold cfg_verify.step_plain; simp only [↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, or_false, cfg_verify.cell]
theorem v12 : cfg_verify.step_plain a 12 x y z cal = cfg_verify.step_push a (x % 32) := by
  unfold cfg_verify.step_plain; simp only [↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, or_false, cfg_verify.cell]
theorem v13 : cfg_verify.step_plain a 13 x y z cal = cfg_verify.step_pop a (x % 32) := by
  unfold cfg_verify.step_plain; simp only [↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, or_false, cfg_verify.cell]
theorem v14 : cfg_verify.step_plain a 14 x y z cal = cfg_verify.step_store a (x % 32) y := by
  unfold cfg_verify.step_plain; simp only [↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, or_false, cfg_verify.cell]
theorem v15 : cfg_verify.step_plain a 15 x y z cal = cfg_verify.step_load a (x % 32) y := by
  unfold cfg_verify.step_plain; simp only [↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, or_false, cfg_verify.cell]
theorem v16 : cfg_verify.step_plain a 16 x y z cal = cfg_verify.step_down a x := by
  unfold cfg_verify.step_plain; simp only [↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, or_false, cfg_verify.cell]
theorem v17 : cfg_verify.step_plain a 17 x y z cal = cfg_verify.step_up a x := by
  unfold cfg_verify.step_plain; simp only [↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, or_false, cfg_verify.cell]
theorem v23 : cfg_verify.step_plain a 23 x y z cal = cfg_verify.step_call a cal := by
  unfold cfg_verify.step_plain; simp only [↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, or_false, cfg_verify.cell]
theorem v24 : cfg_verify.step_plain a 24 x y z cal = cfg_verify.step_compare a (words.at a (16 + x % 32)) (facts.number z) := by
  unfold cfg_verify.step_plain; simp only [↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, or_false, cfg_verify.cell]
theorem v25 : cfg_verify.step_plain a 25 x y z cal = cfg_verify.step_add a 0 (x % 32) (words.at a (16 + y % 32)) (facts.number z) := by
  unfold cfg_verify.step_plain; simp only [↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, or_false, cfg_verify.cell]
theorem v26 : cfg_verify.step_plain a 26 x y z cal = cfg_verify.step_add a 1 (x % 32) (words.at a (16 + y % 32)) (facts.number z) := by
  unfold cfg_verify.step_plain; simp only [↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, or_false, cfg_verify.cell]
theorem v27 : cfg_verify.step_plain a 27 x y z cal = cfg_verify.step_add a 0 (x % 32) (words.at a (16 + y % 32)) (words.at a (16 + z % 32)) := by
  unfold cfg_verify.step_plain; simp only [↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, or_false, cfg_verify.cell]
theorem v28 : cfg_verify.step_plain a 28 x y z cal = cfg_verify.step_add a 1 (x % 32) (words.at a (16 + y % 32)) (words.at a (16 + z % 32)) := by
  unfold cfg_verify.step_plain; simp only [↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, or_false, cfg_verify.cell]
theorem v29 : cfg_verify.step_plain a 29 x y z cal = a := by
  unfold cfg_verify.step_plain; simp only [↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, or_false, cfg_verify.cell]

theorem p1 : plain 1 x y z m = some { m with g := upd m.g (x % 32) z } := rfl
theorem p3 : plain 3 x y z m = some { m with g := upd m.g (x % 32) (m.g (y % 32)) } := rfl
theorem p6 : plain 6 x y z m = some { m with g := upd m.g (x % 32) (m.g (y % 32) ^^^ m.g (z % 32)), fl := none } := rfl
theorem p7 : plain 7 x y z m = some { m with g := upd m.g (x % 32) (m.g (y % 32) &&& m.g (z % 32)), fl := none } := rfl
theorem p8 : plain 8 x y z m = some { m with g := upd m.g (x % 32) (m.g (y % 32) ||| m.g (z % 32)), fl := none } := rfl
theorem p10 : plain 10 x y z m = some { m with fl := some (m.g (x % 32), m.g (y % 32)) } := rfl
theorem p12 : plain 12 x y z m = if m.sp = 0 then none else some { m with sp := m.sp - 1, sl := upd m.sl (m.sp - 1) (m.g (x % 32)) } := rfl
theorem p13 : plain 13 x y z m = if m.sp < 32 then some { m with g := upd m.g (x % 32) (m.sl m.sp), sp := m.sp + 1 } else none := rfl
theorem p14 : plain 14 x y z m = if m.sp + y < 32 then some { m with sl := upd m.sl (m.sp + y) (m.g (x % 32)) } else none := rfl
theorem p15 : plain 15 x y z m = if m.sp + y < 32 then some { m with g := upd m.g (x % 32) (m.sl (m.sp + y)) } else none := rfl
theorem p16 : plain 16 x y z m = if x ≤ m.sp then some { m with sp := m.sp - x, fl := none } else none := rfl
theorem p17 : plain 17 x y z m = if m.sp + x ≤ 32 then some { m with sp := m.sp + x, fl := none } else none := rfl
theorem p24 : plain 24 x y z m = some { m with fl := some (m.g (x % 32), z) } := rfl
theorem p25 : plain 25 x y z m = some { m with g := upd m.g (x % 32) ((m.g (y % 32) + z) % W64), fl := none } := rfl
theorem p26 : plain 26 x y z m = some { m with g := upd m.g (x % 32) ((m.g (y % 32) + W64 - z) % W64), fl := none } := rfl
theorem p27 : plain 27 x y z m = some { m with g := upd m.g (x % 32) ((m.g (y % 32) + m.g (z % 32)) % W64), fl := none } := rfl
theorem p28 : plain 28 x y z m = some { m with g := upd m.g (x % 32) ((m.g (y % 32) + W64 - m.g (z % 32)) % W64), fl := none } := rfl
theorem p29 : plain 29 x y z m = some m := rfl
theorem p9 {f : Nat × Nat} (h : m.fl = some f) :
    plain 9 x y z m = some { m with g := upd m.g (x % 32) (if holds (z % 256) f.1 f.2 then m.g (y % 32) else m.g (z / 256 % 32)) } := by
  show Option.map _ m.fl = _; rw [h]; rfl
end

/-- **An operation that neither branches nor calls**: if the verifier does not refuse, it can be done in both runs, and the path goes on beside them. -/
theorem plain_two (ta : Tab a) (T : Two m0 m0' (words.at a) ρ ρ' m m') {op x y z : Nat} {cal : List Nat} (hz : z < 1099511627776) (hop : op ≠ 23)
    (ok : Ok (cfg_verify.step_plain a op x y z cal)) :
    Does m0 m0' a (cfg_verify.step_plain a op x y z cal) ρ ρ' m (plain op x y z m) (plain op x y z m') := by
  have lo : ∀ i, i % 32 < 32 := fun i => Nat.mod_lt _ (by decide)
  have nx := T.fresh.next
  have lt := fun i => at_lt ta i
  have g := T.one.small.1; have g' := T.two.small.1
  obtain ⟨sv, vx, vx', vc⟩ := T.reg (lo y)
  obtain ⟨su, vy, vy', vd⟩ := T.reg (lo z)
  obtain ⟨sd, vz, vz', ve⟩ := T.reg (lo x)
  obtain ⟨n1, n2, n3, n4⟩ := number_parts z
  have n5 := n4 ρ T.one.zero; have n6 := n4 ρ' T.two.zero
  rw [Nat.mod_eq_of_lt hz] at n5 n6
  have ns : facts.sym (facts.number z) < words.at a 0 := by rw [n1]; omega
  have zs : z < W64 := Nat.lt_trans hz (by decide)
  by_cases h : op = 1
  · subst h; rw [v1] at ok ⊢; rw [p1, p1]; exact does_set ta T (lo x) n3 ns n5.symm n6.symm zs zs (fun _ => rfl) ok
  by_cases h : op = 3
  · subst h; rw [v3] at ok ⊢; rw [p3, p3]; exact does_set ta T (lo x) (lt _) sv vx vx' (g _) (g' _) vc ok
  by_cases h : op = 6
  · subst h; rw [v6] at ok ⊢; rw [p6, p6]
    have := step_bits_two ta T (op := 6) (.inl rfl) (lo x) vx vx' vy vy' vc vd (g _) (g' _) (g _) (g' _) ok
    rw [mset_reg (lo x), mset_reg (lo x)] at this
    exact does T rfl this
  by_cases h : op = 7
  · subst h; rw [v7] at ok ⊢; rw [p7, p7]
    have := step_bits_two ta T (op := 7) (.inr (.inl rfl)) (lo x) vx vx' vy vy' vc vd (g _) (g' _) (g _) (g' _) ok
    rw [mset_reg (lo x), mset_reg (lo x)] at this
    exact does T rfl this
  by_cases h : op = 8
  · subst h; rw [v8] at ok ⊢; rw [p8, p8]
    have := step_bits_two ta T (op := 8) (.inr (.inr rfl)) (lo x) vx vx' vy vy' vc vd (g _) (g' _) (g _) (g' _) ok
    rw [mset_reg (lo x), mset_reg (lo x)] at this
    exact does T rfl this
  by_cases h : op = 9
  · subst h; rw [v9] at ok ⊢
    obtain ⟨sw, wx, wx', wc⟩ := T.reg (lo (z / 256))
    obtain ⟨o, f, f', e, e', st⟩ := step_select_two ta T (lo x) sv sw (lt _) (lt _) vx vx' wx wx' vc wc (g _) (g' _) (g _) (g' _) ok
    rw [mset_reg (lo x), mset_reg (lo x)] at st
    rw [p9 x y z m e, p9 x y z m' e']
    exact does T rfl ⟨o, st⟩
  by_cases h : op = 10
  · subst h; rw [v10] at ok ⊢; rw [p10, p10]; exact does T rfl (step_compare_two ta T sd sv (lt _) (lt _) vz vz' vx vx' ve vc ok)
  by_cases h : op = 12
  · subst h; rw [v12] at ok ⊢; rw [p12, p12]; exact does_push ta T (lo x) ok
  by_cases h : op = 13
  · subst h; rw [v13] at ok ⊢; rw [p13, p13]; exact does_pop ta T (lo x) ok
  by_cases h : op = 14
  · subst h; rw [v14] at ok ⊢; rw [p14, p14]; exact does_store ta T (lo x) ok
  by_cases h : op = 15
  · subst h; rw [v15] at ok ⊢; rw [p15, p15]; exact does_load ta T (lo x) ok
  by_cases h : op = 16
  · subst h; rw [v16] at ok ⊢; rw [p16, p16]; exact does_down ta T ok
  by_cases h : op = 17
  · subst h; rw [v17] at ok ⊢; rw [p17, p17]; exact does_up ta T ok
  by_cases h : op = 24
  · subst h; rw [v24] at ok ⊢; rw [p24, p24]; exact does T rfl (step_compare_two ta T sd ns (lt _) n3 vz vz' n5.symm n6.symm ve (fun _ => rfl) ok)
  by_cases h : op = 25
  · subst h; rw [v25] at ok ⊢; rw [p25, p25]
    have := step_add_two ta T (sub := 0) (by decide) (lo x) sv ns vx vx' n5.symm n6.symm vc (fun _ => rfl) (g _) (g' _) ok
    rw [mset_reg (lo x), mset_reg (lo x), ite_eq_left rfl, ite_eq_left rfl] at this
    exact does T rfl this
  by_cases h : op = 26
  · subst h; rw [v26] at ok ⊢; rw [p26, p26]
    have := step_add_two ta T (sub := 1) (by decide) (lo x) sv ns vx vx' n5.symm n6.symm vc (fun _ => rfl) (g _) (g' _) ok
    rw [mset_reg (lo x), mset_reg (lo x), ite_eq_right (by decide), ite_eq_right (by decide)] at this
    exact does T rfl this
  by_cases h : op = 27
  · subst h; rw [v27] at ok ⊢; rw [p27, p27]
    have := step_add_two ta T (sub := 0) (by decide) (lo x) sv su vx vx' vy vy' vc vd (g _) (g' _) ok
    rw [mset_reg (lo x), mset_reg (lo x), ite_eq_left rfl, ite_eq_left rfl] at this
    exact does T rfl this
  by_cases h : op = 28
  · subst h; rw [v28] at ok ⊢; rw [p28, p28]
    have := step_add_two ta T (sub := 1) (by decide) (lo x) sv su vx vx' vy vy' vc vd (g _) (g' _) ok
    rw [mset_reg (lo x), mset_reg (lo x), ite_eq_right (by decide), ite_eq_right (by decide)] at this
    exact does T rfl this
  by_cases h : op = 29
  · subst h; rw [v29] at ok ⊢; rw [p29, p29]; exact does T rfl ⟨ok, .now (.refl ta) T⟩
  exfalso
  unfold cfg_verify.step_plain at ok
  simp only [*, false_or, ↓reduceIte] at ok
  exact fail_not_ok ta (by omega) (by omega) ok

end

end OdeVerify
