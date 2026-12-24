import Act
/-!
# The loop

The verifier follows a round once. At the loop's head it gives a new symbol to every register that the proof does not say the loop keeps; of these symbols only the
claimed facts are known. When a path comes back to the head, it asks for the same facts again, that all else is as it was, and that one register is greater
than at the start of the round.

`again_does`: such a path is one that fits what is known at the head, under other numbers for the new symbols. So what is known of the rounds to come, that
all of them with a greater register are good, says that this path is.

`enter_does`: by induction on how much that register can still grow, no condition is left when the loop is entered.
-/

namespace OdeVerify

section
variable {E : Fn} {pb : List Nat} {head : Nat} {m0 m0' m m' : M} {a b : List Nat} {ρ ρ' σ σ' : Nat → Nat}

theorem side_eq (a : List Nat) (s : Nat) : cfg_verify.side a s = side (words.at a) s := rfl

/-- A side that is no register's: a number, or what a parameter was. -/
theorem fixed_parts {s : Nat} (A : Agree 33 ρ σ) : val σ (cfg_verify.fixed s) = val ρ (cfg_verify.fixed s) ∧ facts.sym (cfg_verify.fixed s) < 33 := by
  have : facts.sym (cfg_verify.fixed s) < 33 := by
    unfold cfg_verify.fixed; split
    · rw [(number_parts _).1]; omega
    · rw [(just_parts (by omega) (by omega)).1]; omega
  exact ⟨A.val this, this⟩

theorem facts_ok_all {n : Nat} (h : cfg_verify.facts_ok_n a pb n ≠ 0) {k : Nat} (hk : k < n) : cfg_verify.fact_ok a pb k ≠ 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cfg_verify.facts_ok_n] at h
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one, Nat.lt_add_one, ↓reduceDIte] at h
    split at h
    · exact absurd rfl h
    next c =>
      by_cases e : k = n
      · subst e; exact h
      · exact ih c (by omega)

theorem as_then_all {n : Nat} (h : cfg_verify.as_then_n a pb n ≠ 0) {k : Nat} (hk : k < n) : cfg_verify.as_then a pb k ≠ 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cfg_verify.as_then_n] at h
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one, Nat.lt_add_one, ↓reduceDIte] at h
    split at h
    · exact absurd rfl h
    next c =>
      by_cases e : k = n
      · subst e; exact h
      · exact ih c (by omega)

/-- A fact that is shown, of the numbers in one run. -/
theorem fact_holds (ta : Tab a) (h0 : ρ 32 = 0) (F : Facts ρ (words.at a)) {k : Nat} (h : cfg_verify.fact_ok a pb k ≠ 0) : Holds pb ρ (words.at a) k := fun hk => by
  unfold cfg_verify.fact_ok at h
  dsimp only [fn_proof.FACT] at h
  rw [ite_eq_right hk] at h
  exact shown_sound h0 ta F (shown_one h)

/-- A register is as it was, or one that the loop may change, and no less clean; a slot in use is as it was. -/
theorem as_then_says {i : Nat} (h : cfg_verify.as_then a pb i ≠ 0) :
    words.at a (16 + i) = words.at a (928 + i) ∨ (32 ≤ i ∧ i - 32 < words.at a 1) ∨
      (i < 32 ∧ words.at pb (32 + i) = 0 ∧ facts.clean (words.at a (928 + i)) ≤ facts.clean (words.at a (16 + i))) := by
  unfold cfg_verify.as_then at h
  dsimp only [cfg_verify.THEN, cfg_verify.SP, cfg_verify.SLOT, fn_proof.KEPT] at h
  rw [show cfg_verify.cell a i = words.at a (16 + i) from rfl] at h
  split at h
  next c => rcases c with c | c; · exact .inl c
            · exact .inr (.inl c)
  split at h
  next c => exact .inr (.inr ⟨c.1.1, c.1.2, c.2⟩)
  · exact absurd rfl h

open Classical in
/-- The numbers of ρ, but for the symbols of the registers that the loop may change: these stand for what the registers hold now. -/
noncomputable def renumber (pb : List Nat) (h g ρ : Nat → Nat) : Nat → Nat := fun s =>
  if c : ∃ i, i < 32 ∧ words.at pb (32 + i) = 0 ∧ facts.sym (h (16 + i)) = s then g c.choose else ρ s

theorem renumber_var {h : Nat → Nat} {n0 : Nat} (H : Headed pb h n0) (g ρ : Nat → Nat) {i : Nat} (hi : i < 32) (v : words.at pb (32 + i) = 0) :
    renumber pb h g ρ (facts.sym (h (16 + i))) = g i := by
  have c : ∃ j, j < 32 ∧ words.at pb (32 + j) = 0 ∧ facts.sym (h (16 + j)) = facts.sym (h (16 + i)) := ⟨i, hi, v, rfl⟩
  unfold renumber; rw [dite_eq_left c]
  have := c.choose_spec
  rw [H.own i c.choose (by omega) (by omega) (H.var i hi v).1 this.2.2]

theorem renumber_old {h : Nat → Nat} {n0 : Nat} (H : Headed pb h n0) (g ρ : Nat → Nat) : Agree n0 ρ (renumber pb h g ρ) := fun s hs => by
  unfold renumber; rw [dite_eq_right]
  rintro ⟨i, hi, v, e⟩
  have := (H.var i hi v).1; omega

/-- **Back at the head**, a path fits what is known there. -/
theorem again_two (ta : Tab a) (T : Two m0 m0' (words.at a) ρ ρ' m m') {h : Nat → Nat} {n0 : Nat} (F : Fits pb a h n0) (one : Facts ρ h) (two : Facts ρ' h) (same : Same h ρ ρ')
    (sp : words.at a 1 = words.at a 912) (as : cfg_verify.as_then_n a pb 64 ≠ 0) (fo : cfg_verify.facts_ok_n a pb 4 ≠ 0) :
    Two m0 m0' h (renumber pb h m.g ρ) (renumber pb h m'.g ρ') m m' := by
  have H := F.headed
  have low := H.low
  have at' : ∀ i, i < 64 → words.at a (16 + i) = h (16 + i) ∨ (32 ≤ i ∧ i - 32 < words.at a 1) ∨
      (i < 32 ∧ words.at pb (32 + i) = 0 ∧ facts.clean (h (16 + i)) ≤ facts.clean (words.at a (16 + i))) := fun i hi => by
    have := as_then_says (as_then_all as hi); rwa [F.cells i hi] at this
  have sp' : words.at a 1 = h 1 := by rw [sp, F.sp]
  -- what a cell of h stands for now
  have old : ∀ {ρ g : Nat → Nat} {i : Nat}, i < 64 → facts.sym (h (16 + i)) < n0 → val (renumber pb h g ρ) (h (16 + i)) = val ρ (h (16 + i)) := fun hi l => (renumber_old H _ _).val l
  have reg : ∀ {m0 ρ m}, Inv m0 (fun i => words.at a 1 ≤ i) (words.at a) ρ m → ∀ r, r < 32 → (m.g r : Int) = val (renumber pb h m.g ρ) (h (16 + r)) := fun {m0 ρ m} I r hr => by
    by_cases v : words.at pb (32 + r) = 0
    · rw [(H.var r hr v).2, renumber_var H _ _ hr v]
    · rw [old (by omega) (Nat.lt_of_not_le fun l => v (H.only r (by omega) l).2), I.reg r hr]
      rcases at' r (by omega) with e | e | e
      · rw [e]
      · omega
      · exact absurd e.2.1 v
  have inv : ∀ {m0 ρ m}, Inv m0 (fun i => words.at a 1 ≤ i) (words.at a) ρ m → Facts ρ h → Inv m0 (fun i => h 1 ≤ i) h (renumber pb h m.g ρ) m := fun {m0 ρ m} I f => by
    have A := renumber_old H m.g ρ
    refine ⟨by rw [A 32 (by omega)]; exact I.zero, fun s => ?_, fun r hr => by rw [A r (by omega)]; exact I.entry r hr, by rw [I.sp, sp'], reg I, fun i hi hS => ?_, fun e => absurd H.flags e, ?_, I.small⟩
    · unfold renumber; split
      · exact I.small.1 _
      · exact I.low s
    · have l : facts.sym (h (16 + (32 + i))) < n0 := Nat.lt_of_not_le fun l => by have := (H.only (32 + i) (by omega) l).1; omega
      have e : words.at a (16 + (32 + i)) = h (16 + (32 + i)) := by
        rcases at' (32 + i) (by omega) with e | e | e
        · exact e
        · omega
        · omega
      have o := old (ρ := ρ) (g := m.g) (i := 32 + i) (by omega) l
      rw [show 48 + i = 16 + (32 + i) by omega, o, ← e, ← Nat.add_assoc]
      exact I.slot i hi (by omega)
    · refine H.said ρ _ f A fun k hk hne => ?_
      have r := fact_holds ta I.zero I.facts (facts_ok_all fo hk) hne
      have s : ∀ s, val (renumber pb h m.g ρ) (side h s) = val ρ (side (words.at a) s) := fun s => by
        unfold side; split
        · exact (fixed_parts fun x hx => A x (by omega)).1
        · rw [← reg I _ (Nat.mod_lt _ (by decide)), I.reg _ (Nat.mod_lt _ (by decide))]
      rw [s, s]; exact r
  refine ⟨H.fresh, inv T.one one, inv T.two two, ⟨fun i hi c => ?_, fun e => absurd H.flags e⟩⟩
  by_cases l : facts.sym (h (16 + i)) < n0
  · rw [old hi l, old hi l]; exact same.cell i hi c
  · obtain ⟨hr, v⟩ := H.only i hi (by omega)
    rw [← reg T.one i hr, ← reg T.two i hr]
    refine congrArg _ ((T.reg hr).2.2.2 ?_)
    rcases at' i hi with e | e | e
    · rw [e]; exact c
    · omega
    · have := clean_le (words.at a (16 + i)); omega

theorem again_does (H : Held E head a) (hpc : words.at a 905 = head) (l : words.at a 2 ≠ 0) (ok : Ok (cfg_verify.step_again a pb)) :
    Ok a ∧ Held E head (cfg_verify.step_again a pb) ∧ (Goods E pb head m0 m0' (cfg_verify.step_again a pb) → Goods E pb head m0 m0' a) := by
  have ta := H.tab
  unfold cfg_verify.step_again at *
  dsimp only [cfg_verify.SP, cfg_verify.SP_THEN, cfg_verify.THEN] at *
  rw [show cfg_verify.cell a (cfg_verify.grower pb) = words.at a (16 + cfg_verify.grower pb) from rfl] at ok ⊢
  by_cases c1 : (words.at a 1 ≠ words.at a 912 ∨ cfg_verify.as_then_n a pb 64 = 0) ∨ cfg_verify.facts_ok_n a pb 4 = 0
  · rw [ite_eq_left c1] at ok; exact absurd ok (fail_not_ok ta (by omega) (by omega))
  rw [ite_eq_right c1] at ok ⊢
  by_cases c2 : facts.le a (words.at a (928 + cfg_verify.grower pb)) 1 (words.at a (16 + cfg_verify.grower pb)) 0 = 0
  · rw [ite_eq_left c2] at ok; exact absurd ok (fail_not_ok ta (by omega) (by omega))
  rw [ite_eq_right c2] at ok ⊢
  unfold cfg_verify.end_path cfg_verify.ON at *
  have e : ∀ i, i ≠ 906 → words.at (words.put a 906 0) i = words.at a i := fun i hi => by rw [at_put ta (by omega), ite_eq_right hi]
  have e' : ∀ i, 128 ≤ i → i < 904 ∨ 907 ≤ i → words.at (words.put a 906 0) i = words.at a i := fun i _ _ => e i (by omega)
  refine ⟨(ok_put ta (by omega) (by omega)).mp ok, H.same (ta.put (by omega) _) e' fun h => absurd (by rw [at_put ta (by omega), ite_eq_left rfl]) h, fun G => ⟨fun _ ρ ρ' m m' T u C => ?_, G.asides H e'⟩⟩
  obtain ⟨h, n0, F, le, K⟩ := C l
  have B := grower_lt pb
  have T2 := again_two ta T F K.one K.two K.same (by omega) (fun h => c1 (.inl (.inr h))) (fun h => c1 (.inr h))
  rw [hpc]
  refine K.again _ _ m m' T2 (renumber_old F.headed _ _) (renumber_old F.headed _ _) ?_
  have g := le_sound T.one.zero ta T.one.facts (le_one c2)
  rw [F.cells _ (by omega), ← T.one.reg _ B] at g
  omega

end

end OdeVerify
