import RefuteScan

/-!
# Soundness of column-by-column refutation (`checkCols`) and `refutesBytes_sound`

Proves:
1. Downward strong induction over sinks: if `checkSinksCol` and the final row succeed at
   column `col`, then `evalCol s nStarts col r ≠ 0` for **every** row `0 ≤ r < totalRows`!
2. Column-by-column evaluation agrees identically with `Ode.Arithmetic.derive` on every
   step (`0 ≤ t < steps.length`), including exact division of every coefficient (and
   all columns past `maxCols - 1` are identically `0` because `r.coeff.length < maxCols`)!
3. The last row has `allZero last.coeff = true` and `last.constant < 0`, so
   `Ode.Arithmetic.verify starts.toArray steps = true`!
4. **Main theorem `refutesBytes_sound`:**
   Whenever `refutesBytes g s = 1`, there exist `gs`, `starts`, `steps` such that:
   - `parseGiven g = some gs`,
   - `parseProof s = some (starts, steps)`,
   - `Ode.Arithmetic.refutes gs starts steps = true`, and
   - `∀ v : Nat → Int, ¬ ∀ r ∈ gs, r.holds v` (directly via `Ode.Arithmetic.refutes_sound`).
-/

namespace RefuteMath
open Ode.Arithmetic

/-! ## Step 4: Column-wise properties of `Arithmetic.combine`, `divide`, and `derive` -/

private theorem scale_getD (a : Int) (cs : List Int) (k : Nat) :
    (scale a cs).getD k 0 = a * cs.getD k 0 := by
  induction cs generalizing k with
  | nil => simp [scale]
  | cons c cs ih =>
    cases k with
    | zero => simp [scale]
    | succ k' => simpa [scale] using ih k'

private theorem scale_length (a : Int) (cs : List Int) : (scale a cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons _ _ ih => simp [scale, ih]

private theorem quotient_getD (d : Int) (cs : List Int) (k : Nat) :
    (quotient d cs).getD k 0 = cs.getD k 0 / d := by
  induction cs generalizing k with
  | nil => simp [quotient]
  | cons c cs ih =>
    cases k with
    | zero => simp [quotient]
    | succ k' => simpa [quotient] using ih k'

private theorem quotient_length (d : Int) (cs : List Int) : (quotient d cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons _ _ ih => simp [quotient, ih]

private theorem sum_getD (xs ys : List Int) (k : Nat) :
    (sum xs ys).getD k 0 = xs.getD k 0 + ys.getD k 0 := by
  induction xs generalizing ys k with
  | nil => simp [sum]
  | cons x xs ih =>
    cases ys with
    | nil => simp [sum]
    | cons y ys =>
      cases k with
      | zero => simp [sum]
      | succ k' => simpa [sum] using ih ys k'

private theorem sum_length (xs ys : List Int) : (sum xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [sum]
  | cons _ xs ih =>
    cases ys with
    | nil => simp [sum]
    | cons _ ys => simp [sum, ih]

private theorem scale_quotient_eq (d : Int) (cs : List Int)
    (h : ∀ k < cs.length, d * (cs.getD k 0 / d) = cs.getD k 0) :
    scale d (quotient d cs) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [quotient, scale, List.cons.injEq]
    refine ⟨?_, ih (fun k hk => ?_)⟩
    · simpa using h 0 (by simp)
    · simpa [List.getD_cons_succ] using h (k + 1) (by simp; omega)

private theorem allZero_of_getD (cs : List Int) (h : ∀ k < cs.length, cs.getD k 0 = 0) :
    allZero cs = true := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [allZero, Bool.and_eq_true, beq_iff_eq]
    refine ⟨?_, ih (fun k hk => ?_)⟩
    · simpa using h 0 (by simp)
    · simpa [List.getD_cons_succ] using h (k + 1) (by simp; omega)

private theorem combine_coeff_getD (a : Int) (p : Row) (b : Int) (q : Row) (k : Nat) :
    (combine a p b q).coeff.getD k 0 = a * p.coeff.getD k 0 + b * q.coeff.getD k 0 := by
  unfold combine; dsimp only
  rw [sum_getD]
  have ha : (if a == 1 then p.coeff else scale a p.coeff).getD k 0 = a * p.coeff.getD k 0 := by
    by_cases h1 : a = 1
    · subst h1; simp
    · have : (a == 1) = false := beq_eq_false_iff_ne.mpr h1
      rw [this]; exact scale_getD a p.coeff k
  have hb : (if b == 1 then q.coeff else scale b q.coeff).getD k 0 = b * q.coeff.getD k 0 := by
    by_cases h1 : b = 1
    · subst h1; simp
    · have : (b == 1) = false := beq_eq_false_iff_ne.mpr h1
      rw [this]; exact scale_getD b q.coeff k
  rw [ha, hb]

private theorem combine_coeff_length (a : Int) (p : Row) (b : Int) (q : Row) :
    (combine a p b q).coeff.length = max p.coeff.length q.coeff.length := by
  unfold combine; dsimp only
  rw [sum_length]
  have ha : (if a == 1 then p.coeff else scale a p.coeff).length = p.coeff.length := by
    split <;> simp [scale_length]
  have hb : (if b == 1 then q.coeff else scale b q.coeff).length = q.coeff.length := by
    split <;> simp [scale_length]
  rw [ha, hb]

attribute [-simp] List.getD_eq_getElem?_getD

/-! ## Step 5: Sink induction & `evalCol` properties -/

private theorem evalCol_eq_zero_iff (s : List Nat) (nStarts col row : Nat) :
    evalCol s nStarts col row = 0 ↔
    evalColW s nStarts col row 0 = 0 ∧ evalColW s nStarts col row 1 = 0 := by
  unfold evalCol
  have hw : 0 < W64 := by decide
  constructor
  · intro h
    have h0 : evalColW s nStarts col row 0 * W64 = 0 := Nat.eq_zero_of_add_eq_zero_right h
    have h1 : evalColW s nStarts col row 1 = 0 := Nat.eq_zero_of_add_eq_zero_left h
    have h0' : evalColW s nStarts col row 0 = 0 := by
      rcases Nat.mul_eq_zero.mp h0 with ha | hb
      · exact ha
      · exact absurd hb (by decide)
    exact ⟨h0', h1⟩
  · intro ⟨h0, h1⟩; simp [h0, h1]

private theorem rowUsedAfter_sound (s : List Nat) (starts : List Row) (steps : List Step)
    (hidx : ProofIndexOk s 0 starts steps 0)
    (target stepRow : Nat) (hge : starts.length ≤ stepRow)
    (hused : rowUsedAfter s target stepRow (starts.length + steps.length) = 1) :
    ∃ r, stepRow ≤ r ∧ r < starts.length + steps.length ∧
      ∃ st, steps[r - starts.length]? = some st ∧ (st.i = target ∨ st.j = target) := by
  rw [rowUsedAfter] at hused
  by_cases hdone : stepRow ≥ starts.length + steps.length
  · simp [hdone] at hused
  · simp only [hdone, ↓reduceDIte, ↓reduceIte] at hused
    have ht_lt : stepRow - starts.length < steps.length := by omega
    have hstep_info := hidx.2 (stepRow - starts.length) ht_lt
    have hadd : starts.length + (stepRow - starts.length) = stepRow := by omega
    rw [hadd] at hstep_info
    rcases hstep_info with ⟨hlp, hc1, hc2, st, hst, _, _, _, _, _, _, _, _, hf0, _, hf2, _, _⟩
    have hlp_not : ¬(nthNbLine s 0 stepRow ≥ s.length) := by omega
    have hcb_not : ¬(lineCend s (nthNbLine s 0 stepRow) < nthNbLine s 0 stepRow ∨ lineCend s (nthNbLine s 0 stepRow) > s.length) := by omega
    simp only [hlp_not, hcb_not, ↓reduceIte, hf0, hf2] at hused
    by_cases hhit : st.i = target ∨ st.j = target
    · exact ⟨stepRow, Nat.le_refl _, by omega, st, hst, hhit⟩
    · simp only [(not_or.mp hhit).1, (not_or.mp hhit).2, ↓reduceIte] at hused
      have ⟨r, hr1, hr2, st', hst', hhit'⟩ :=
        rowUsedAfter_sound s starts steps hidx target (stepRow + 1) (by omega) hused
      exact ⟨r, by omega, hr2, st', hst', hhit'⟩
termination_by (starts.length + steps.length) - stepRow
decreasing_by omega

/-- Evaluating a step row `r ≥ starts.length` succeeds only if BOTH child rows `st.i` and `st.j` succeed! -/
private theorem evalCol_step_unfold (s : List Nat) (starts : List Row) (steps : List Step)
    (hidx : ProofIndexOk s 0 starts steps 0) (col r : Nat)
    (hr1 : starts.length ≤ r) (hr2 : r < starts.length + steps.length) :
    ∃ st, steps[r - starts.length]? = some st ∧ st.i < r ∧ st.j < r ∧
      0 < st.a ∧ 0 < st.b ∧ 0 < st.d ∧ st.a < B126 ∧ st.b < B126 ∧ st.d < B126 ∧
      evalCol s starts.length col r =
        s126Div (s126Add (s126Mul st.a (evalCol s starts.length col st.i))
                         (s126Mul st.b (evalCol s starts.length col st.j)))
                st.d (if col = 0 then 1 else 0) := by
  have ht_lt : r - starts.length < steps.length := by omega
  have hinfo := hidx.2 (r - starts.length) ht_lt
  have hadd : starts.length + (r - starts.length) = r := by omega
  rw [hadd] at hinfo
  rcases hinfo with ⟨hlp, hc1, hc2, st, hst, hi, hj, ha, hb, hd, halt, hblt, hdlt, hf0, hf1, hf2, hf3, hf4⟩
  refine ⟨st, hst, by omega, by omega, ha, hb, hd, halt, hblt, hdlt, ?_⟩
  have hlp_not : ¬(nthNbLine s 0 r ≥ s.length) := by omega
  have hcb_not : ¬(lineCend s (nthNbLine s 0 r) < nthNbLine s 0 r ∨ lineCend s (nthNbLine s 0 r) > s.length) := by omega
  have hge_ns : ¬(r < starts.length) := by omega
  have hfi : ¬(st.i ≥ r) := by omega
  have hfj : ¬(st.j ≥ r) := by omega
  have hfa : st.a ≠ 0 := by omega
  have hfb : st.b ≠ 0 := by omega
  have hfd : st.d ≠ 0 := by omega
  unfold evalCol s126Div
  have hw : ∀ w, evalColW s starts.length col r w =
      s126DivW (s126Add (s126Mul st.a (evalCol s starts.length col st.i))
                        (s126Mul st.b (evalCol s starts.length col st.j)))
               st.d (if col = 0 then 1 else 0) w := by
    intro w
    rw [evalColW]
    simp only [hlp_not, hcb_not, hge_ns, ↓reduceIte, hf0, hf1, hf2, hf3, hf4, hfi, hfj, hfa, hfb, hfd, addWord_eq]
    rfl
  rw [hw 0, hw 1]; rfl

private theorem evalCol_start_unfold (s : List Nat) (starts : List Row) (steps : List Step)
    (hidx : ProofIndexOk s 0 starts steps 0) (col k : Nat) (hk : k < starts.length) :
    ∃ r, starts[k]? = some r ∧
      evalCol s starts.length col k ≠ 0 ∧
      decode (evalCol s starts.length col k) =
        if col = 0 then r.constant else r.coeff.getD (col - 1) 0 := by
  have ⟨hlp, hc1, hc2, r, hr, hcol0, hcolk⟩ := hidx.1 k hk
  refine ⟨r, hr, ?_⟩
  have hlp_not : ¬(nthNbLine s 0 k ≥ s.length) := by omega
  have hcb_not : ¬(lineCend s (nthNbLine s 0 k) < nthNbLine s 0 k ∨ lineCend s (nthNbLine s 0 k) > s.length) := by omega
  have hev : evalCol s starts.length col k = rLineCol s (nthNbLine s 0 k) (lineCend s (nthNbLine s 0 k)) col := by
    unfold evalCol
    have h0 : evalColW s starts.length col k 0 = rLineCol s (nthNbLine s 0 k) (lineCend s (nthNbLine s 0 k)) col / W64 := by
      rw [evalColW]; simp only [hlp_not, hcb_not, hk, ↓reduceIte]
    have h1 : evalColW s starts.length col k 1 = rLineCol s (nthNbLine s 0 k) (lineCend s (nthNbLine s 0 k)) col % W64 := by
      rw [evalColW]; simp only [hlp_not, hcb_not, hk, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
    rw [h0, h1, Nat.mul_comm, Nat.div_add_mod]
  rw [hev]
  cases col with
  | zero => simp [hcol0]
  | succ col' =>
    simp only [Nat.add_sub_cancel, show col' + 1 ≠ 0 by omega, ↓reduceIte]
    by_cases hlt : col' < r.coeff.length
    · exact (hcolk col').1 hlt
    · have hge : col' ≥ r.coeff.length := by omega
      have hcode := (hcolk col').2 hge
      rw [hcode]
      refine ⟨by decide, ?_⟩
      have hget : r.coeff.getD col' 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [hget]; unfold decode; omega

private theorem checkSinksCol_at (s : List Nat) (nStarts col r start totalRows : Nat)
    (hge : start ≤ r) (hlt : r + 1 < totalRows)
    (hok : checkSinksCol s nStarts col start totalRows = 1)
    (hnotused : rowUsedAfter s r (r + 1) totalRows ≠ 1) :
    evalCol s nStarts col r ≠ 0 := by
  rw [checkSinksCol] at hok
  have hnotdone : ¬(start + 1 ≥ totalRows) := by omega
  simp only [hnotdone, ↓reduceDIte, ↓reduceIte] at hok
  by_cases heq : start = r
  · subst heq
    simp only [hnotused, ↓reduceIte] at hok
    by_cases hz : evalColW s nStarts col start 0 = 0 ∧ evalColW s nStarts col start 1 = 0
    · simp [hz] at hok
    · intro h0; exact hz ((evalCol_eq_zero_iff s nStarts col start).mp h0)
  · by_cases huse : rowUsedAfter s start (start + 1) totalRows = 1
    · simp only [huse, ↓reduceIte] at hok
      exact checkSinksCol_at s nStarts col r (start + 1) totalRows (by omega) hlt hok hnotused
    · simp only [huse, ↓reduceIte] at hok
      by_cases hz : evalColW s nStarts col start 0 = 0 ∧ evalColW s nStarts col start 1 = 0
      · simp [hz] at hok
      · simp only [hz, ↓reduceIte] at hok
        exact checkSinksCol_at s nStarts col r (start + 1) totalRows (by omega) hlt hok hnotused
termination_by totalRows - start
decreasing_by all_goals omega

/-- **Downward strong induction on sinks**: if `checkSinksCol` succeeded AND the last row succeeded
    at column `col`, then `evalCol` succeeds on **EVERY** row `r < starts.length + steps.length`! -/
private theorem evalCol_all_nonzero (s : List Nat) (starts : List Row) (steps : List Step)
    (hidx : ProofIndexOk s 0 starts steps 0) (col : Nat)
    (hne : 0 < starts.length + steps.length)
    (hsinks : checkSinksCol s starts.length col starts.length (starts.length + steps.length) = 1)
    (hlast : evalCol s starts.length col (starts.length + steps.length - 1) ≠ 0) :
    ∀ r, r < starts.length + steps.length → evalCol s starts.length col r ≠ 0 := by
  intro r hr
  -- Induction on `d = (starts.length + steps.length - 1) - r`!
  suffices ∀ d r, r < starts.length + steps.length → (starts.length + steps.length - 1) - r = d →
      evalCol s starts.length col r ≠ 0 by
    exact this ((starts.length + steps.length - 1) - r) r hr rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro r hr hd
    by_cases hst : r < starts.length
    · exact (evalCol_start_unfold s starts steps hidx col r hst).choose_spec.2.1
    · by_cases htop : r = starts.length + steps.length - 1
      · subst htop; exact hlast
      · by_cases hused : rowUsedAfter s r (r + 1) (starts.length + steps.length) = 1
        · have ⟨r', hr'1, hr'2, st, hst', hhit⟩ :=
            rowUsedAfter_sound s starts steps hidx r (r + 1) (by omega) hused
          have hr'_nz : evalCol s starts.length col r' ≠ 0 :=
            ih ((starts.length + steps.length - 1) - r') (by omega) r' hr'2 rfl
          have ⟨st2, hst2, _, _, _, _, _, _, _, _, hev⟩ :=
            evalCol_step_unfold s starts steps hidx col r' (by omega) hr'2
          rw [hst'] at hst2
          have hseq : st = st2 := Option.some.inj hst2
          subst hseq
          rw [hev] at hr'_nz
          have ⟨hsm, _, _, _, _, _⟩ := s126Div_sound hr'_nz
          have ⟨hmi, hmj, _, _⟩ := s126Add_sound (Nat.ne_of_gt hsm.1)
          rcases hhit with rfl | rfl
          · have ⟨_, _, hvi, _, _⟩ := s126Mul_sound (Nat.ne_of_gt hmi.1)
            exact Nat.ne_of_gt hvi.1
          · have ⟨_, _, hvj, _, _⟩ := s126Mul_sound (Nat.ne_of_gt hmj.1)
            exact Nat.ne_of_gt hvj.1
        · exact checkSinksCol_at s starts.length col r starts.length (starts.length + steps.length)
            (by omega) (by omega) hsinks hused

private theorem s126DivW_lo_lt (x d fm : Nat) : s126DivW x d fm 1 < W64 := by
  have hw : 0 < W64 := by decide
  have hsub : ∀ n : Nat, n < W64 → n ≠ 0 → W64 - n < W64 := fun n _ hne => Nat.sub_lt hw (Nat.pos_of_ne_zero hne)
  have hsub1 : ∀ n : Nat, W64 - 1 - n < W64 := fun n => by
    have h1 : W64 - 1 < W64 := Nat.sub_lt hw (by decide)
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) h1
  unfold s126DivW s126DivNegW; dsimp only
  repeat (first
    | exact hw
    | exact Nat.mod_lt _ hw
    | exact hsub1 _
    | (apply hsub _ (Nat.mod_lt _ hw); assumption)
    | split)

private theorem evalColW_lo_lt (s : List Nat) (nStarts col row : Nat) :
    evalColW s nStarts col row 1 < W64 := by
  have hw : 0 < W64 := by decide
  rw [evalColW]
  split
  · exact hw
  · split
    · exact hw
    · split
      · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; exact Nat.mod_lt _ hw
      · split
        · exact hw
        · split
          · exact hw
          · split
            · exact hw
            · split
              · exact hw
              · split
                · exact hw
                · exact s126DivW_lo_lt _ _ _

private theorem checkSinksCol_zero_or_one (s : List Nat) (nStarts col r totalRows : Nat) :
    checkSinksCol s nStarts col r totalRows = 0 ∨ checkSinksCol s nStarts col r totalRows = 1 := by
  rw [checkSinksCol]
  by_cases hdone : r + 1 ≥ totalRows
  · rw [ite_eq_left_iff.mpr fun hn => absurd hdone hn]; exact Or.inr rfl
  · rw [ite_eq_right_iff.mpr fun hp => absurd hp hdone]
    by_cases hu : rowUsedAfter s r (r + 1) totalRows = 1
    · rw [ite_eq_left_iff.mpr fun hn => absurd hu hn]
      exact checkSinksCol_zero_or_one s nStarts col (r + 1) totalRows
    · rw [ite_eq_right_iff.mpr fun hp => absurd hp hu]
      by_cases hz : evalColW s nStarts col r 0 = 0 ∧ evalColW s nStarts col r 1 = 0
      · rw [ite_eq_left_iff.mpr fun hn => absurd hz hn]; exact Or.inl rfl
      · rw [ite_eq_right_iff.mpr fun hp => absurd hp hz]
        exact checkSinksCol_zero_or_one s nStarts col (r + 1) totalRows
termination_by totalRows - r
decreasing_by all_goals omega

private theorem checkCols_at (s : List Nat) (nStarts totalRows col start maxCols : Nat)
    (hge : start ≤ col) (hlt : col < maxCols)
    (hok : checkCols s nStarts totalRows start maxCols = 1) :
    0 < totalRows ∧
    checkSinksCol s nStarts col nStarts totalRows = 1 ∧
    (col = 0 → evalCol s nStarts 0 (totalRows - 1) ≠ 0 ∧ decode (evalCol s nStarts 0 (totalRows - 1)) < 0) ∧
    (col ≥ 1 → evalCol s nStarts col (totalRows - 1) = B126) := by
  rw [checkCols] at hok
  have hnotdone : ¬(start ≥ maxCols) := by omega
  simp only [hnotdone, ↓reduceDIte, ↓reduceIte] at hok
  by_cases htot : totalRows = 0
  · simp [htot] at hok
  · simp only [htot, ↓reduceIte] at hok
    by_cases hsk : checkSinksCol s nStarts start nStarts totalRows = 0
    · simp [hsk] at hok
    · simp only [hsk, ↓reduceIte] at hok
      have hsk1 : checkSinksCol s nStarts start nStarts totalRows = 1 := by
        rcases checkSinksCol_zero_or_one s nStarts start nStarts totalRows with h0 | h1
        · exact absurd h0 hsk
        · exact h1
      by_cases heq : start = col
      · subst heq
        refine ⟨by omega, hsk1, ?_, ?_⟩
        · intro hc0; subst hc0
          simp only [↓reduceIte] at hok
          by_cases hbad : (evalColW s nStarts 0 (totalRows - 1) 0 = 0 ∧ evalColW s nStarts 0 (totalRows - 1) 1 = 0) ∨
                          evalColW s nStarts 0 (totalRows - 1) 0 ≥ W62
          · simp [hbad] at hok
          · have hnz : evalCol s nStarts 0 (totalRows - 1) ≠ 0 := by
              intro h0; exact hbad (Or.inl ((evalCol_eq_zero_iff s nStarts 0 (totalRows - 1)).mp h0))
            have hltB : evalCol s nStarts 0 (totalRows - 1) < B126 := by
              unfold evalCol
              have hhi : evalColW s nStarts 0 (totalRows - 1) 0 < W62 := by omega
              have hlo : evalColW s nStarts 0 (totalRows - 1) 1 < W64 := evalColW_lo_lt s nStarts 0 (totalRows - 1)
              have hmul : (evalColW s nStarts 0 (totalRows - 1) 0 + 1) * W64 ≤ W62 * W64 :=
                Nat.mul_le_mul_right W64 hhi
              rw [Nat.add_mul, Nat.one_mul, ← b126_w] at hmul; omega
            exact ⟨hnz, by unfold decode; omega⟩
        · intro hc1
          have hne0 : start ≠ 0 := by omega
          simp only [hne0, ↓reduceIte] at hok
          by_cases hbad : evalColW s nStarts start (totalRows - 1) 0 ≠ W62 ∨ evalColW s nStarts start (totalRows - 1) 1 ≠ 0
          · simp [hbad] at hok
          · unfold evalCol
            have h0 : evalColW s nStarts start (totalRows - 1) 0 = W62 := by omega
            have h1 : evalColW s nStarts start (totalRows - 1) 1 = 0 := by omega
            rw [h0, h1, Nat.add_zero, ← b126_w]
      · by_cases hs0 : start = 0
        · simp only [hs0, ↓reduceIte] at hok
          by_cases hbad : (evalColW s nStarts 0 (totalRows - 1) 0 = 0 ∧ evalColW s nStarts 0 (totalRows - 1) 1 = 0) ∨
                          evalColW s nStarts 0 (totalRows - 1) 0 ≥ W62
          · simp [hbad] at hok
          · simp only [hbad, ↓reduceIte] at hok
            exact checkCols_at s nStarts totalRows col (start + 1) maxCols (by omega) hlt (by simpa [hs0] using hok)
        · simp only [hs0, ↓reduceIte] at hok
          by_cases hbad : evalColW s nStarts start (totalRows - 1) 0 ≠ W62 ∨ evalColW s nStarts start (totalRows - 1) 1 ≠ 0
          · simp [hbad] at hok
          · simp only [hbad, ↓reduceIte] at hok
            exact checkCols_at s nStarts totalRows col (start + 1) maxCols (by omega) hlt hok
termination_by maxCols - start
decreasing_by all_goals omega

/-! ## Step 6: Bridge from column-by-column `evalCol` to `Ode.Arithmetic.verify` & `refutes_sound` -/

/-- Run `t` steps of `Arithmetic.derive` from `starts`, returning the full `Array Row` of
    `starts.length + t` rows, each matching `evalCol` on every column `0 .. maxCols - 1`
    and having `coeff.length < maxCols`! -/
private theorem run_steps_match (s : List Nat) (starts : List Row) (steps : List Step) (maxCols : Nat)
    (hidx : ProofIndexOk s 0 starts steps 0)
    (hstart_len : ∀ r ∈ starts, r.coeff.length + 1 ≤ maxCols)
    (hall_nz : ∀ col, col < maxCols → ∀ r, r < starts.length + steps.length → evalCol s starts.length col r ≠ 0) :
    ∀ t (_ht : t ≤ steps.length),
      ∃ rows : Array Row,
        rows.size = starts.length + t ∧
        (∀ r ∈ rows.toList, r.coeff.length + 1 ≤ maxCols) ∧
        (∀ idx, idx < rows.size →
          ∃ row, rows[idx]? = some row ∧
            (0 < maxCols → decode (evalCol s starts.length 0 idx) = row.constant) ∧
            (∀ c, c + 1 < maxCols → decode (evalCol s starts.length (c + 1) idx) = row.coeff.getD c 0)) ∧
        (∀ rest, Ode.Arithmetic.verify starts.toArray (steps.take t ++ rest) = Ode.Arithmetic.verify rows rest) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨starts.toArray, by simp, ?_, ?_, fun rest => by simp⟩
    · intro r hr; exact hstart_len r (by simpa using hr)
    · intro idx hlt
      have hlt' : idx < starts.length := by simpa using hlt
      have ⟨r, hr, _, hdec⟩ := evalCol_start_unfold s starts steps hidx 0 idx hlt'
      refine ⟨r, by simpa using hr, fun _ => by simpa using hdec, ?_⟩
      intro c _
      have ⟨r', hr', _, hdec'⟩ := evalCol_start_unfold s starts steps hidx (c + 1) idx hlt'
      rw [hr] at hr'
      have heq : r = r' := Option.some.inj hr'
      subst heq
      simpa using hdec'
  | succ t ih =>
    intro ht
    have ⟨rows, hsz, hlen, hmatch, hver⟩ := ih (by omega)
    have hr_lt : starts.length + t < starts.length + steps.length := by omega
    have ⟨st, hst, hi, hj, ha, hb, hd, _, _, _, _⟩ :=
      evalCol_step_unfold s starts steps hidx 0 (starts.length + t) (by omega) hr_lt
    have ht_sub : starts.length + t - starts.length = t := by omega
    rw [ht_sub] at hst
    have ⟨pi, hpi, hpi0, hpic⟩ := hmatch st.i (by omega)
    have ⟨pj, hpj, hpj0, hpjc⟩ := hmatch st.j (by omega)
    have hpi_len : pi.coeff.length + 1 ≤ maxCols := hlen pi (Ode.Arithmetic.indexed hpi)
    have hpj_len : pj.coeff.length + 1 ≤ maxCols := hlen pj (Ode.Arithmetic.indexed hpj)
    have hcomb_len : (combine st.a pi st.b pj).coeff.length + 1 ≤ maxCols := by
      have := combine_coeff_length st.a pi st.b pj; omega
    have hcol_match : ∀ col, col < maxCols →
        evalCol s starts.length col (starts.length + t) =
          s126Div (s126Add (s126Mul st.a (evalCol s starts.length col st.i))
                           (s126Mul st.b (evalCol s starts.length col st.j)))
                  st.d (if col = 0 then 1 else 0) := by
      intro col _
      have ⟨st2, hst2, _, _, _, _, _, _, _, _, hev2⟩ :=
        evalCol_step_unfold s starts steps hidx col (starts.length + t) (by omega) hr_lt
      rw [ht_sub, hst] at hst2
      have heq : st = st2 := Option.some.inj hst2
      subst heq; exact hev2
    have hdiv_exact : ∀ c, c < (combine st.a pi st.b pj).coeff.length →
        (st.d : Int) * ((combine st.a pi st.b pj).coeff.getD c 0 / (st.d : Int)) = (combine st.a pi st.b pj).coeff.getD c 0 ∧
        decode (evalCol s starts.length (c + 1) (starts.length + t)) = (combine st.a pi st.b pj).coeff.getD c 0 / (st.d : Int) := by
      intro c hc
      have hc1 : c + 1 < maxCols := by omega
      have hnz := hall_nz (c + 1) hc1 (starts.length + t) hr_lt
      rw [hcol_match (c + 1) hc1] at hnz ⊢
      simp only [show c + 1 ≠ 0 by omega, ↓reduceIte] at hnz ⊢
      have ⟨hsm, _, _, _, hdiv_dec, hdiv_ex⟩ := s126Div_sound hnz
      have ⟨hmi, hmj, _, hadd_dec⟩ := s126Add_sound (Nat.ne_of_gt hsm.1)
      have ⟨_, _, _, _, hmul_i⟩ := s126Mul_sound (Nat.ne_of_gt hmi.1)
      have ⟨_, _, _, _, hmul_j⟩ := s126Mul_sound (Nat.ne_of_gt hmj.1)
      have hcomb_c : (combine st.a pi st.b pj).coeff.getD c 0 =
          decode (s126Add (s126Mul st.a (evalCol s starts.length (c + 1) st.i))
                          (s126Mul st.b (evalCol s starts.length (c + 1) st.j))) := by
        rw [hadd_dec, hmul_i, hmul_j, hpic c hc1, hpjc c hc1]
        exact combine_coeff_getD st.a pi st.b pj c
      rw [hcomb_c]
      exact ⟨hdiv_ex rfl, hdiv_dec⟩
    have hscale_eq : scale st.d (quotient st.d (combine st.a pi st.b pj).coeff) = (combine st.a pi st.b pj).coeff :=
      scale_quotient_eq st.d (combine st.a pi st.b pj).coeff (fun c hc => (hdiv_exact c hc).1)
    let rNew : Row := if (st.d : Int) == 1 then combine st.a pi st.b pj
                      else ⟨quotient st.d (combine st.a pi st.b pj).coeff, (combine st.a pi st.b pj).constant / (st.d : Int)⟩
    have hderive : derive rows st = some rNew := by
      unfold derive
      rw [hpi, hpj]
      have hnz_abd : ¬(st.a = 0 ∨ st.b = 0 ∨ st.d = 0) := by omega
      simp only [hnz_abd, ↓reduceIte]
      unfold divide
      by_cases hd1 : ((st.d : Int) == 1) = true
      · simp [rNew, hd1]
      · simp [rNew, hd1, hscale_eq]
    have hrNew_const : rNew.constant = (combine st.a pi st.b pj).constant / (st.d : Int) := by
      by_cases hd1 : ((st.d : Int) == 1) = true
      · have hd1' : (st.d : Int) = 1 := beq_iff_eq.mp hd1
        simp [rNew, hd1']
      · simp [rNew, hd1]
    have hrNew_coeff : ∀ c, rNew.coeff.getD c 0 = (combine st.a pi st.b pj).coeff.getD c 0 / (st.d : Int) := by
      intro c
      by_cases hd1 : ((st.d : Int) == 1) = true
      · have hd1' : (st.d : Int) = 1 := beq_iff_eq.mp hd1
        simp [rNew, hd1']
      · dsimp only [rNew]
        rw [ite_eq_right_iff.mpr fun h => absurd h hd1]
        exact quotient_getD st.d (combine st.a pi st.b pj).coeff c
    have hrNew_len : rNew.coeff.length + 1 ≤ maxCols := by
      by_cases hd1 : ((st.d : Int) == 1) = true
      · simp [rNew, hd1]; exact hcomb_len
      · simp [rNew, hd1, quotient_length]; exact hcomb_len
    refine ⟨rows.push rNew, by simp [hsz]; omega, ?_, ?_, ?_⟩
    · intro r hr
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hr
      rcases hr with old | rfl
      · exact hlen r old
      · exact hrNew_len
    · intro idx hlt
      simp only [Array.size_push] at hlt
      by_cases hlt' : idx < rows.size
      · have ⟨row, hrow, hc0, hcc⟩ := hmatch idx hlt'
        refine ⟨row, ?_, hc0, hcc⟩
        rw [Array.getElem?_push_lt hlt', ← Array.getElem?_eq_getElem hlt']; exact hrow
      · have hidx_eq : idx = rows.size := by omega
        subst hidx_eq
        refine ⟨rNew, by rw [Array.getElem?_push_size], ?_, ?_⟩
        · intro hmc0
          rw [hsz]
          have hnz0 := hall_nz 0 hmc0 (starts.length + t) hr_lt
          rw [hcol_match 0 hmc0] at hnz0 ⊢
          simp only [↓reduceIte] at hnz0 ⊢
          have ⟨hsm, _, _, _, hdiv_dec, _⟩ := s126Div_sound hnz0
          have ⟨hmi, hmj, _, hadd_dec⟩ := s126Add_sound (Nat.ne_of_gt hsm.1)
          have ⟨_, _, _, _, hmul_i⟩ := s126Mul_sound (Nat.ne_of_gt hmi.1)
          have ⟨_, _, _, _, hmul_j⟩ := s126Mul_sound (Nat.ne_of_gt hmj.1)
          rw [hrNew_const, hdiv_dec, hadd_dec, hmul_i, hmul_j, hpi0 hmc0, hpj0 hmc0]; rfl
        · intro c hc1
          rw [hsz]
          by_cases hclt : c < (combine st.a pi st.b pj).coeff.length
          · rw [hrNew_coeff c]; exact (hdiv_exact c hclt).2
          · have hnz := hall_nz (c + 1) hc1 (starts.length + t) hr_lt
            rw [hcol_match (c + 1) hc1] at hnz ⊢
            simp only [show c + 1 ≠ 0 by omega, ↓reduceIte] at hnz ⊢
            have ⟨hsm, _, _, _, hdiv_dec, _⟩ := s126Div_sound hnz
            have ⟨hmi, hmj, _, hadd_dec⟩ := s126Add_sound (Nat.ne_of_gt hsm.1)
            have ⟨_, _, _, _, hmul_i⟩ := s126Mul_sound (Nat.ne_of_gt hmi.1)
            have ⟨_, _, _, _, hmul_j⟩ := s126Mul_sound (Nat.ne_of_gt hmj.1)
            rw [hrNew_coeff c, hdiv_dec, hadd_dec, hmul_i, hmul_j, hpic c hc1, hpjc c hc1, combine_coeff_getD]
    · intro rest
      have htake : steps.take (t + 1) = steps.take t ++ [st] := by
        rw [List.take_add_one, hst]; simp
      rw [htake, List.append_assoc, List.singleton_append, hver (st :: rest)]
      change (match derive rows st with | some r => Ode.Arithmetic.verify (rows.push r) rest | none => false) = _
      rw [hderive]

/-- **Main mathematical soundness theorem**:
    Whenever `refutesBytes g s = 1`, `g` decodes to premise rows `gs`, `s` decodes to a
    valid `r+ s* q` refutation `(starts, steps)`, `Ode.Arithmetic.refutes gs starts steps = true`,
    and **therefore (by `Ode.Arithmetic.refutes_sound`) no integer assignment satisfies all rows of `gs`**. -/
private theorem givenValid_zero_or_one (g : List Nat) (p : Nat) :
    givenValid g p = 0 ∨ givenValid g p = 1 := by
  rw [givenValid]
  by_cases hp : p ≥ g.length
  · rw [ite_eq_left_iff.mpr fun h => absurd hp h]; exact Or.inr rfl
  · rw [ite_eq_right_iff.mpr fun h => absurd h hp]
    by_cases hbd : lineNext g p ≤ p ∨ lineNext g p > g.length ∨ lineCend g p < p ∨ lineCend g p > lineNext g p
    · rw [ite_eq_left_iff.mpr fun h => absurd hbd h]; exact Or.inl rfl
    · rw [ite_eq_right_iff.mpr fun h => absurd h hbd]
      by_cases ha : lineAsciiOk g p (lineCend g p) = 0
      · rw [ite_eq_left_iff.mpr fun h => absurd ha h]; exact Or.inl rfl
      · rw [ite_eq_right_iff.mpr fun h => absurd h ha]
        by_cases hbl : skipSp g p (lineCend g p) ≥ lineCend g p
        · rw [ite_eq_left_iff.mpr fun h => absurd hbl h]; exact givenValid_zero_or_one g (lineNext g p)
        · rw [ite_eq_right_iff.mpr fun h => absurd h hbl]
          by_cases hr : rLineCols g p (lineCend g p) = 0
          · rw [ite_eq_left_iff.mpr fun h => absurd hr h]; exact Or.inl rfl
          · rw [ite_eq_right_iff.mpr fun h => absurd h hr]; exact givenValid_zero_or_one g (lineNext g p)
termination_by g.length - p
decreasing_by all_goals omega

private theorem proofScan_zero_or_one (g s : List Nat) (p ph ns nt mc : Nat) :
    proofScan g s p ph ns nt mc 0 = 0 ∨ proofScan g s p ph ns nt mc 0 = 1 := by
  rw [proofScan]
  by_cases hp : p ≥ s.length
  · rw [ite_eq_left_iff.mpr fun h => absurd hp h]
    by_cases hfin : ph = 2 ∧ ns ≥ 1 ∧ ns + nt ≤ 256
    · rw [ite_eq_left_iff.mpr fun h => absurd hfin h]; exact Or.inr rfl
    · rw [ite_eq_right_iff.mpr fun h => absurd h hfin]; exact Or.inl rfl
  · rw [ite_eq_right_iff.mpr fun h => absurd h hp]
    by_cases hbd : lineNext s p ≤ p ∨ lineNext s p > s.length ∨ lineCend s p < p ∨ lineCend s p > lineNext s p
    · rw [ite_eq_left_iff.mpr fun h => absurd hbd h]; exact Or.inl rfl
    · rw [ite_eq_right_iff.mpr fun h => absurd h hbd]
      by_cases ha : lineAsciiOk s p (lineCend s p) = 0
      · rw [ite_eq_left_iff.mpr fun h => absurd ha h]; exact Or.inl rfl
      · rw [ite_eq_right_iff.mpr fun h => absurd h ha]
        by_cases hbl : skipSp s p (lineCend s p) < p ∨ skipSp s p (lineCend s p) ≥ lineCend s p
        · rw [ite_eq_left_iff.mpr fun h => absurd hbl h]; exact proofScan_zero_or_one g s (lineNext s p) ph ns nt mc
        · rw [ite_eq_right_iff.mpr fun h => absurd h hbl]
          by_cases hph2 : ph = 2
          · rw [ite_eq_left_iff.mpr fun h => absurd hph2 h]; exact Or.inl rfl
          · rw [ite_eq_right_iff.mpr fun h => absurd h hph2]
            by_cases hte : tokEnd s (skipSp s p (lineCend s p)) (lineCend s p) ≠ skipSp s p (lineCend s p) + 1
            · rw [ite_eq_left_iff.mpr fun h => absurd hte h]; exact Or.inl rfl
            · rw [ite_eq_right_iff.mpr fun h => absurd h hte]
              by_cases hr : byteAt s (skipSp s p (lineCend s p)) = 114
              · rw [ite_eq_left_iff.mpr fun h => absurd hr h]
                by_cases hpr : ph ≠ 0 ∨ ns + nt ≥ 256
                · rw [ite_eq_left_iff.mpr fun h => absurd hpr h]; exact Or.inl rfl
                · rw [ite_eq_right_iff.mpr fun h => absurd h hpr]
                  by_cases hc : rLineCols s p (lineCend s p) = 0
                  · rw [ite_eq_left_iff.mpr fun h => absurd hc h]; exact Or.inl rfl
                  · rw [ite_eq_right_iff.mpr fun h => absurd h hc]
                    by_cases hg : rowInGiven g 0 s p (lineCend s p) = 0
                    · rw [ite_eq_left_iff.mpr fun h => absurd hg h]; exact Or.inl rfl
                    · rw [ite_eq_right_iff.mpr fun h => absurd h hg]
                      exact proofScan_zero_or_one g s (lineNext s p) 0 (ns + 1) nt _
              · rw [ite_eq_right_iff.mpr fun h => absurd h hr]
                by_cases hs : byteAt s (skipSp s p (lineCend s p)) = 115
                · rw [ite_eq_left_iff.mpr fun h => absurd hs h]
                  by_cases hps : ns = 0 ∨ ns + nt ≥ 256
                  · rw [ite_eq_left_iff.mpr fun h => absurd hps h]; exact Or.inl rfl
                  · rw [ite_eq_right_iff.mpr fun h => absurd h hps]
                    by_cases hsv : sLineValid s p (lineCend s p) (ns + nt) = 0
                    · rw [ite_eq_left_iff.mpr fun h => absurd hsv h]; exact Or.inl rfl
                    · rw [ite_eq_right_iff.mpr fun h => absurd h hsv]
                      exact proofScan_zero_or_one g s (lineNext s p) 1 ns (nt + 1) mc
                · rw [ite_eq_right_iff.mpr fun h => absurd h hs]
                  by_cases hq : byteAt s (skipSp s p (lineCend s p)) = 113
                  · rw [ite_eq_left_iff.mpr fun h => absurd hq h]
                    by_cases hpq : ns = 0 ∨ qLineValid s p (lineCend s p) = 0
                    · rw [ite_eq_left_iff.mpr fun h => absurd hpq h]; exact Or.inl rfl
                    · rw [ite_eq_right_iff.mpr fun h => absurd h hpq]
                      exact proofScan_zero_or_one g s (lineNext s p) 2 ns nt mc
                  · rw [ite_eq_right_iff.mpr fun h => absurd h hq]; exact Or.inl rfl
termination_by s.length - p
decreasing_by all_goals omega

private theorem parseProofLines_nonempty :
    ∀ lines ph sa st s1 t1, parseProofLines ph sa st lines = some (s1, t1) → s1 ≠ []
  | [], ph, sa, st, s1, t1, h => by
    unfold parseProofLines at h; split at h
    · rename_i h'; injection h with hpair; injection hpair with hs1 _
      intro hnil; rw [← hs1] at hnil
      cases sa with | nil => simp at h' | cons _ _ => simp at hnil
    · contradiction
  | [] :: ls, ph, sa, st, s1, t1, h => parseProofLines_nonempty ls ph sa st s1 t1 h
  | (w :: ws) :: ls, ph, sa, st, s1, t1, h => by
    unfold parseProofLines at h; split at h
    · contradiction
    · split at h
      · split at h
        · contradiction
        · cases hpw : parseRowWords (w :: ws) with
          | none => rw [hpw] at h; contradiction
          | some r => rw [hpw] at h; exact parseProofLines_nonempty ls _ _ _ s1 t1 h
      · split at h
        · contradiction
        · cases hpw : parseStepWords (w :: ws) with
          | none => rw [hpw] at h; contradiction
          | some r => rw [hpw] at h; exact parseProofLines_nonempty ls _ _ _ s1 t1 h
      · split at h
        · contradiction
        · exact parseProofLines_nonempty ls _ _ _ s1 t1 h
      · contradiction

theorem refutesBytes_sound {g s : List Nat} (hok : refutesBytes g s = 1) :
    ∃ gs starts steps,
      parseGiven g = some gs ∧
      parseProof s = some (starts, steps) ∧
      Ode.Arithmetic.refutes gs starts steps = true ∧
      ∀ v : Nat → Int, ¬ ∀ r ∈ gs, r.holds v := by
  unfold refutesBytes at hok
  by_cases hgv : givenValid g 0 = 0
  · simp [hgv] at hok
  · simp only [hgv, ↓reduceIte] at hok
    have hgv1 : givenValid g 0 = 1 := by
      rcases givenValid_zero_or_one g 0 with h0 | h1
      · exact absurd h0 hgv
      · exact h1
    have ⟨gLines, gs, hgSp, hgPg⟩ := givenValid_sound g 0 hgv1
    by_cases hps : proofScan g s 0 0 0 0 0 0 = 0
    · simp [hps] at hok
    · simp only [hps, ↓reduceIte] at hok
      have hps1 : proofScan g s 0 0 0 0 0 0 = 1 := by
        rcases proofScan_zero_or_one g s 0 0 0 0 0 with h0 | h1
        · exact absurd h0 hps
        · exact h1
      have ⟨starts, steps, hpProof, hns, hnt, hall, hmc_le, hidx⟩ := proofScan_sound hgSp hgPg hps1
      by_cases hcap : proofScan g s 0 0 0 0 0 1 > 256 ∨ proofScan g s 0 0 0 0 0 2 > 256 ∨
                      proofScan g s 0 0 0 0 0 1 + proofScan g s 0 0 0 0 0 2 > 256 ∨ proofScan g s 0 0 0 0 0 3 > 1048576
      · rw [ite_eq_left_iff.mpr fun h => absurd hcap h] at hok; contradiction
      · rw [ite_eq_right_iff.mpr fun h => absurd h hcap] at hok
        let mc := proofScan g s 0 0 0 0 0 3
        rw [← hns, ← hnt] at hok
        have hstarts_ne : 0 < starts.length := by
          cases hst : starts with
          | nil =>
            exfalso
            unfold parseProof at hpProof
            cases hsl : splitLinesBytes s 0 with
            | none => rw [hsl] at hpProof; simp at hpProof
            | some ls =>
              rw [hsl, Option.bind_some] at hpProof
              exact parseProofLines_nonempty ls 0 [] [] starts steps hpProof hst
          | cons _ _ => simp
        have hmc_pos : 0 < mc := by
          cases hst : starts with
          | nil => simp [hst] at hstarts_ne
          | cons r0 _ =>
            have := hmc_le r0 (by rw [hst]; exact List.mem_cons_self ..)
            omega
        have hall_nz : ∀ col, col < mc → ∀ r, r < starts.length + steps.length →
            evalCol s starts.length col r ≠ 0 := by
          intro col hcol
          have ⟨htot, hsk, hc0, hc1⟩ := checkCols_at s starts.length (starts.length + steps.length) col 0 mc (Nat.zero_le _) hcol hok
          have hlast_nz : evalCol s starts.length col (starts.length + steps.length - 1) ≠ 0 := by
            cases col with
            | zero => exact (hc0 rfl).1
            | succ col' => rw [hc1 (by omega)]; decide
          exact evalCol_all_nonzero s starts steps hidx col htot hsk hlast_nz
        have ⟨rows, hsz, hlen, hmatch, hver⟩ :=
          run_steps_match s starts steps mc hidx hmc_le hall_nz steps.length (Nat.le_refl _)
        have hlast_idx : rows.size - 1 < rows.size := by omega
        have ⟨rLast, hrLast, hlast0, hlastc⟩ := hmatch (rows.size - 1) hlast_idx
        have hlast_len : rLast.coeff.length + 1 ≤ mc := hlen rLast (Ode.Arithmetic.indexed hrLast)
        have ⟨_, _, hc0_last, _⟩ := checkCols_at s starts.length (starts.length + steps.length) 0 0 mc (Nat.zero_le _) hmc_pos hok
        have hconst_neg : rLast.constant < 0 := by
          have := (hc0_last rfl).2
          rw [← hlast0 hmc_pos, hsz]; exact this
        have hcoeff_zero : allZero rLast.coeff = true := by
          apply allZero_of_getD
          intro c hc
          have hc1 : c + 1 < mc := by omega
          have ⟨_, _, _, hc1_last⟩ := checkCols_at s starts.length (starts.length + steps.length) (c + 1) 0 mc (Nat.zero_le _) hc1 hok
          rw [← hlastc c hc1, hsz, hc1_last (by omega)]
          unfold decode; omega
        have href : Ode.Arithmetic.refutes gs starts steps = true := by
          unfold Ode.Arithmetic.refutes
          rw [hall, Bool.true_and]
          have htake_all : steps.take steps.length ++ [] = steps := by simp
          rw [← htake_all, hver []]
          unfold Ode.Arithmetic.verify
          rw [hrLast]
          dsimp only
          rw [hcoeff_zero, decide_eq_true hconst_neg]; rfl
        refine ⟨gs, starts, steps, ?_, hpProof, href, Ode.Arithmetic.refutes_sound gs starts steps href⟩
        unfold parseGiven; rw [hgSp, Option.bind_some]; exact hgPg

end RefuteMath
