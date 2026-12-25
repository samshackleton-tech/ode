import RefuteModel

/-!
# Row, equality, step, and `q` line decoding soundness
-/

namespace RefuteMath
open Ode.Arithmetic

attribute [-simp] List.getD_eq_getElem?_getD

theorem wordsBytes_nil_of_ge {s : List Nat} {p cend : Nat}
    (h : skipSp s p cend < p ∨ skipSp s p cend ≥ cend ∨ skipSp s p cend ≥ s.length) :
    wordsBytes s p cend = [] := by
  rw [wordsBytes]
  have hneg : ¬(p ≤ skipSp s p cend ∧ skipSp s p cend < cend ∧ skipSp s p cend < s.length) := by omega
  simp only [hneg, ↓reduceDIte, ↓reduceIte]

theorem wordsBytes_cons {s : List Nat} {p cend : Nat}
    (hq : p ≤ skipSp s p cend ∧ skipSp s p cend < cend ∧ skipSp s p cend < s.length)
    (hte : skipSp s p cend < tokEnd s (skipSp s p cend) cend ∧ tokEnd s (skipSp s p cend) cend ≤ cend) :
    wordsBytes s p cend =
      ((s.drop (skipSp s p cend)).take (tokEnd s (skipSp s p cend) cend - skipSp s p cend)) ::
        wordsBytes s (tokEnd s (skipSp s p cend) cend) cend := by
  rw [wordsBytes]
  simp only [hq, and_self, ↓reduceDIte, ↓reduceIte, hte]

theorem wordsBytes_empty_iff {s : List Nat} {p cend : Nat} (hp : p ≤ cend) (he : cend ≤ s.length) :
    wordsBytes s p cend = [] ↔ skipSp s p cend ≥ cend := by
  have ⟨hq1, hq2⟩ := skipSp_bounds s p cend hp he
  constructor
  · intro hw
    apply Decidable.byContradiction; intro hlt
    have hq_ok : p ≤ skipSp s p cend ∧ skipSp s p cend < cend ∧ skipSp s p cend < s.length := by omega
    have hne := skipSp_ne_space s p cend he (by omega)
    have hgt := tokEnd_gt s (skipSp s p cend) cend (by omega) he hne
    have hle := (tokEnd_bounds s (skipSp s p cend) cend (by omega) he).2
    rw [wordsBytes_cons hq_ok ⟨hgt, hle⟩] at hw
    contradiction
  · intro hge
    exact wordsBytes_nil_of_ge (Or.inr (Or.inl hge))

theorem single_byte_tok {s : List Nat} {q : Nat} (hq : q < s.length) :
    (s.drop q).take ((q + 1) - q) = [byteAt s q] := by
  rw [Nat.add_sub_cancel_left, List.drop_eq_getElem_cons hq, List.take_succ_cons, List.take_zero, byteAt_eq_getElem s q hq]

private theorem rFieldsCount_decode (s : List Nat) (p cend seen lastZero : Nat)
    (he : cend ≤ s.length)
    (hne : rFieldsCount s p cend seen lastZero ≠ 0) :
    ∃ vals : List Int,
      (wordsBytes s p cend).mapM readIntBytes = some vals ∧
      rFieldsCount s p cend seen lastZero = seen + vals.length ∧
      (vals = [] → seen ≠ 0 ∧ ¬(seen ≥ 2 ∧ lastZero = 1)) ∧
      (seen + vals.length ≥ 2 → vals ≠ [] → vals.getLast? ≠ some 0) ∧
      (∀ col, (col < vals.length → rFieldScan s p cend col ≠ 0 ∧
                 decode (rFieldScan s p cend col) = vals.getD col 0) ∧
              (col ≥ vals.length → rFieldScan s p cend col = B126)) := by
  rw [rFieldsCount] at hne
  by_cases hq : skipSp s p cend < p ∨ skipSp s p cend ≥ cend ∨ skipSp s p cend ≥ s.length
  · simp only [hq, ↓reduceDIte, ↓reduceIte] at hne
    refine ⟨[], ?_, ?_, ?_, ?_, ?_⟩
    · rw [wordsBytes_nil_of_ge hq]; rfl
    · rw [List.length_nil, Nat.add_zero, rFieldsCount]
      simp only [hq, ↓reduceDIte, ↓reduceIte]
      by_cases h0 : seen = 0
      · simp [h0] at hne
      · by_cases h2 : seen ≥ 2 ∧ lastZero = 1
        · simp [h0, h2] at hne
        · simp [h0, h2]
    · intro _
      by_cases h0 : seen = 0
      · simp [h0] at hne
      · by_cases h2 : seen ≥ 2 ∧ lastZero = 1
        · simp [h0, h2] at hne
        · exact ⟨h0, h2⟩
    · intro _ h; exact absurd rfl h
    · intro col
      refine ⟨fun h => by simp at h, fun _ => ?_⟩
      rw [rFieldScan]; simp only [hq, ↓reduceDIte, ↓reduceIte]
  · simp only [hq, ↓reduceDIte, ↓reduceIte] at hne
    have hq_ok : p ≤ skipSp s p cend ∧ skipSp s p cend < cend ∧ skipSp s p cend < s.length := by omega
    by_cases hte : tokEnd s (skipSp s p cend) cend ≤ skipSp s p cend ∨ tokEnd s (skipSp s p cend) cend > cend
    · simp [hte] at hne
    · simp only [hte, ↓reduceDIte, ↓reduceIte] at hne
      have hte_ok : skipSp s p cend < tokEnd s (skipSp s p cend) cend ∧ tokEnd s (skipSp s p cend) cend ≤ cend := by omega
      by_cases hv : parseS126 s (skipSp s p cend) (tokEnd s (skipSp s p cend) cend) = 0
      · simp [hv] at hne
      · simp only [hv, ↓reduceIte] at hne
        have ⟨_, _, _, htok⟩ := parseS126_sound hv
        have ⟨tail, hmap, hcnt, hnil, hlast, hcol⟩ :=
          rFieldsCount_decode s (tokEnd s (skipSp s p cend) cend) cend (seen + 1)
            (if parseS126 s (skipSp s p cend) (tokEnd s (skipSp s p cend) cend) = B126 then 1 else 0)
            he hne
        refine ⟨decode (parseS126 s (skipSp s p cend) (tokEnd s (skipSp s p cend) cend)) :: tail,
                ?_, ?_, ?_, ?_, ?_⟩
        · rw [wordsBytes_cons hq_ok hte_ok, List.mapM_cons, htok, hmap]; rfl
        · rw [rFieldsCount]; simp only [hq, hte, hv, ↓reduceDIte, ↓reduceIte]
          rw [hcnt, List.length_cons]; omega
        · intro h; injection h
        · intro hge2 _
          cases tail with
          | nil =>
            have h0 := hnil rfl
            simp only [List.getLast?_singleton]
            intro hdec_eq
            have hdec0 : decode (parseS126 s (skipSp s p cend) (tokEnd s (skipSp s p cend) cend)) = 0 :=
              Option.some.inj hdec_eq
            have hcode : parseS126 s (skipSp s p cend) (tokEnd s (skipSp s p cend) cend) = B126 := by
              unfold decode at hdec0; omega
            have hge2' : seen + 1 ≥ 2 := by
              simp only [List.length_cons, List.length_nil] at hge2; omega
            have hlz : (if parseS126 s (skipSp s p cend) (tokEnd s (skipSp s p cend) cend) = B126 then 1 else 0) = 1 := by
              simp [hcode]
            exact h0.2 ⟨hge2', hlz⟩
          | cons t ts =>
            have hge2' : (seen + 1) + (t :: ts).length ≥ 2 := by simp at hge2 ⊢; omega
            simpa [List.getLast?_cons_cons] using hlast hge2' (by simp)
        · intro col
          cases col with
          | zero =>
            refine ⟨fun _ => ?_, fun h => by simp at h⟩
            rw [rFieldScan]; simp only [hq, hte, ↓reduceDIte, ↓reduceIte]
            exact ⟨hv, rfl⟩
          | succ col' =>
            have hscan : rFieldScan s p cend (col' + 1) = rFieldScan s (tokEnd s (skipSp s p cend) cend) cend col' := by
              rw [rFieldScan]; simp only [hq, hte, ↓reduceDIte, show col' + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
            rw [hscan]
            simpa [List.length_cons, List.getD_cons_succ] using hcol col'
termination_by cend - p
decreasing_by omega

theorem rLineCols_sound {s : List Nat} {p cend : Nat} (_hp : p ≤ cend) (he : cend ≤ s.length)
    (hne : rLineCols s p cend ≠ 0) :
    ∃ r : Row,
      parseRowWords (wordsBytes s p cend) = some r ∧
      rLineCols s p cend = r.coeff.length + 1 ∧
      (rLineCol s p cend 0 ≠ 0 ∧ decode (rLineCol s p cend 0) = r.constant) ∧
      (∀ k, (k < r.coeff.length → rLineCol s p cend (k + 1) ≠ 0 ∧
               decode (rLineCol s p cend (k + 1)) = r.coeff.getD k 0) ∧
            (k ≥ r.coeff.length → rLineCol s p cend (k + 1) = B126)) := by
  unfold rLineCols at hne
  dsimp only at hne
  by_cases hq : skipSp s p cend < p ∨ skipSp s p cend ≥ cend ∨ skipSp s p cend ≥ s.length
  · simp [hq] at hne
  · simp only [hq, ↓reduceIte] at hne
    have hq_ok : p ≤ skipSp s p cend ∧ skipSp s p cend < cend ∧ skipSp s p cend < s.length := by omega
    by_cases htag : tokEnd s (skipSp s p cend) cend = skipSp s p cend + 1 ∧ byteAt s (skipSp s p cend) = 114
    · have hne' : rFieldsCount s (tokEnd s (skipSp s p cend) cend) cend 0 0 ≠ 0 := by
        simpa only [htag, and_self, ↓reduceIte] using hne
      have hte_ok : skipSp s p cend < tokEnd s (skipSp s p cend) cend ∧ tokEnd s (skipSp s p cend) cend ≤ cend := by omega
      have ⟨vals, hmap, hcnt, hnil, hlast, hcol⟩ :=
        rFieldsCount_decode s (tokEnd s (skipSp s p cend) cend) cend 0 0 he hne'
      cases vals with
      | nil => exact absurd rfl (hnil rfl).1
      | cons k cs =>
        have hws : wordsBytes s p cend = [114] :: wordsBytes s (tokEnd s (skipSp s p cend) cend) cend := by
          rw [wordsBytes_cons hq_ok hte_ok, htag.1, single_byte_tok hq_ok.2.2, htag.2]
        cases hwb : wordsBytes s (tokEnd s (skipSp s p cend) cend) cend with
        | nil => rw [hwb] at hmap; simp at hmap
        | cons wk wcs =>
          rw [hwb, List.mapM_cons] at hmap
          cases hk : readIntBytes wk with
          | none => rw [hk] at hmap; simp at hmap
          | some kv =>
            cases hcs : wcs.mapM readIntBytes with
            | none => rw [hk, hcs] at hmap; simp at hmap
            | some xs =>
              rw [hk, hcs] at hmap
              change some (kv :: xs) = some (k :: cs) at hmap
              injection hmap with hcons
              injection hcons with hkv hxs
              subst hkv; subst hxs
              have hnotz : (xs.getLast? == some 0) = false := by
                cases xs with
                | nil => rfl
                | cons x xs' =>
                  have hl := hlast (by simp) (by simp)
                  simp only [List.getLast?_cons_cons] at hl
                  rw [beq_eq_false_iff_ne]; exact hl
              refine ⟨⟨xs, kv⟩, ?_, ?_, ?_, ?_⟩
              · rw [hws, hwb, parseRowWords, hk, hcs]; simp [hnotz]
              · unfold rLineCols
                have hif1 : (if skipSp s p cend < p ∨ skipSp s p cend ≥ cend ∨ skipSp s p cend ≥ s.length then 0 else if tokEnd s (skipSp s p cend) cend = skipSp s p cend + 1 ∧ byteAt s (skipSp s p cend) = 114 then rFieldsCount s (tokEnd s (skipSp s p cend) cend) cend 0 0 else 0) = rFieldsCount s (tokEnd s (skipSp s p cend) cend) cend 0 0 := by
                  simp only [hq, htag, and_self, ↓reduceIte]
                change _ = xs.length + 1
                rw [hif1, hcnt]; simp only [List.length_cons]; omega
              · have h0 := (hcol 0).1 (by simp)
                unfold rLineCol
                have hif2 : (if skipSp s p cend < p ∨ skipSp s p cend ≥ cend ∨ skipSp s p cend ≥ s.length then 0 else if tokEnd s (skipSp s p cend) cend = skipSp s p cend + 1 ∧ byteAt s (skipSp s p cend) = 114 then rFieldScan s (tokEnd s (skipSp s p cend) cend) cend 0 else 0) = rFieldScan s (tokEnd s (skipSp s p cend) cend) cend 0 := by
                  simp only [hq, htag, and_self, ↓reduceIte]
                rw [hif2]; simpa [List.getD_eq_getElem?_getD] using h0
              · intro j
                have hj := hcol (j + 1)
                unfold rLineCol
                have hif2 : (if skipSp s p cend < p ∨ skipSp s p cend ≥ cend ∨ skipSp s p cend ≥ s.length then 0 else if tokEnd s (skipSp s p cend) cend = skipSp s p cend + 1 ∧ byteAt s (skipSp s p cend) = 114 then rFieldScan s (tokEnd s (skipSp s p cend) cend) cend (j + 1) else 0) = rFieldScan s (tokEnd s (skipSp s p cend) cend) cend (j + 1) := by
                  simp only [hq, htag, and_self, ↓reduceIte]
                rw [hif2]; simpa [List.length_cons, List.getD_cons_succ] using hj
    · simp [htag] at hne

private theorem rFieldsEq_sound (s1 : List Nat) (p1 e1 : Nat) (s2 : List Nat) (p2 e2 : Nat)
    (he1 : e1 ≤ s1.length) (he2 : e2 ≤ s2.length)
    (heq : rFieldsEq s1 p1 e1 s2 p2 e2 = 1) :
    ∃ vals : List Int,
      (wordsBytes s1 p1 e1).mapM readIntBytes = some vals ∧
      (wordsBytes s2 p2 e2).mapM readIntBytes = some vals := by
  rw [rFieldsEq] at heq
  by_cases h1 : skipSp s1 p1 e1 < p1 ∨ skipSp s1 p1 e1 ≥ e1 ∨ skipSp s1 p1 e1 ≥ s1.length
  · simp only [h1, ↓reduceDIte, ↓reduceIte] at heq
    by_cases h2 : skipSp s2 p2 e2 < p2 ∨ skipSp s2 p2 e2 ≥ e2 ∨ skipSp s2 p2 e2 ≥ s2.length
    · refine ⟨[], ?_, ?_⟩
      · rw [wordsBytes_nil_of_ge h1]; rfl
      · rw [wordsBytes_nil_of_ge h2]; rfl
    · simp [h2] at heq
  · simp only [h1, ↓reduceDIte, ↓reduceIte] at heq
    by_cases h2 : skipSp s2 p2 e2 < p2 ∨ skipSp s2 p2 e2 ≥ e2 ∨ skipSp s2 p2 e2 ≥ s2.length
    · simp [h2] at heq
    · simp only [h2, ↓reduceIte] at heq
      have hq1 : p1 ≤ skipSp s1 p1 e1 ∧ skipSp s1 p1 e1 < e1 ∧ skipSp s1 p1 e1 < s1.length := by omega
      have hq2 : p2 ≤ skipSp s2 p2 e2 ∧ skipSp s2 p2 e2 < e2 ∧ skipSp s2 p2 e2 < s2.length := by omega
      by_cases ht : tokEnd s1 (skipSp s1 p1 e1) e1 ≤ skipSp s1 p1 e1 ∨ tokEnd s1 (skipSp s1 p1 e1) e1 > e1 ∨
                    tokEnd s2 (skipSp s2 p2 e2) e2 ≤ skipSp s2 p2 e2 ∨ tokEnd s2 (skipSp s2 p2 e2) e2 > e2
      · simp [ht] at heq
      · simp only [ht, ↓reduceDIte, ↓reduceIte] at heq
        have ht1 : skipSp s1 p1 e1 < tokEnd s1 (skipSp s1 p1 e1) e1 ∧ tokEnd s1 (skipSp s1 p1 e1) e1 ≤ e1 := by omega
        have ht2 : skipSp s2 p2 e2 < tokEnd s2 (skipSp s2 p2 e2) e2 ∧ tokEnd s2 (skipSp s2 p2 e2) e2 ≤ e2 := by omega
        by_cases hv : parseS126 s1 (skipSp s1 p1 e1) (tokEnd s1 (skipSp s1 p1 e1) e1) = 0 ∨
                      parseS126 s1 (skipSp s1 p1 e1) (tokEnd s1 (skipSp s1 p1 e1) e1) ≠
                      parseS126 s2 (skipSp s2 p2 e2) (tokEnd s2 (skipSp s2 p2 e2) e2)
        · simp [hv] at heq
        · simp only [hv, ↓reduceIte] at heq
          have hv1 : parseS126 s1 (skipSp s1 p1 e1) (tokEnd s1 (skipSp s1 p1 e1) e1) ≠ 0 := by omega
          have hsame : parseS126 s1 (skipSp s1 p1 e1) (tokEnd s1 (skipSp s1 p1 e1) e1) =
                       parseS126 s2 (skipSp s2 p2 e2) (tokEnd s2 (skipSp s2 p2 e2) e2) := by omega
          have ⟨_, _, _, hr1⟩ := parseS126_sound hv1
          have ⟨_, _, _, hr2⟩ := parseS126_sound (hsame ▸ hv1)
          have ⟨tail, hm1, hm2⟩ :=
            rFieldsEq_sound s1 (tokEnd s1 (skipSp s1 p1 e1) e1) e1 s2 (tokEnd s2 (skipSp s2 p2 e2) e2) e2
              he1 he2 heq
          refine ⟨decode (parseS126 s1 (skipSp s1 p1 e1) (tokEnd s1 (skipSp s1 p1 e1) e1)) :: tail, ?_, ?_⟩
          · rw [wordsBytes_cons hq1 ht1, List.mapM_cons, hr1, hm1]; rfl
          · rw [wordsBytes_cons hq2 ht2, List.mapM_cons, hr2, ← hsame, hm2]; rfl
termination_by e1 - p1
decreasing_by omega

theorem rLinesEq_sound {s1 : List Nat} {p1 e1 : Nat} {s2 : List Nat} {p2 e2 : Nat}
    {r1 r2 : Row}
    (_hp1 : p1 ≤ e1) (he1 : e1 ≤ s1.length) (_hp2 : p2 ≤ e2) (he2 : e2 ≤ s2.length)
    (heq : rLinesEq s1 p1 e1 s2 p2 e2 = 1)
    (hr1 : parseRowWords (wordsBytes s1 p1 e1) = some r1)
    (hr2 : parseRowWords (wordsBytes s2 p2 e2) = some r2) : r1 = r2 := by
  unfold rLinesEq at heq
  dsimp only at heq
  by_cases hq : skipSp s1 p1 e1 < p1 ∨ skipSp s1 p1 e1 ≥ e1 ∨ skipSp s1 p1 e1 ≥ s1.length ∨
                skipSp s2 p2 e2 < p2 ∨ skipSp s2 p2 e2 ≥ e2 ∨ skipSp s2 p2 e2 ≥ s2.length
  · simp [hq] at heq
  · simp only [hq, ↓reduceIte] at heq
    have hq1 : p1 ≤ skipSp s1 p1 e1 ∧ skipSp s1 p1 e1 < e1 ∧ skipSp s1 p1 e1 < s1.length := by omega
    have hq2 : p2 ≤ skipSp s2 p2 e2 ∧ skipSp s2 p2 e2 < e2 ∧ skipSp s2 p2 e2 < s2.length := by omega
    by_cases htag : tokEnd s1 (skipSp s1 p1 e1) e1 = skipSp s1 p1 e1 + 1 ∧ byteAt s1 (skipSp s1 p1 e1) = 114 ∧
                    tokEnd s2 (skipSp s2 p2 e2) e2 = skipSp s2 p2 e2 + 1 ∧ byteAt s2 (skipSp s2 p2 e2) = 114
    · have heq' : rFieldsEq s1 (tokEnd s1 (skipSp s1 p1 e1) e1) e1 s2 (tokEnd s2 (skipSp s2 p2 e2) e2) e2 = 1 := by
        have hif : (if tokEnd s1 (skipSp s1 p1 e1) e1 = skipSp s1 p1 e1 + 1 ∧ byteAt s1 (skipSp s1 p1 e1) = 114 ∧
                       tokEnd s2 (skipSp s2 p2 e2) e2 = skipSp s2 p2 e2 + 1 ∧ byteAt s2 (skipSp s2 p2 e2) = 114
                    then rFieldsEq s1 (tokEnd s1 (skipSp s1 p1 e1) e1) e1 s2 (tokEnd s2 (skipSp s2 p2 e2) e2) e2 else 0) =
                   rFieldsEq s1 (tokEnd s1 (skipSp s1 p1 e1) e1) e1 s2 (tokEnd s2 (skipSp s2 p2 e2) e2) e2 :=
          ite_eq_left_iff.mpr fun h => absurd htag h
        rw [hif] at heq; exact heq
      have ht1 : skipSp s1 p1 e1 < tokEnd s1 (skipSp s1 p1 e1) e1 ∧ tokEnd s1 (skipSp s1 p1 e1) e1 ≤ e1 := by omega
      have ht2 : skipSp s2 p2 e2 < tokEnd s2 (skipSp s2 p2 e2) e2 ∧ tokEnd s2 (skipSp s2 p2 e2) e2 ≤ e2 := by omega
      have ⟨vals, hm1, hm2⟩ :=
        rFieldsEq_sound s1 (tokEnd s1 (skipSp s1 p1 e1) e1) e1 s2 (tokEnd s2 (skipSp s2 p2 e2) e2) e2
          he1 he2 heq'
      have hw1 : wordsBytes s1 p1 e1 = [114] :: wordsBytes s1 (tokEnd s1 (skipSp s1 p1 e1) e1) e1 := by
        rw [wordsBytes_cons hq1 ht1, htag.1, single_byte_tok hq1.2.2, htag.2.1]
      have hw2 : wordsBytes s2 p2 e2 = [114] :: wordsBytes s2 (tokEnd s2 (skipSp s2 p2 e2) e2) e2 := by
        rw [wordsBytes_cons hq2 ht2, htag.2.2.1, single_byte_tok hq2.2.2, htag.2.2.2]
      rw [hw1] at hr1; rw [hw2] at hr2
      have hextract : ∀ {w : List (List Nat)} {r : Row},
          w.mapM readIntBytes = some vals → parseRowWords ([114] :: w) = some r → vals = r.constant :: r.coeff := by
        intro w r hm hp
        cases w with
        | nil => simp [parseRowWords] at hp
        | cons wk wcs =>
          rw [List.mapM_cons] at hm
          rw [parseRowWords] at hp
          cases hk : readIntBytes wk with
          | none => rw [hk] at hm; simp at hm
          | some kv =>
            cases hcs : wcs.mapM readIntBytes with
            | none => rw [hk, hcs] at hm; simp at hm
            | some xs =>
              rw [hk, hcs] at hp hm
              change some (kv :: xs) = some vals at hm
              injection hm with hval_eq
              dsimp only at hp
              split at hp
              · contradiction
              · injection hp with hrow; subst hrow; exact hval_eq.symm
      have he1' := hextract hm1 hr1
      have he2' := hextract hm2 hr2
      rw [he1'] at he2'
      injection he2' with hc hxs
      cases r1; cases r2; simp at hc hxs; rw [hc, hxs]
    · simp [htag] at heq

private theorem sFieldsCount_decode (s : List Nat) (p cend seen : Nat)
    (he : cend ≤ s.length)
    (hpos : sFieldsCount s p cend seen ≠ 0) :
    ∃ ns : List Nat,
      (wordsBytes s p cend).mapM readNatBytes = some ns ∧
      sFieldsCount s p cend seen = seen + ns.length ∧
      (∀ k, k < ns.length → sFieldScan s p cend k = ns.getD k 0 ∧ ns.getD k 0 < B126) := by
  rw [sFieldsCount] at hpos
  by_cases hq : skipSp s p cend < p ∨ skipSp s p cend ≥ cend ∨ skipSp s p cend ≥ s.length
  · simp only [hq, ↓reduceDIte, ↓reduceIte] at hpos
    refine ⟨[], ?_, ?_, fun k hk => by simp at hk⟩
    · rw [wordsBytes_nil_of_ge hq]; rfl
    · rw [sFieldsCount]; simp only [hq, ↓reduceDIte, ↓reduceIte, List.length_nil, Nat.add_zero]
  · simp only [hq, ↓reduceDIte, ↓reduceIte] at hpos
    have hq_ok : p ≤ skipSp s p cend ∧ skipSp s p cend < cend ∧ skipSp s p cend < s.length := by omega
    by_cases hte : tokEnd s (skipSp s p cend) cend ≤ skipSp s p cend ∨ tokEnd s (skipSp s p cend) cend > cend
    · simp [hte] at hpos
    · simp only [hte, ↓reduceDIte, ↓reduceIte] at hpos
      have hte_ok : skipSp s p cend < tokEnd s (skipSp s p cend) cend ∧ tokEnd s (skipSp s p cend) cend ≤ cend := by omega
      by_cases hbig : parseNat126 s (skipSp s p cend) (tokEnd s (skipSp s p cend) cend) ≥ B126
      · simp [hbig] at hpos
      · simp only [hbig, ↓reduceIte] at hpos
        have hlt : parseNat126 s (skipSp s p cend) (tokEnd s (skipSp s p cend) cend) < B126 := by omega
        have ⟨_, _, hnat⟩ := parseNat126_sound hlt
        have ⟨tail, hmap, hcnt, hfield⟩ :=
          sFieldsCount_decode s (tokEnd s (skipSp s p cend) cend) cend (seen + 1) he hpos
        refine ⟨parseNat126 s (skipSp s p cend) (tokEnd s (skipSp s p cend) cend) :: tail, ?_, ?_, ?_⟩
        · rw [wordsBytes_cons hq_ok hte_ok, List.mapM_cons, hnat, hmap]; rfl
        · rw [sFieldsCount]; simp only [hq, hte, hbig, ↓reduceDIte, ↓reduceIte]
          rw [hcnt, List.length_cons]; omega
        · intro k hk
          cases k with
          | zero =>
            rw [sFieldScan]; simp only [hq, hte, ↓reduceDIte, ↓reduceIte]; exact ⟨rfl, hlt⟩
          | succ k' =>
            have hsc : sFieldScan s p cend (k' + 1) = sFieldScan s (tokEnd s (skipSp s p cend) cend) cend k' := by
              rw [sFieldScan]; simp only [hq, hte, ↓reduceDIte, show k' + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
            rw [hsc]
            simpa [List.length_cons, List.getD_cons_succ] using hfield k' (by simp at hk; omega)
termination_by cend - p
decreasing_by omega

private theorem mapM_len_eq {α β : Type} (f : α → Option β) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → xs.length = ys.length
  | [], ys, h => by rw [List.mapM_nil] at h; injection h with heq; subst heq; rfl
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    cases hf : f x with
    | none => rw [hf] at h; simp at h
    | some y =>
      cases hm : xs.mapM f with
      | none => rw [hf, hm] at h; simp at h
      | some yt =>
        rw [hf, hm] at h
        change some (y :: yt) = some ys at h
        injection h with heq; subst heq
        simp [mapM_len_eq f hm]

theorem sLineValid_sound {s : List Nat} {p cend rowLimit : Nat}
    (_hp : p ≤ cend) (he : cend ≤ s.length)
    (hok : sLineValid s p cend rowLimit = 1) :
    ∃ st : Step,
      parseStepWords (wordsBytes s p cend) = some st ∧
      st.i < rowLimit ∧ st.j < rowLimit ∧ 0 < st.a ∧ 0 < st.b ∧ 0 < st.d ∧
      st.a < B126 ∧ st.b < B126 ∧ st.d < B126 ∧
      sLineField s p cend 0 = st.i ∧ sLineField s p cend 1 = st.a ∧
      sLineField s p cend 2 = st.j ∧ sLineField s p cend 3 = st.b ∧
      sLineField s p cend 4 = st.d := by
  unfold sLineValid at hok
  dsimp only at hok
  by_cases hq : skipSp s p cend < p ∨ skipSp s p cend ≥ cend ∨ skipSp s p cend ≥ s.length
  · simp [hq] at hok
  · simp only [hq, ↓reduceIte] at hok
    have hq_ok : p ≤ skipSp s p cend ∧ skipSp s p cend < cend ∧ skipSp s p cend < s.length := by omega
    by_cases htag : tokEnd s (skipSp s p cend) cend ≠ skipSp s p cend + 1 ∨ byteAt s (skipSp s p cend) ≠ 115
    · simp [htag] at hok
    · simp only [htag, ↓reduceIte] at hok
      have htag' : tokEnd s (skipSp s p cend) cend = skipSp s p cend + 1 ∧ byteAt s (skipSp s p cend) = 115 := by omega
      have hte_ok : skipSp s p cend < tokEnd s (skipSp s p cend) cend ∧ tokEnd s (skipSp s p cend) cend ≤ cend := by omega
      by_cases h5 : sFieldsCount s (tokEnd s (skipSp s p cend) cend) cend 0 ≠ 5
      · simp [h5] at hok
      · simp only [h5, ↓reduceIte] at hok
        have hc5 : sFieldsCount s (tokEnd s (skipSp s p cend) cend) cend 0 = 5 := by omega
        have ⟨ns, hmap, hcnt, hfield⟩ :=
          sFieldsCount_decode s (tokEnd s (skipSp s p cend) cend) cend 0 he (by omega)
        have hlen : ns.length = 5 := by omega
        match ns, hmap, hfield, hlen with
        | [vi, va, vj, vb, vd], hmap, hfield, _ =>
          have ⟨h0, _⟩ := hfield 0 (by simp)
          have ⟨h1, ha_lt⟩ := hfield 1 (by simp)
          have ⟨h2, _⟩ := hfield 2 (by simp)
          have ⟨h3, hb_lt⟩ := hfield 3 (by simp)
          have ⟨h4, hd_lt⟩ := hfield 4 (by simp)
          simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3 h4 ha_lt hb_lt hd_lt
          rw [h0, h1, h2, h3, h4] at hok
          have hi : vi < rowLimit := by
            apply Decidable.byContradiction; intro h
            have : vi ≥ rowLimit := by omega
            simp [this] at hok
          have ha : 0 < va := by
            apply Decidable.byContradiction; intro h
            have h1' : ¬(vi ≥ rowLimit) := by omega
            have h2' : va = 0 := by omega
            simp [h1', h2'] at hok
          have hj : vj < rowLimit := by
            apply Decidable.byContradiction; intro h
            have h1' : ¬(vi ≥ rowLimit) := by omega
            have h2' : va ≠ 0 := by omega
            have h3' : vj ≥ rowLimit := by omega
            simp [h1', h2', h3'] at hok
          have hb : 0 < vb := by
            apply Decidable.byContradiction; intro h
            have h1' : ¬(vi ≥ rowLimit) := by omega
            have h2' : va ≠ 0 := by omega
            have h3' : ¬(vj ≥ rowLimit) := by omega
            have h4' : vb = 0 := by omega
            simp [h1', h2', h3', h4'] at hok
          have hd : 0 < vd := by
            apply Decidable.byContradiction; intro h
            have h1' : ¬(vi ≥ rowLimit) := by omega
            have h2' : va ≠ 0 := by omega
            have h3' : ¬(vj ≥ rowLimit) := by omega
            have h4' : vb ≠ 0 := by omega
            have h5' : vd = 0 := by omega
            simp [h1', h2', h3', h4', h5'] at hok
          have hws : wordsBytes s p cend = [115] :: wordsBytes s (tokEnd s (skipSp s p cend) cend) cend := by
            rw [wordsBytes_cons hq_ok hte_ok, htag'.1, single_byte_tok hq_ok.2.2, htag'.2]
          have hwblen : (wordsBytes s (tokEnd s (skipSp s p cend) cend) cend).length = 5 := by
            have := mapM_len_eq readNatBytes hmap; simpa using this
          match hwb : wordsBytes s (tokEnd s (skipSp s p cend) cend) cend, hwblen with
          | [w0, w1, w2, w3, w4], _ =>
            rw [hwb] at hmap
            simp only [List.mapM_cons, List.mapM_nil] at hmap
            cases hw0 : readNatBytes w0 with | none => rw [hw0] at hmap; simp at hmap | some x0 =>
            cases hw1 : readNatBytes w1 with | none => rw [hw0, hw1] at hmap; simp at hmap | some x1 =>
            cases hw2 : readNatBytes w2 with | none => rw [hw0, hw1, hw2] at hmap; simp at hmap | some x2 =>
            cases hw3 : readNatBytes w3 with | none => rw [hw0, hw1, hw2, hw3] at hmap; simp at hmap | some x3 =>
            cases hw4 : readNatBytes w4 with | none => rw [hw0, hw1, hw2, hw3, hw4] at hmap; simp at hmap | some x4 =>
            rw [hw0, hw1, hw2, hw3, hw4] at hmap
            change some [x0, x1, x2, x3, x4] = some [vi, va, vj, vb, vd] at hmap
            injection hmap with hl
            injection hl with h0' hl1; injection hl1 with h1' hl2; injection hl2 with h2' hl3
            injection hl3 with h3' hl4; injection hl4 with h4' _
            subst h0'; subst h1'; subst h2'; subst h3'; subst h4'
            have hsf : ∀ k, sLineField s p cend k = sFieldScan s (tokEnd s (skipSp s p cend) cend) cend k := by
              intro k; unfold sLineField; simp only [hq, htag', and_self, ↓reduceIte]
            refine ⟨⟨x0, x1, x2, x3, x4⟩, ?_, hi, hj, ha, hb, hd, ha_lt, hb_lt, hd_lt,
                    by rw [hsf, h0], by rw [hsf, h1], by rw [hsf, h2], by rw [hsf, h3], by rw [hsf, h4]⟩
            rw [hws, hwb, parseStepWords, hw0, hw1, hw2, hw3, hw4]
          | [], hl | [_], hl | [_, _], hl | [_, _, _], hl | [_, _, _, _], hl | _ :: _ :: _ :: _ :: _ :: _ :: _, hl =>
            simp at hl
        | [], _, _, hlen => simp at hlen
        | [_], _, _, hlen => simp at hlen
        | [_, _], _, _, hlen => simp at hlen
        | [_, _, _], _, _, hlen => simp at hlen
        | [_, _, _, _], _, _, hlen => simp at hlen
        | _ :: _ :: _ :: _ :: _ :: _ :: _, _, _, hlen => simp at hlen

theorem qLineValid_sound {s : List Nat} {p cend : Nat}
    (hok : qLineValid s p cend = 1) :
    wordsBytes s p cend = [[113]] := by
  unfold qLineValid at hok
  dsimp only at hok
  by_cases hq : skipSp s p cend < p ∨ skipSp s p cend ≥ cend ∨ skipSp s p cend ≥ s.length
  · simp [hq] at hok
  · simp only [hq, ↓reduceIte] at hok
    have hq_ok : p ≤ skipSp s p cend ∧ skipSp s p cend < cend ∧ skipSp s p cend < s.length := by omega
    by_cases htag : tokEnd s (skipSp s p cend) cend = skipSp s p cend + 1 ∧ byteAt s (skipSp s p cend) = 113
    · simp only [htag, and_self, ↓reduceIte] at hok
      have hrest : skipSp s (tokEnd s (skipSp s p cend) cend) cend ≥ cend := by
        rw [htag.1]
        apply Decidable.byContradiction; intro h
        simp only [h, ↓reduceIte] at hok; exact absurd hok (by decide)
      have hte_ok : skipSp s p cend < tokEnd s (skipSp s p cend) cend ∧ tokEnd s (skipSp s p cend) cend ≤ cend := by omega
      rw [wordsBytes_cons hq_ok hte_ok, htag.1, single_byte_tok hq_ok.2.2, htag.2,
          wordsBytes_nil_of_ge (Or.inr (Or.inl (by rw [← htag.1]; exact hrest)))]
    · simp [htag] at hok

end RefuteMath
