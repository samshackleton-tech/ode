import RefuteVerify
/-!
# Soundness of Multi-Group Framed Stream Verification (`stream_spec.ode`)

Defines the pure-Lean mirror of `examples/arith/stream_spec.ode` and an independent stream
decoder `parseStream`. By exact sub-slice index-shift invariance (`refutesRange_eq_refutesBytes`),
every group accepted by `refutesRange` equals `RefuteMath.refutesBytes` on its extracted byte
slices, inheriting `RefuteMath.refutesBytes_sound` (`Ode.Arithmetic.refutes_sound`).
-/
namespace ArithStream

open Ode.Arithmetic RefuteMath

/-! ## Sub-slice extraction & index-shift invariance -/

def subSlice (s : List Nat) (lo hi : Nat) : List Nat :=
  (s.drop lo).take (hi - lo)

theorem subSlice_length (s : List Nat) (lo hi : Nat) (hle : lo ≤ hi) (hhi : hi ≤ s.length) :
    (subSlice s lo hi).length = hi - lo := by
  unfold subSlice
  rw [List.length_take, List.length_drop]
  omega

theorem getElem_subSlice (s : List Nat) (lo hi k : Nat)
    (hk : k < (subSlice s lo hi).length) (hlk : lo + k < s.length) :
    (subSlice s lo hi)[k]'hk = s[lo + k]'hlk := by
  have hk' : k < ((s.drop lo).take (hi - lo)).length := hk
  change ((s.drop lo).take (hi - lo))[k]'hk' = s[lo + k]'hlk
  rw [List.getElem_take, List.getElem_drop]

theorem byteAt_subSlice (s : List Nat) (lo hi k : Nat)
    (hk : k < hi - lo) (hhi : hi ≤ s.length) :
    byteAt (subSlice s lo hi) k = byteAt s (lo + k) := by
  have hlen : (subSlice s lo hi).length = hi - lo := subSlice_length s lo hi (by omega) hhi
  have hk' : k < (subSlice s lo hi).length := by omega
  have hlk : lo + k < s.length := by omega
  rw [byteAt_eq_getElem _ _ hk', byteAt_eq_getElem _ _ hlk]
  exact getElem_subSlice s lo hi k hk' hlk

theorem lineAsciiOk_shift (s : List Nat) (lo hi p cend : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ cend) (hc : cend ≤ hi - lo) :
    lineAsciiOk s (lo + p) (lo + cend) = lineAsciiOk (subSlice s lo hi) p cend := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold lineAsciiOk
  by_cases hlt : p < cend
  · have h1 : lo + p < lo + cend ∧ lo + p < s.length := by omega
    have h2 : p < cend ∧ p < (subSlice s lo hi).length := by omega
    rw [dif_pos h1, dif_pos h2]
    rw [← getElem_subSlice s lo hi p h2.2 h1.2]
    split
    · rfl
    · have ha : lo + p + 1 = lo + (p + 1) := by omega
      rw [ha]
      exact lineAsciiOk_shift s lo hi (p + 1) cend hle hhi (by omega) hc
  · have h1 : ¬ (lo + p < lo + cend ∧ lo + p < s.length) := by omega
    have h2 : ¬ (p < cend ∧ p < (subSlice s lo hi).length) := by omega
    rw [dif_neg h1, dif_neg h2]
termination_by cend - p

theorem skipSp_shift (s : List Nat) (lo hi p cend : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ cend) (hc : cend ≤ hi - lo) :
    skipSp s (lo + p) (lo + cend) = lo + skipSp (subSlice s lo hi) p cend := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold skipSp
  by_cases hlt : p < cend
  · have h1 : lo + p < lo + cend ∧ lo + p < s.length := by omega
    have h2 : p < cend ∧ p < (subSlice s lo hi).length := by omega
    rw [dif_pos h1, dif_pos h2]
    rw [← getElem_subSlice s lo hi p h2.2 h1.2]
    split
    · have ha : lo + p + 1 = lo + (p + 1) := by omega
      rw [ha]
      exact skipSp_shift s lo hi (p + 1) cend hle hhi (by omega) hc
    · rfl
  · have h1 : ¬ (lo + p < lo + cend ∧ lo + p < s.length) := by omega
    have h2 : ¬ (p < cend ∧ p < (subSlice s lo hi).length) := by omega
    rw [dif_neg h1, dif_neg h2]
termination_by cend - p

theorem tokEnd_shift (s : List Nat) (lo hi p cend : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ cend) (hc : cend ≤ hi - lo) :
    tokEnd s (lo + p) (lo + cend) = lo + tokEnd (subSlice s lo hi) p cend := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold tokEnd
  by_cases hlt : p < cend
  · have h1 : lo + p < lo + cend ∧ lo + p < s.length := by omega
    have h2 : p < cend ∧ p < (subSlice s lo hi).length := by omega
    rw [dif_pos h1, dif_pos h2]
    rw [← getElem_subSlice s lo hi p h2.2 h1.2]
    split
    · rfl
    · have ha : lo + p + 1 = lo + (p + 1) := by omega
      rw [ha]
      exact tokEnd_shift s lo hi (p + 1) cend hle hhi (by omega) hc
  · have h1 : ¬ (lo + p < lo + cend ∧ lo + p < s.length) := by omega
    have h2 : ¬ (p < cend ∧ p < (subSlice s lo hi).length) := by omega
    rw [dif_neg h1, dif_neg h2]
termination_by cend - p

theorem decMag_shift (s : List Nat) (lo hi p ed acc : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ ed) (hc : ed ≤ hi - lo) :
    decMag s (lo + p) (lo + ed) acc = decMag (subSlice s lo hi) p ed acc := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold decMag
  by_cases hlt : p < ed
  · have h1 : lo + p < lo + ed ∧ lo + p < s.length := by omega
    have h2 : p < ed ∧ p < (subSlice s lo hi).length := by omega
    rw [dif_pos h1, dif_pos h2]
    rw [← getElem_subSlice s lo hi p h2.2 h1.2]
    dsimp only
    split
    · rfl
    · split
      · rfl
      · have ha : lo + p + 1 = lo + (p + 1) := by omega
        rw [ha]
        exact decMag_shift s lo hi (p + 1) ed _ hle hhi (by omega) hc
  · have h1 : ¬ (lo + p < lo + ed ∧ lo + p < s.length) := by omega
    have h2 : ¬ (p < ed ∧ p < (subSlice s lo hi).length) := by omega
    rw [dif_neg h1, dif_neg h2]
termination_by ed - p

theorem hexMag_shift (s : List Nat) (lo hi p ed acc : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ ed) (hc : ed ≤ hi - lo) :
    hexMag s (lo + p) (lo + ed) acc = hexMag (subSlice s lo hi) p ed acc := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold hexMag
  by_cases hlt : p < ed
  · have h1 : lo + p < lo + ed ∧ lo + p < s.length := by omega
    have h2 : p < ed ∧ p < (subSlice s lo hi).length := by omega
    rw [dif_pos h1, dif_pos h2]
    rw [← getElem_subSlice s lo hi p h2.2 h1.2]
    dsimp only
    split
    · rfl
    · split
      · rfl
      · have ha : lo + p + 1 = lo + (p + 1) := by omega
        rw [ha]
        exact hexMag_shift s lo hi (p + 1) ed _ hle hhi (by omega) hc
  · have h1 : ¬ (lo + p < lo + ed ∧ lo + p < s.length) := by omega
    have h2 : ¬ (p < ed ∧ p < (subSlice s lo hi).length) := by omega
    rw [dif_neg h1, dif_neg h2]
termination_by ed - p

theorem parseNat126_shift (s : List Nat) (lo hi p ed : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ ed) (hc : ed ≤ hi - lo) :
    parseNat126 s (lo + p) (lo + ed) = parseNat126 (subSlice s lo hi) p ed := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold parseNat126
  by_cases hpe : p ≥ ed
  · have h1 : lo + p ≥ lo + ed ∨ lo + ed > s.length := Or.inl (by omega)
    have h2 : p ≥ ed ∨ ed > (subSlice s lo hi).length := Or.inl hpe
    simp only [h1, h2, ↓reduceIte]
  · have h1 : ¬ (lo + p ≥ lo + ed ∨ lo + ed > s.length) := by omega
    have h2 : ¬ (p ≥ ed ∨ ed > (subSlice s lo hi).length) := by omega
    simp only [h1, h2, ↓reduceIte]
    exact decMag_shift s lo hi p ed 0 hle hhi hp hc

theorem parseRmag_shift (s : List Nat) (lo hi p ed : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ ed) (hc : ed ≤ hi - lo) :
    parseRmag s (lo + p) (lo + ed) = parseRmag (subSlice s lo hi) p ed := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold parseRmag
  by_cases hpe : p ≥ ed
  · have h1 : lo + p ≥ lo + ed ∨ lo + ed > s.length := Or.inl (by omega)
    have h2 : p ≥ ed ∨ ed > (subSlice s lo hi).length := Or.inl hpe
    simp only [h1, h2, ↓reduceIte]
  · have h1 : ¬ (lo + p ≥ lo + ed ∨ lo + ed > s.length) := by omega
    have h2 : ¬ (p ≥ ed ∨ ed > (subSlice s lo hi).length) := by omega
    simp only [h1, h2, ↓reduceIte]
    by_cases hlt2 : p + 2 < ed
    · have hb0 := byteAt_subSlice s lo hi p (by omega) hhi
      have hb1 := byteAt_subSlice s lo hi (p + 1) (by omega) hhi
      have ha1 : lo + p + 1 = lo + (p + 1) := by omega
      have ha2 : lo + p + 2 = lo + (p + 2) := by omega
      rw [ha1, ← hb0, ← hb1]
      by_cases hox : byteAt (subSlice s lo hi) p = 48 ∧ byteAt (subSlice s lo hi) (p + 1) = 120
      · have c1 : lo + p + 2 < lo + ed ∧ byteAt (subSlice s lo hi) p = 48 ∧ byteAt (subSlice s lo hi) (p + 1) = 120 :=
          ⟨by omega, hox.1, hox.2⟩
        have c2 : p + 2 < ed ∧ byteAt (subSlice s lo hi) p = 48 ∧ byteAt (subSlice s lo hi) (p + 1) = 120 :=
          ⟨hlt2, hox.1, hox.2⟩
        simp only [c1, c2, ↓reduceIte]
        rw [ha2]
        exact hexMag_shift s lo hi (p + 2) ed 0 hle hhi (by omega) hc
      · have c1 : ¬ (lo + p + 2 < lo + ed ∧ byteAt (subSlice s lo hi) p = 48 ∧ byteAt (subSlice s lo hi) (p + 1) = 120) := by omega
        have c2 : ¬ (p + 2 < ed ∧ byteAt (subSlice s lo hi) p = 48 ∧ byteAt (subSlice s lo hi) (p + 1) = 120) := by omega
        simp only [c1, c2, ↓reduceIte]
        exact decMag_shift s lo hi p ed 0 hle hhi hp hc
    · have c1 : ¬ (lo + p + 2 < lo + ed ∧ byteAt s (lo + p) = 48 ∧ byteAt s (lo + p + 1) = 120) := by omega
      have c2 : ¬ (p + 2 < ed ∧ byteAt (subSlice s lo hi) p = 48 ∧ byteAt (subSlice s lo hi) (p + 1) = 120) := by omega
      simp only [c1, c2, ↓reduceIte]
      exact decMag_shift s lo hi p ed 0 hle hhi hp hc

theorem parseS126_shift (s : List Nat) (lo hi p ed : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ ed) (hc : ed ≤ hi - lo) :
    parseS126 s (lo + p) (lo + ed) = parseS126 (subSlice s lo hi) p ed := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold parseS126
  by_cases hpe : p ≥ ed
  · have h1 : lo + p ≥ lo + ed ∨ lo + ed > s.length := Or.inl (by omega)
    have h2 : p ≥ ed ∨ ed > (subSlice s lo hi).length := Or.inl hpe
    simp only [h1, h2, ↓reduceIte]
  · have h1 : ¬ (lo + p ≥ lo + ed ∨ lo + ed > s.length) := by omega
    have h2 : ¬ (p ≥ ed ∨ ed > (subSlice s lo hi).length) := by omega
    simp only [h1, h2, ↓reduceIte]
    rw [← byteAt_subSlice s lo hi p (by omega) hhi]
    by_cases hneg : byteAt (subSlice s lo hi) p = 45
    · simp only [hneg, ↓reduceIte]
      have ha1 : lo + p + 1 = lo + (p + 1) := by omega
      rw [ha1, parseRmag_shift s lo hi (p + 1) ed hle hhi (by omega) hc]
    · simp only [hneg, ↓reduceIte]
      rw [parseRmag_shift s lo hi p ed hle hhi hp hc]

theorem rFieldsCount_shift (s : List Nat) (lo hi p cend seen lz : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ cend) (hc : cend ≤ hi - lo) :
    rFieldsCount s (lo + p) (lo + cend) seen lz =
      rFieldsCount (subSlice s lo hi) p cend seen lz := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold rFieldsCount
  have hsp := skipSp_shift s lo hi p cend hle hhi hp hc
  have hsb := skipSp_bounds (subSlice s lo hi) p cend hp (by omega)
  rw [hsp]
  generalize hq : skipSp (subSlice s lo hi) p cend = q at hsb ⊢
  by_cases hqc : q ≥ cend
  · have h1 : lo + q < lo + p ∨ lo + q ≥ lo + cend ∨ lo + q ≥ s.length := Or.inr (Or.inl (by omega))
    have h2 : q < p ∨ q ≥ cend ∨ q ≥ (subSlice s lo hi).length := Or.inr (Or.inl hqc)
    simp only [h1, h2, ↓reduceDIte]
  · have hqlt : q < cend := by omega
    have h1 : ¬ (lo + q < lo + p ∨ lo + q ≥ lo + cend ∨ lo + q ≥ s.length) := by omega
    have h2 : ¬ (q < p ∨ q ≥ cend ∨ q ≥ (subSlice s lo hi).length) := by omega
    simp only [h1, h2, ↓reduceDIte]
    have hte := tokEnd_shift s lo hi q cend hle hhi (by omega) hc
    have htb := tokEnd_bounds (subSlice s lo hi) q cend (by omega) (by omega)
    have htgt := tokEnd_gt (subSlice s lo hi) q cend hqlt (by omega)
      (by rw [← hq]; exact skipSp_ne_space _ p cend (by omega) (by rw [hq]; exact hqlt))
    rw [hte]
    generalize htev : tokEnd (subSlice s lo hi) q cend = te at htb htgt ⊢
    have ht1 : ¬ (lo + te ≤ lo + q ∨ lo + te > lo + cend) := by omega
    have ht2 : ¬ (te ≤ q ∨ te > cend) := by omega
    simp only [ht1, ht2, ↓reduceDIte]
    rw [parseS126_shift s lo hi q te hle hhi (by omega) (by omega)]
    split
    · rfl
    · exact rFieldsCount_shift s lo hi te cend (seen + 1) _ hle hhi htb.2 hc
termination_by cend - p

theorem rLineCols_shift (s : List Nat) (lo hi p cend : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ cend) (hc : cend ≤ hi - lo) :
    rLineCols s (lo + p) (lo + cend) = rLineCols (subSlice s lo hi) p cend := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold rLineCols
  have hsp := skipSp_shift s lo hi p cend hle hhi hp hc
  have hsb := skipSp_bounds (subSlice s lo hi) p cend hp (by omega)
  rw [hsp]
  generalize hq : skipSp (subSlice s lo hi) p cend = q at hsb ⊢
  by_cases hqc : q ≥ cend
  · have h1 : lo + q < lo + p ∨ lo + q ≥ lo + cend ∨ lo + q ≥ s.length := Or.inr (Or.inl (by omega))
    have h2 : q < p ∨ q ≥ cend ∨ q ≥ (subSlice s lo hi).length := Or.inr (Or.inl hqc)
    rw [if_pos h1, if_pos h2]
  · have h1 : ¬ (lo + q < lo + p ∨ lo + q ≥ lo + cend ∨ lo + q ≥ s.length) := by omega
    have h2 : ¬ (q < p ∨ q ≥ cend ∨ q ≥ (subSlice s lo hi).length) := by omega
    rw [if_neg h1, if_neg h2]
    have hte := tokEnd_shift s lo hi q cend hle hhi (by omega) hc
    have htb := tokEnd_bounds (subSlice s lo hi) q cend (by omega) (by omega)
    rw [hte, ← byteAt_subSlice s lo hi q (by omega) hhi]
    generalize htev : tokEnd (subSlice s lo hi) q cend = te at htb ⊢
    by_cases hteq : te = q + 1 ∧ byteAt (subSlice s lo hi) q = 114
    · have c1 : lo + te = lo + q + 1 ∧ byteAt (subSlice s lo hi) q = 114 := ⟨by omega, hteq.2⟩
      rw [if_pos c1, if_pos hteq]
      exact rFieldsCount_shift s lo hi te cend 0 0 hle hhi htb.2 hc
    · have c1 : ¬ (lo + te = lo + q + 1 ∧ byteAt (subSlice s lo hi) q = 114) := by omega
      rw [if_neg c1, if_neg hteq]

theorem rFieldScan_shift (s : List Nat) (lo hi p cend col : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ cend) (hc : cend ≤ hi - lo) :
    rFieldScan s (lo + p) (lo + cend) col = rFieldScan (subSlice s lo hi) p cend col := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold rFieldScan
  have hsp := skipSp_shift s lo hi p cend hle hhi hp hc
  have hsb := skipSp_bounds (subSlice s lo hi) p cend hp (by omega)
  rw [hsp]
  generalize hq : skipSp (subSlice s lo hi) p cend = q at hsb ⊢
  by_cases hqc : q ≥ cend
  · have h1 : lo + q < lo + p ∨ lo + q ≥ lo + cend ∨ lo + q ≥ s.length := Or.inr (Or.inl (by omega))
    have h2 : q < p ∨ q ≥ cend ∨ q ≥ (subSlice s lo hi).length := Or.inr (Or.inl hqc)
    simp only [h1, h2, ↓reduceDIte]
  · have hqlt : q < cend := by omega
    have h1 : ¬ (lo + q < lo + p ∨ lo + q ≥ lo + cend ∨ lo + q ≥ s.length) := by omega
    have h2 : ¬ (q < p ∨ q ≥ cend ∨ q ≥ (subSlice s lo hi).length) := by omega
    simp only [h1, h2, ↓reduceDIte]
    have hte := tokEnd_shift s lo hi q cend hle hhi (by omega) hc
    have htb := tokEnd_bounds (subSlice s lo hi) q cend (by omega) (by omega)
    have htgt := tokEnd_gt (subSlice s lo hi) q cend hqlt (by omega)
      (by rw [← hq]; exact skipSp_ne_space _ p cend (by omega) (by rw [hq]; exact hqlt))
    rw [hte]
    generalize htev : tokEnd (subSlice s lo hi) q cend = te at htb htgt ⊢
    have ht1 : ¬ (lo + te ≤ lo + q ∨ lo + te > lo + cend) := by omega
    have ht2 : ¬ (te ≤ q ∨ te > cend) := by omega
    simp only [ht1, ht2, ↓reduceDIte]
    by_cases hc0 : col = 0
    · simp only [hc0, ↓reduceIte]
      exact parseS126_shift s lo hi q te hle hhi (by omega) (by omega)
    · simp only [hc0, ↓reduceIte]
      exact rFieldScan_shift s lo hi te cend (col - 1) hle hhi htb.2 hc
termination_by cend - p

theorem rLineCol_shift (s : List Nat) (lo hi p cend col : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ cend) (hc : cend ≤ hi - lo) :
    rLineCol s (lo + p) (lo + cend) col = rLineCol (subSlice s lo hi) p cend col := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold rLineCol
  have hsp := skipSp_shift s lo hi p cend hle hhi hp hc
  have hsb := skipSp_bounds (subSlice s lo hi) p cend hp (by omega)
  rw [hsp]
  generalize hq : skipSp (subSlice s lo hi) p cend = q at hsb ⊢
  by_cases hqc : q ≥ cend
  · have h1 : lo + q < lo + p ∨ lo + q ≥ lo + cend ∨ lo + q ≥ s.length := Or.inr (Or.inl (by omega))
    have h2 : q < p ∨ q ≥ cend ∨ q ≥ (subSlice s lo hi).length := Or.inr (Or.inl hqc)
    simp only [h1, h2, ↓reduceIte]
  · have h1 : ¬ (lo + q < lo + p ∨ lo + q ≥ lo + cend ∨ lo + q ≥ s.length) := by omega
    have h2 : ¬ (q < p ∨ q ≥ cend ∨ q ≥ (subSlice s lo hi).length) := by omega
    simp only [h1, h2, ↓reduceIte]
    have hte := tokEnd_shift s lo hi q cend hle hhi (by omega) hc
    have htb := tokEnd_bounds (subSlice s lo hi) q cend (by omega) (by omega)
    rw [hte, ← byteAt_subSlice s lo hi q (by omega) hhi]
    generalize htev : tokEnd (subSlice s lo hi) q cend = te at htb ⊢
    by_cases hteq : te = q + 1 ∧ byteAt (subSlice s lo hi) q = 114
    · have c1 : lo + te = lo + q + 1 ∧ byteAt (subSlice s lo hi) q = 114 := ⟨by omega, hteq.2⟩
      rw [if_pos c1, if_pos hteq]
      exact rFieldScan_shift s lo hi te cend col hle hhi htb.2 hc
    · have c1 : ¬ (lo + te = lo + q + 1 ∧ byteAt (subSlice s lo hi) q = 114) := by omega
      rw [if_neg c1, if_neg hteq]

theorem rFieldsEq_shift (s : List Nat) (lo1 hi1 lo2 hi2 p1 e1 p2 e2 : Nat)
    (hle1 : lo1 ≤ hi1) (h1 : hi1 ≤ s.length) (hle2 : lo2 ≤ hi2) (h2 : hi2 ≤ s.length)
    (hp1 : p1 ≤ e1) (he1 : e1 ≤ hi1 - lo1) (hp2 : p2 ≤ e2) (he2 : e2 ≤ hi2 - lo2) :
    rFieldsEq s (lo1 + p1) (lo1 + e1) s (lo2 + p2) (lo2 + e2) =
      rFieldsEq (subSlice s lo1 hi1) p1 e1 (subSlice s lo2 hi2) p2 e2 := by
  have hl1 := subSlice_length s lo1 hi1 hle1 h1
  have hl2 := subSlice_length s lo2 hi2 hle2 h2
  unfold rFieldsEq
  have hsp1 := skipSp_shift s lo1 hi1 p1 e1 hle1 h1 hp1 he1
  have hsp2 := skipSp_shift s lo2 hi2 p2 e2 hle2 h2 hp2 he2
  have hsb1 := skipSp_bounds (subSlice s lo1 hi1) p1 e1 hp1 (by omega)
  have hsb2 := skipSp_bounds (subSlice s lo2 hi2) p2 e2 hp2 (by omega)
  rw [hsp1, hsp2]
  generalize hq1 : skipSp (subSlice s lo1 hi1) p1 e1 = q1 at hsb1 ⊢
  generalize hq2 : skipSp (subSlice s lo2 hi2) p2 e2 = q2 at hsb2 ⊢
  by_cases h1e : q1 ≥ e1
  · have c1a : lo1 + q1 < lo1 + p1 ∨ lo1 + q1 ≥ lo1 + e1 ∨ lo1 + q1 ≥ s.length := Or.inr (Or.inl (by omega))
    have c2a : q1 < p1 ∨ q1 ≥ e1 ∨ q1 ≥ (subSlice s lo1 hi1).length := Or.inr (Or.inl h1e)
    simp only [c1a, c2a, ↓reduceDIte]
    by_cases h2e : q2 ≥ e2
    · have c1b : lo2 + q2 < lo2 + p2 ∨ lo2 + q2 ≥ lo2 + e2 ∨ lo2 + q2 ≥ s.length := Or.inr (Or.inl (by omega))
      have c2b : q2 < p2 ∨ q2 ≥ e2 ∨ q2 ≥ (subSlice s lo2 hi2).length := Or.inr (Or.inl h2e)
      simp only [c1b, c2b, ↓reduceIte]
    · have c1b : ¬ (lo2 + q2 < lo2 + p2 ∨ lo2 + q2 ≥ lo2 + e2 ∨ lo2 + q2 ≥ s.length) := by omega
      have c2b : ¬ (q2 < p2 ∨ q2 ≥ e2 ∨ q2 ≥ (subSlice s lo2 hi2).length) := by omega
      simp only [c1b, c2b, ↓reduceIte]
  · have c1a : ¬ (lo1 + q1 < lo1 + p1 ∨ lo1 + q1 ≥ lo1 + e1 ∨ lo1 + q1 ≥ s.length) := by omega
    have c2a : ¬ (q1 < p1 ∨ q1 ≥ e1 ∨ q1 ≥ (subSlice s lo1 hi1).length) := by omega
    simp only [c1a, c2a, ↓reduceDIte]
    by_cases h2e : q2 ≥ e2
    · have c1b : lo2 + q2 < lo2 + p2 ∨ lo2 + q2 ≥ lo2 + e2 ∨ lo2 + q2 ≥ s.length := Or.inr (Or.inl (by omega))
      have c2b : q2 < p2 ∨ q2 ≥ e2 ∨ q2 ≥ (subSlice s lo2 hi2).length := Or.inr (Or.inl h2e)
      simp only [c1b, c2b, ↓reduceIte]
    · have hq1lt : q1 < e1 := by omega
      have hq2lt : q2 < e2 := by omega
      have c1b : ¬ (lo2 + q2 < lo2 + p2 ∨ lo2 + q2 ≥ lo2 + e2 ∨ lo2 + q2 ≥ s.length) := by omega
      have c2b : ¬ (q2 < p2 ∨ q2 ≥ e2 ∨ q2 ≥ (subSlice s lo2 hi2).length) := by omega
      simp only [c1b, c2b, ↓reduceIte]
      have ht1 := tokEnd_shift s lo1 hi1 q1 e1 hle1 h1 (by omega) he1
      have ht2 := tokEnd_shift s lo2 hi2 q2 e2 hle2 h2 (by omega) he2
      have hb1 := tokEnd_bounds (subSlice s lo1 hi1) q1 e1 (by omega) (by omega)
      have hb2 := tokEnd_bounds (subSlice s lo2 hi2) q2 e2 (by omega) (by omega)
      have hg1 := tokEnd_gt (subSlice s lo1 hi1) q1 e1 hq1lt (by omega)
        (by rw [← hq1]; exact skipSp_ne_space _ p1 e1 (by omega) (by rw [hq1]; exact hq1lt))
      have hg2 := tokEnd_gt (subSlice s lo2 hi2) q2 e2 hq2lt (by omega)
        (by rw [← hq2]; exact skipSp_ne_space _ p2 e2 (by omega) (by rw [hq2]; exact hq2lt))
      rw [ht1, ht2]
      generalize ht1v : tokEnd (subSlice s lo1 hi1) q1 e1 = t1 at hb1 hg1 ⊢
      generalize ht2v : tokEnd (subSlice s lo2 hi2) q2 e2 = t2 at hb2 hg2 ⊢
      have ht1c : ¬ (lo1 + t1 ≤ lo1 + q1 ∨ lo1 + t1 > lo1 + e1 ∨ lo2 + t2 ≤ lo2 + q2 ∨ lo2 + t2 > lo2 + e2) := by omega
      have ht2c : ¬ (t1 ≤ q1 ∨ t1 > e1 ∨ t2 ≤ q2 ∨ t2 > e2) := by omega
      simp only [ht1c, ht2c, ↓reduceDIte]
      rw [parseS126_shift s lo1 hi1 q1 t1 hle1 h1 (by omega) (by omega),
          parseS126_shift s lo2 hi2 q2 t2 hle2 h2 (by omega) (by omega)]
      split
      · rfl
      · exact rFieldsEq_shift s lo1 hi1 lo2 hi2 t1 e1 t2 e2 hle1 h1 hle2 h2 hb1.2 he1 hb2.2 he2
termination_by e1 - p1

theorem rLinesEq_shift (s : List Nat) (lo1 hi1 lo2 hi2 p1 e1 p2 e2 : Nat)
    (hle1 : lo1 ≤ hi1) (h1 : hi1 ≤ s.length) (hle2 : lo2 ≤ hi2) (h2 : hi2 ≤ s.length)
    (hp1 : p1 ≤ e1) (he1 : e1 ≤ hi1 - lo1) (hp2 : p2 ≤ e2) (he2 : e2 ≤ hi2 - lo2) :
    rLinesEq s (lo1 + p1) (lo1 + e1) s (lo2 + p2) (lo2 + e2) =
      rLinesEq (subSlice s lo1 hi1) p1 e1 (subSlice s lo2 hi2) p2 e2 := by
  have hl1 := subSlice_length s lo1 hi1 hle1 h1
  have hl2 := subSlice_length s lo2 hi2 hle2 h2
  unfold rLinesEq
  have hsp1 := skipSp_shift s lo1 hi1 p1 e1 hle1 h1 hp1 he1
  have hsp2 := skipSp_shift s lo2 hi2 p2 e2 hle2 h2 hp2 he2
  have hsb1 := skipSp_bounds (subSlice s lo1 hi1) p1 e1 hp1 (by omega)
  have hsb2 := skipSp_bounds (subSlice s lo2 hi2) p2 e2 hp2 (by omega)
  rw [hsp1, hsp2]
  generalize hq1 : skipSp (subSlice s lo1 hi1) p1 e1 = q1 at hsb1 ⊢
  generalize hq2 : skipSp (subSlice s lo2 hi2) p2 e2 = q2 at hsb2 ⊢
  by_cases hbad : q1 ≥ e1 ∨ q2 ≥ e2
  · have hbad1 : lo1 + q1 < lo1 + p1 ∨ lo1 + q1 ≥ lo1 + e1 ∨ lo1 + q1 ≥ s.length ∨
                 lo2 + q2 < lo2 + p2 ∨ lo2 + q2 ≥ lo2 + e2 ∨ lo2 + q2 ≥ s.length := by omega
    have hbad2 : q1 < p1 ∨ q1 ≥ e1 ∨ q1 ≥ (subSlice s lo1 hi1).length ∨
                 q2 < p2 ∨ q2 ≥ e2 ∨ q2 ≥ (subSlice s lo2 hi2).length := by omega
    rw [if_pos hbad1, if_pos hbad2]
  · have hok1 : ¬ (lo1 + q1 < lo1 + p1 ∨ lo1 + q1 ≥ lo1 + e1 ∨ lo1 + q1 ≥ s.length ∨
                   lo2 + q2 < lo2 + p2 ∨ lo2 + q2 ≥ lo2 + e2 ∨ lo2 + q2 ≥ s.length) := by omega
    have hok2 : ¬ (q1 < p1 ∨ q1 ≥ e1 ∨ q1 ≥ (subSlice s lo1 hi1).length ∨
                   q2 < p2 ∨ q2 ≥ e2 ∨ q2 ≥ (subSlice s lo2 hi2).length) := by omega
    rw [if_neg hok1, if_neg hok2]
    have ht1 := tokEnd_shift s lo1 hi1 q1 e1 hle1 h1 (by omega) he1
    have ht2 := tokEnd_shift s lo2 hi2 q2 e2 hle2 h2 (by omega) he2
    have hb1 := tokEnd_bounds (subSlice s lo1 hi1) q1 e1 (by omega) (by omega)
    have hb2 := tokEnd_bounds (subSlice s lo2 hi2) q2 e2 (by omega) (by omega)
    rw [ht1, ht2, ← byteAt_subSlice s lo1 hi1 q1 (by omega) h1, ← byteAt_subSlice s lo2 hi2 q2 (by omega) h2]
    generalize ht1v : tokEnd (subSlice s lo1 hi1) q1 e1 = t1 at hb1 ⊢
    generalize ht2v : tokEnd (subSlice s lo2 hi2) q2 e2 = t2 at hb2 ⊢
    by_cases hok : t1 = q1 + 1 ∧ byteAt (subSlice s lo1 hi1) q1 = 114 ∧
                   t2 = q2 + 1 ∧ byteAt (subSlice s lo2 hi2) q2 = 114
    · have c1 : lo1 + t1 = lo1 + q1 + 1 ∧ byteAt (subSlice s lo1 hi1) q1 = 114 ∧
                lo2 + t2 = lo2 + q2 + 1 ∧ byteAt (subSlice s lo2 hi2) q2 = 114 :=
        ⟨by omega, hok.2.1, by omega, hok.2.2.2⟩
      rw [if_pos c1, if_pos hok]
      exact rFieldsEq_shift s lo1 hi1 lo2 hi2 t1 e1 t2 e2 hle1 h1 hle2 h2 hb1.2 he1 hb2.2 he2
    · have c1 : ¬ (lo1 + t1 = lo1 + q1 + 1 ∧ byteAt (subSlice s lo1 hi1) q1 = 114 ∧
                   lo2 + t2 = lo2 + q2 + 1 ∧ byteAt (subSlice s lo2 hi2) q2 = 114) := by omega
      rw [if_neg c1, if_neg hok]

theorem sFieldScan_shift (s : List Nat) (lo hi p cend k : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ cend) (hc : cend ≤ hi - lo) :
    sFieldScan s (lo + p) (lo + cend) k = sFieldScan (subSlice s lo hi) p cend k := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold sFieldScan
  have hsp := skipSp_shift s lo hi p cend hle hhi hp hc
  have hsb := skipSp_bounds (subSlice s lo hi) p cend hp (by omega)
  rw [hsp]
  generalize hq : skipSp (subSlice s lo hi) p cend = q at hsb ⊢
  by_cases hqc : q ≥ cend
  · have h1 : lo + q < lo + p ∨ lo + q ≥ lo + cend ∨ lo + q ≥ s.length := Or.inr (Or.inl (by omega))
    have h2 : q < p ∨ q ≥ cend ∨ q ≥ (subSlice s lo hi).length := Or.inr (Or.inl hqc)
    simp only [h1, h2, ↓reduceDIte]
  · have hqlt : q < cend := by omega
    have h1 : ¬ (lo + q < lo + p ∨ lo + q ≥ lo + cend ∨ lo + q ≥ s.length) := by omega
    have h2 : ¬ (q < p ∨ q ≥ cend ∨ q ≥ (subSlice s lo hi).length) := by omega
    simp only [h1, h2, ↓reduceDIte]
    have hte := tokEnd_shift s lo hi q cend hle hhi (by omega) hc
    have htb := tokEnd_bounds (subSlice s lo hi) q cend (by omega) (by omega)
    have htgt := tokEnd_gt (subSlice s lo hi) q cend hqlt (by omega)
      (by rw [← hq]; exact skipSp_ne_space _ p cend (by omega) (by rw [hq]; exact hqlt))
    rw [hte]
    generalize htev : tokEnd (subSlice s lo hi) q cend = te at htb htgt ⊢
    have ht1 : ¬ (lo + te ≤ lo + q ∨ lo + te > lo + cend) := by omega
    have ht2 : ¬ (te ≤ q ∨ te > cend) := by omega
    simp only [ht1, ht2, ↓reduceDIte]
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte]
      exact parseNat126_shift s lo hi q te hle hhi (by omega) (by omega)
    · simp only [hk0, ↓reduceIte]
      exact sFieldScan_shift s lo hi te cend (k - 1) hle hhi htb.2 hc
termination_by cend - p

theorem sFieldsCount_shift (s : List Nat) (lo hi p cend seen : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ cend) (hc : cend ≤ hi - lo) :
    sFieldsCount s (lo + p) (lo + cend) seen = sFieldsCount (subSlice s lo hi) p cend seen := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold sFieldsCount
  have hsp := skipSp_shift s lo hi p cend hle hhi hp hc
  have hsb := skipSp_bounds (subSlice s lo hi) p cend hp (by omega)
  rw [hsp]
  generalize hq : skipSp (subSlice s lo hi) p cend = q at hsb ⊢
  by_cases hqc : q ≥ cend
  · have h1 : lo + q < lo + p ∨ lo + q ≥ lo + cend ∨ lo + q ≥ s.length := Or.inr (Or.inl (by omega))
    have h2 : q < p ∨ q ≥ cend ∨ q ≥ (subSlice s lo hi).length := Or.inr (Or.inl hqc)
    simp only [h1, h2, ↓reduceDIte]
  · have hqlt : q < cend := by omega
    have h1 : ¬ (lo + q < lo + p ∨ lo + q ≥ lo + cend ∨ lo + q ≥ s.length) := by omega
    have h2 : ¬ (q < p ∨ q ≥ cend ∨ q ≥ (subSlice s lo hi).length) := by omega
    simp only [h1, h2, ↓reduceDIte]
    have hte := tokEnd_shift s lo hi q cend hle hhi (by omega) hc
    have htb := tokEnd_bounds (subSlice s lo hi) q cend (by omega) (by omega)
    have htgt := tokEnd_gt (subSlice s lo hi) q cend hqlt (by omega)
      (by rw [← hq]; exact skipSp_ne_space _ p cend (by omega) (by rw [hq]; exact hqlt))
    rw [hte]
    generalize htev : tokEnd (subSlice s lo hi) q cend = te at htb htgt ⊢
    have ht1 : ¬ (lo + te ≤ lo + q ∨ lo + te > lo + cend) := by omega
    have ht2 : ¬ (te ≤ q ∨ te > cend) := by omega
    simp only [ht1, ht2, ↓reduceDIte]
    rw [parseNat126_shift s lo hi q te hle hhi (by omega) (by omega)]
    split
    · rfl
    · exact sFieldsCount_shift s lo hi te cend (seen + 1) hle hhi htb.2 hc
termination_by cend - p

theorem sLineField_shift (s : List Nat) (lo hi p cend k : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ cend) (hc : cend ≤ hi - lo) :
    sLineField s (lo + p) (lo + cend) k = sLineField (subSlice s lo hi) p cend k := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold sLineField
  have hsp := skipSp_shift s lo hi p cend hle hhi hp hc
  have hsb := skipSp_bounds (subSlice s lo hi) p cend hp (by omega)
  rw [hsp]
  generalize hq : skipSp (subSlice s lo hi) p cend = q at hsb ⊢
  by_cases hqc : q ≥ cend
  · have h1 : lo + q < lo + p ∨ lo + q ≥ lo + cend ∨ lo + q ≥ s.length := Or.inr (Or.inl (by omega))
    have h2 : q < p ∨ q ≥ cend ∨ q ≥ (subSlice s lo hi).length := Or.inr (Or.inl hqc)
    simp only [h1, h2, ↓reduceIte]
  · have h1 : ¬ (lo + q < lo + p ∨ lo + q ≥ lo + cend ∨ lo + q ≥ s.length) := by omega
    have h2 : ¬ (q < p ∨ q ≥ cend ∨ q ≥ (subSlice s lo hi).length) := by omega
    simp only [h1, h2, ↓reduceIte]
    have hte := tokEnd_shift s lo hi q cend hle hhi (by omega) hc
    have htb := tokEnd_bounds (subSlice s lo hi) q cend (by omega) (by omega)
    rw [hte, ← byteAt_subSlice s lo hi q (by omega) hhi]
    generalize htev : tokEnd (subSlice s lo hi) q cend = te at htb ⊢
    by_cases hok : te = q + 1 ∧ byteAt (subSlice s lo hi) q = 115
    · have c1 : lo + te = lo + q + 1 ∧ byteAt (subSlice s lo hi) q = 115 := ⟨by omega, hok.2⟩
      rw [if_pos c1, if_pos hok]
      exact sFieldScan_shift s lo hi te cend k hle hhi htb.2 hc
    · have c1 : ¬ (lo + te = lo + q + 1 ∧ byteAt (subSlice s lo hi) q = 115) := by omega
      rw [if_neg c1, if_neg hok]

theorem sLineValid_shift (s : List Nat) (lo hi p cend rl : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ cend) (hc : cend ≤ hi - lo) :
    sLineValid s (lo + p) (lo + cend) rl = sLineValid (subSlice s lo hi) p cend rl := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold sLineValid
  have hsp := skipSp_shift s lo hi p cend hle hhi hp hc
  have hsb := skipSp_bounds (subSlice s lo hi) p cend hp (by omega)
  rw [hsp]
  generalize hq : skipSp (subSlice s lo hi) p cend = q at hsb ⊢
  by_cases hqc : q ≥ cend
  · have h1 : lo + q < lo + p ∨ lo + q ≥ lo + cend ∨ lo + q ≥ s.length := Or.inr (Or.inl (by omega))
    have h2 : q < p ∨ q ≥ cend ∨ q ≥ (subSlice s lo hi).length := Or.inr (Or.inl hqc)
    simp only [h1, h2, ↓reduceIte]
  · have h1 : ¬ (lo + q < lo + p ∨ lo + q ≥ lo + cend ∨ lo + q ≥ s.length) := by omega
    have h2 : ¬ (q < p ∨ q ≥ cend ∨ q ≥ (subSlice s lo hi).length) := by omega
    simp only [h1, h2, ↓reduceIte]
    have hte := tokEnd_shift s lo hi q cend hle hhi (by omega) hc
    have htb := tokEnd_bounds (subSlice s lo hi) q cend (by omega) (by omega)
    rw [hte, ← byteAt_subSlice s lo hi q (by omega) hhi]
    generalize htev : tokEnd (subSlice s lo hi) q cend = te at htb ⊢
    by_cases hbad : te ≠ q + 1 ∨ byteAt (subSlice s lo hi) q ≠ 115
    · have c1 : lo + te ≠ lo + q + 1 ∨ byteAt (subSlice s lo hi) q ≠ 115 := by omega
      simp only [c1, hbad, ↓reduceIte]
    · have c1 : ¬ (lo + te ≠ lo + q + 1 ∨ byteAt (subSlice s lo hi) q ≠ 115) := by omega
      simp only [c1, hbad, ↓reduceIte]
      rw [sFieldsCount_shift s lo hi te cend 0 hle hhi htb.2 hc,
          sFieldScan_shift s lo hi te cend 0 hle hhi htb.2 hc,
          sFieldScan_shift s lo hi te cend 1 hle hhi htb.2 hc,
          sFieldScan_shift s lo hi te cend 2 hle hhi htb.2 hc,
          sFieldScan_shift s lo hi te cend 3 hle hhi htb.2 hc,
          sFieldScan_shift s lo hi te cend 4 hle hhi htb.2 hc]

theorem qLineValid_shift (s : List Nat) (lo hi p cend : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ cend) (hc : cend ≤ hi - lo) :
    qLineValid s (lo + p) (lo + cend) = qLineValid (subSlice s lo hi) p cend := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold qLineValid
  have hsp := skipSp_shift s lo hi p cend hle hhi hp hc
  have hsb := skipSp_bounds (subSlice s lo hi) p cend hp (by omega)
  rw [hsp]
  generalize hq : skipSp (subSlice s lo hi) p cend = q at hsb ⊢
  by_cases hqc : q ≥ cend
  · have h1 : lo + q < lo + p ∨ lo + q ≥ lo + cend ∨ lo + q ≥ s.length := Or.inr (Or.inl (by omega))
    have h2 : q < p ∨ q ≥ cend ∨ q ≥ (subSlice s lo hi).length := Or.inr (Or.inl hqc)
    simp only [h1, h2, ↓reduceIte]
  · have h1 : ¬ (lo + q < lo + p ∨ lo + q ≥ lo + cend ∨ lo + q ≥ s.length) := by omega
    have h2 : ¬ (q < p ∨ q ≥ cend ∨ q ≥ (subSlice s lo hi).length) := by omega
    simp only [h1, h2, ↓reduceIte]
    have hte := tokEnd_shift s lo hi q cend hle hhi (by omega) hc
    have htb := tokEnd_bounds (subSlice s lo hi) q cend (by omega) (by omega)
    rw [hte, ← byteAt_subSlice s lo hi q (by omega) hhi]
    generalize htev : tokEnd (subSlice s lo hi) q cend = te at htb ⊢
    by_cases hok : te = q + 1 ∧ byteAt (subSlice s lo hi) q = 113
    · have c1 : lo + te = lo + q + 1 ∧ byteAt (subSlice s lo hi) q = 113 := ⟨by omega, hok.2⟩
      rw [if_pos c1, if_pos hok]
      rw [skipSp_shift s lo hi te cend hle hhi htb.2 hc]
      by_cases hr : skipSp (subSlice s lo hi) te cend ≥ cend
      · rw [if_pos (show lo + skipSp (subSlice s lo hi) te cend ≥ lo + cend by omega), if_pos hr]
      · rw [if_neg (show ¬ (lo + skipSp (subSlice s lo hi) te cend ≥ lo + cend) by omega), if_neg hr]
    · have c1 : ¬ (lo + te = lo + q + 1 ∧ byteAt (subSlice s lo hi) q = 113) := by omega
      rw [if_neg c1, if_neg hok]

/-! ## Pure-Lean mirror of `examples/arith/stream_spec.ode` -/

def lfAtR (s : List Nat) (p ed : Nat) : Nat :=
  if p ≥ ed then ed
  else if byteAt s p = 10 then p
  else lfAtR s (p + 1) ed
termination_by ed - p

def lineCendR (s : List Nat) (p ed : Nat) : Nat :=
  let lf := lfAtR s p ed
  if lf < ed ∧ lf > p ∧ byteAt s (lf - 1) = 13 then lf - 1 else lf

def lineNextR (s : List Nat) (p ed : Nat) : Nat :=
  let lf := lfAtR s p ed
  if lf < ed then lf + 1 else ed

def givenValidR (s : List Nat) (p gHi : Nat) : Nat :=
  if h1 : p ≥ gHi then 1
  else
    let cend := lineCendR s p gHi
    let nxt := lineNextR s p gHi
    if h2 : nxt ≤ p ∨ nxt > gHi ∨ cend < p ∨ cend > nxt then 0
    else if lineAsciiOk s p cend = 0 then 0
    else
      let q := skipSp s p cend
      if q ≥ cend then givenValidR s nxt gHi
      else if rLineCols s p cend = 0 then 0
      else givenValidR s nxt gHi
termination_by gHi - p
decreasing_by all_goals (simp only [nxt, cend] at h2; omega)

def rowInGivenR (s : List Nat) (gp gHi rp re : Nat) : Nat :=
  if h1 : gp ≥ gHi then 0
  else
    let cend := lineCendR s gp gHi
    let nxt := lineNextR s gp gHi
    if h2 : nxt ≤ gp ∨ nxt > gHi ∨ cend < gp ∨ cend > nxt then 0
    else
      let q := skipSp s gp cend
      if q < cend ∧ rLinesEq s gp cend s rp re = 1 then 1
      else rowInGivenR s nxt gHi rp re
termination_by gHi - gp
decreasing_by simp only [nxt, cend] at h2; omega

def proofScanR (s : List Nat) (gLo gHi p pHi phase nStarts nSteps maxCols want : Nat) : Nat :=
  if h1 : p ≥ pHi then
    if phase = 2 ∧ nStarts ≥ 1 ∧ nStarts + nSteps ≤ 256 then
      if want = 0 then 1
      else if want = 1 then nStarts
      else if want = 2 then nSteps
      else maxCols
    else 0
  else
    let cend := lineCendR s p pHi
    let nxt := lineNextR s p pHi
    if h2 : nxt ≤ p ∨ nxt > pHi ∨ cend < p ∨ cend > nxt then 0
    else if lineAsciiOk s p cend = 0 then 0
    else
      let q := skipSp s p cend
      if q < p ∨ q ≥ cend then
        proofScanR s gLo gHi nxt pHi phase nStarts nSteps maxCols want
      else if phase = 2 then 0
      else
        let te := tokEnd s q cend
        if te ≠ q + 1 then 0
        else if byteAt s q = 114 then
          if phase ≠ 0 ∨ nStarts + nSteps ≥ 256 then 0
          else
            let cols := rLineCols s p cend
            if cols = 0 then 0
            else if rowInGivenR s gLo gHi p cend = 0 then 0
            else
              let mc := if cols > maxCols then cols else maxCols
              proofScanR s gLo gHi nxt pHi 0 (nStarts + 1) nSteps mc want
        else if byteAt s q = 115 then
          if nStarts = 0 ∨ nStarts + nSteps ≥ 256 then 0
          else if sLineValid s p cend (nStarts + nSteps) = 0 then 0
          else proofScanR s gLo gHi nxt pHi 1 nStarts (nSteps + 1) maxCols want
        else if byteAt s q = 113 then
          if nStarts = 0 ∨ qLineValid s p cend = 0 then 0
          else proofScanR s gLo gHi nxt pHi 2 nStarts nSteps maxCols want
        else 0
termination_by pHi - p
decreasing_by all_goals (simp only [nxt, cend] at h2; omega)

def nthNbLineR (s : List Nat) (p pHi k : Nat) : Nat :=
  if h1 : p ≥ pHi then pHi
  else
    let cend := lineCendR s p pHi
    let nxt := lineNextR s p pHi
    if h2 : nxt ≤ p ∨ nxt > pHi ∨ cend < p ∨ cend > nxt then pHi
    else
      let q := skipSp s p cend
      if q < p ∨ q ≥ cend then nthNbLineR s nxt pHi k
      else if k = 0 then p
      else nthNbLineR s nxt pHi (k - 1)
termination_by pHi - p
decreasing_by all_goals (simp only [nxt, cend] at h2; omega)

def evalColWR (s : List Nat) (pLo pHi nStarts col row w : Nat) : Nat :=
  let lp := nthNbLineR s pLo pHi row
  if lp ≥ pHi then 0
  else
    let cend := lineCendR s lp pHi
    if cend < lp ∨ cend > pHi then 0
    else if row < nStarts then
      if w = 0 then rLineCol s lp cend col / W64 else rLineCol s lp cend col % W64
    else
      let fi := sLineField s lp cend 0
      if hfi : fi ≥ row then 0
      else
        let fa := sLineField s lp cend 1
        if fa = 0 then 0
        else
          let fj := sLineField s lp cend 2
          if hfj : fj ≥ row then 0
          else
            let fb := sLineField s lp cend 3
            if fb = 0 then 0
            else
              let fd := sLineField s lp cend 4
              if fd = 0 then 0
              else
                let vi := evalColWR s pLo pHi nStarts col fi 0 * W64 + evalColWR s pLo pHi nStarts col fi 1
                let vj := evalColWR s pLo pHi nStarts col fj 0 * W64 + evalColWR s pLo pHi nStarts col fj 1
                let mi := s126Mul fa vi
                let mj := s126Mul fb vj
                let sm := s126Add mi mj
                let fm := if col = 0 then 1 else 0
                s126DivW sm fd fm w
termination_by row
decreasing_by all_goals (first | exact Nat.lt_of_not_ge hfi | exact Nat.lt_of_not_ge hfj)

def rowUsedAfterR (s : List Nat) (pLo pHi target stepRow totalRows : Nat) : Nat :=
  if stepRow ≥ totalRows then 0
  else
    let lp := nthNbLineR s pLo pHi stepRow
    if lp ≥ pHi then 0
    else
      let cend := lineCendR s lp pHi
      if cend < lp ∨ cend > pHi then 0
      else
        let fi := sLineField s lp cend 0
        let fj := sLineField s lp cend 2
        if fi = target ∨ fj = target then 1
        else rowUsedAfterR s pLo pHi target (stepRow + 1) totalRows
termination_by totalRows - stepRow

def checkSinksColR (s : List Nat) (pLo pHi nStarts col r totalRows : Nat) : Nat :=
  if r + 1 ≥ totalRows then 1
  else if rowUsedAfterR s pLo pHi r (r + 1) totalRows = 1 then
    checkSinksColR s pLo pHi nStarts col (r + 1) totalRows
  else if evalColWR s pLo pHi nStarts col r 0 = 0 ∧ evalColWR s pLo pHi nStarts col r 1 = 0 then 0
  else checkSinksColR s pLo pHi nStarts col (r + 1) totalRows
termination_by totalRows - r

def checkColsR (s : List Nat) (pLo pHi nStarts totalRows col maxCols : Nat) : Nat :=
  if col ≥ maxCols then 1
  else if totalRows = 0 then 0
  else if checkSinksColR s pLo pHi nStarts col nStarts totalRows = 0 then 0
  else
    let vh := evalColWR s pLo pHi nStarts col (totalRows - 1) 0
    let vl := evalColWR s pLo pHi nStarts col (totalRows - 1) 1
    if col = 0 then
      if (vh = 0 ∧ vl = 0) ∨ vh ≥ W62 then 0
      else checkColsR s pLo pHi nStarts totalRows (col + 1) maxCols
    else
      if vh ≠ W62 ∨ vl ≠ 0 then 0
      else checkColsR s pLo pHi nStarts totalRows (col + 1) maxCols
termination_by maxCols - col

def refutesRange (s : List Nat) (gLo gHi pLo pHi : Nat) : Nat :=
  if givenValidR s gLo gHi = 0 then 0
  else if proofScanR s gLo gHi pLo pHi 0 0 0 0 0 = 0 then 0
  else
    let ns := proofScanR s gLo gHi pLo pHi 0 0 0 0 1
    let nt := proofScanR s gLo gHi pLo pHi 0 0 0 0 2
    let mc := proofScanR s gLo gHi pLo pHi 0 0 0 0 3
    if ns > 256 ∨ nt > 256 ∨ ns + nt > 256 ∨ mc > 1048576 then 0
    else checkColsR s pLo pHi ns (ns + nt) 0 mc

def isSepLine (s : List Nat) (p cend ch : Nat) : Nat :=
  if cend = p + 3 ∧ p + 3 ≤ s.length ∧
     byteAt s p = ch ∧ byteAt s (p + 1) = ch ∧ byteAt s (p + 2) = ch then 1 else 0

def findSepR (s : List Nat) (p ed ch : Nat) : Nat :=
  if h1 : p ≥ ed then ed
  else
    let cend := lineCendR s p ed
    let nxt := lineNextR s p ed
    if h2 : nxt ≤ p ∨ nxt > ed ∨ cend < p ∨ cend > nxt then ed
    else if isSepLine s p cend ch = 1 then p
    else findSepR s nxt ed ch
termination_by ed - p
decreasing_by simp only [nxt, cend] at h2; omega

def streamRefutesAt (s : List Nat) (pos : Nat) : Nat :=
  if h0 : pos ≥ s.length then 0
  else
    let sep := findSepR s pos s.length 45
    if h1 : sep < pos ∨ sep ≥ s.length then 0
    else
      let pLo := lineNextR s sep s.length
      if h2 : pLo ≤ sep ∨ pLo > s.length then 0
      else
        let eq := findSepR s pLo s.length 61
        if h3 : eq < pLo ∨ eq > s.length then 0
        else if refutesRange s pos sep pLo eq = 0 then 0
        else if h4 : eq ≥ s.length then 1
        else
          let nxt := lineNextR s eq s.length
          if h5 : nxt ≤ eq ∨ nxt ≥ s.length then 0
          else streamRefutesAt s nxt
termination_by s.length - pos
decreasing_by simp only [sep, pLo, eq, nxt] at h1 h2 h3 h4 h5; omega

def streamTag (s : List Nat) : List Nat :=
  [if streamRefutesAt s 0 = 1 then 1 else 0]

def verdictLine (tag : List Nat) : List Nat :=
  [if byteAt tag 0 = 1 then 49 else 48, 10]

/-! ## Range-to-sub-slice equivalence (`refutesRange = refutesBytes`) -/

theorem lfAtR_shift (s : List Nat) (lo hi p : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ hi - lo) :
    lfAtR s (lo + p) hi = lo + lfAt (subSlice s lo hi) p := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold lfAtR lfAt
  by_cases hlt : p < hi - lo
  · have h1 : ¬ (lo + p ≥ hi) := by omega
    have h2 : p < (subSlice s lo hi).length := by omega
    simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
    rw [← byteAt_subSlice s lo hi p (by omega) hhi, byteAt_eq_getElem _ _ h2]
    split
    · rfl
    · have ha : lo + p + 1 = lo + (p + 1) := by omega
      rw [ha]
      exact lfAtR_shift s lo hi (p + 1) hle hhi (by omega)
  · have h1 : lo + p ≥ hi := by omega
    have h2 : ¬ (p < (subSlice s lo hi).length) := by omega
    simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
    omega
termination_by (hi - lo) - p

theorem lineCendR_shift (s : List Nat) (lo hi p : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ hi - lo) :
    lineCendR s (lo + p) hi = lo + lineCend (subSlice s lo hi) p := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold lineCendR lineCend
  dsimp only
  rw [lfAtR_shift s lo hi p hle hhi hp]
  generalize hlf : lfAt (subSlice s lo hi) p = lf
  by_cases hlt : lf < hi - lo ∧ lf > p
  · have ha : lo + lf - 1 = lo + (lf - 1) := by omega
    rw [ha, ← byteAt_subSlice s lo hi (lf - 1) (by omega) hhi]
    by_cases hcr : byteAt (subSlice s lo hi) (lf - 1) = 13
    · have c1 : lo + lf < hi ∧ lo + lf > lo + p ∧ byteAt (subSlice s lo hi) (lf - 1) = 13 := ⟨by omega, by omega, hcr⟩
      have c2 : lf < (subSlice s lo hi).length ∧ lf > p ∧ byteAt (subSlice s lo hi) (lf - 1) = 13 := ⟨by omega, hlt.2, hcr⟩
      rw [if_pos c1, if_pos c2]
    · have c1 : ¬ (lo + lf < hi ∧ lo + lf > lo + p ∧ byteAt (subSlice s lo hi) (lf - 1) = 13) := fun ⟨_, _, h⟩ => hcr h
      have c2 : ¬ (lf < (subSlice s lo hi).length ∧ lf > p ∧ byteAt (subSlice s lo hi) (lf - 1) = 13) := fun ⟨_, _, h⟩ => hcr h
      rw [if_neg c1, if_neg c2]
  · have c1 : ¬ (lo + lf < hi ∧ lo + lf > lo + p ∧ byteAt s (lo + lf - 1) = 13) := fun ⟨h1, h2, _⟩ => hlt ⟨by omega, by omega⟩
    have c2 : ¬ (lf < (subSlice s lo hi).length ∧ lf > p ∧ byteAt (subSlice s lo hi) (lf - 1) = 13) := fun ⟨h1, h2, _⟩ => hlt ⟨by omega, h2⟩
    rw [if_neg c1, if_neg c2]

theorem lineNextR_shift (s : List Nat) (lo hi p : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ hi - lo) :
    lineNextR s (lo + p) hi = lo + lineNext (subSlice s lo hi) p := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold lineNextR lineNext
  dsimp only
  rw [lfAtR_shift s lo hi p hle hhi hp]
  have hlb := lfAt_bounds (subSlice s lo hi) p (by omega)
  generalize hlf : lfAt (subSlice s lo hi) p = lf at hlb ⊢
  by_cases hlt : lf < hi - lo
  · have c1 : lo + lf < hi := by omega
    have c2 : lf < (subSlice s lo hi).length := by omega
    simp only [c1, c2, ↓reduceIte]; omega
  · have c1 : ¬ (lo + lf < hi) := by omega
    have c2 : ¬ (lf < (subSlice s lo hi).length) := by omega
    simp only [c1, c2, ↓reduceIte]; omega

theorem givenValidR_shift (s : List Nat) (lo hi p : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ s.length) (hp : p ≤ hi - lo) :
    givenValidR s (lo + p) hi = givenValid (subSlice s lo hi) p := by
  have hlen := subSlice_length s lo hi hle hhi
  unfold givenValidR givenValid
  by_cases hlt : p < hi - lo
  · have c1 : ¬ (lo + p ≥ hi) := by omega
    have c2 : ¬ (p ≥ (subSlice s lo hi).length) := by omega
    simp only [c1, c2, ↓reduceDIte, ↓reduceIte]
    rw [lineCendR_shift s lo hi p hle hhi hp, lineNextR_shift s lo hi p hle hhi hp]
    have hlb := line_bounds (subSlice s lo hi) p (by omega)
    generalize hce : lineCend (subSlice s lo hi) p = ce at hlb ⊢
    generalize hnx : lineNext (subSlice s lo hi) p = nx at hlb ⊢
    have b1 : ¬ (lo + nx ≤ lo + p ∨ lo + nx > hi ∨ lo + ce < lo + p ∨ lo + ce > lo + nx) := by omega
    have b2 : ¬ (nx ≤ p ∨ nx > (subSlice s lo hi).length ∨ ce < p ∨ ce > nx) := by omega
    simp only [b1, b2, ↓reduceDIte, ↓reduceIte]
    rw [lineAsciiOk_shift s lo hi p ce hle hhi hlb.2.2.1 (by omega)]
    split
    · rfl
    · rw [skipSp_shift s lo hi p ce hle hhi hlb.2.2.1 (by omega)]
      by_cases hqc : skipSp (subSlice s lo hi) p ce ≥ ce
      · simp only [show lo + skipSp (subSlice s lo hi) p ce ≥ lo + ce by omega, hqc, ↓reduceIte]
        exact givenValidR_shift s lo hi nx hle hhi (by omega)
      · simp only [show ¬ (lo + skipSp (subSlice s lo hi) p ce ≥ lo + ce) by omega, hqc, ↓reduceIte]
        rw [rLineCols_shift s lo hi p ce hle hhi hlb.2.2.1 (by omega)]
        split
        · rfl
        · exact givenValidR_shift s lo hi nx hle hhi (by omega)
  · have c1 : lo + p ≥ hi := by omega
    have c2 : p ≥ (subSlice s lo hi).length := by omega
    simp only [c1, c2, ↓reduceDIte, ↓reduceIte]
termination_by (hi - lo) - p

theorem rowInGivenR_shift (s : List Nat) (gLo gHi pLo pHi gp rp re : Nat)
    (hg : gLo ≤ gHi) (hgh : gHi ≤ s.length) (hp : pLo ≤ pHi) (hph : pHi ≤ s.length)
    (hgp : gp ≤ gHi - gLo) (hrp : rp ≤ re) (hre : re ≤ pHi - pLo) :
    rowInGivenR s (gLo + gp) gHi (pLo + rp) (pLo + re) =
      rowInGiven (subSlice s gLo gHi) gp (subSlice s pLo pHi) rp re := by
  have hgl := subSlice_length s gLo gHi hg hgh
  unfold rowInGivenR rowInGiven
  by_cases hlt : gp < gHi - gLo
  · have c1 : ¬ (gLo + gp ≥ gHi) := by omega
    have c2 : ¬ (gp ≥ (subSlice s gLo gHi).length) := by omega
    simp only [c1, c2, ↓reduceDIte, ↓reduceIte]
    rw [lineCendR_shift s gLo gHi gp hg hgh hgp, lineNextR_shift s gLo gHi gp hg hgh hgp]
    have hlb := line_bounds (subSlice s gLo gHi) gp (by omega)
    generalize hce : lineCend (subSlice s gLo gHi) gp = ce at hlb ⊢
    generalize hnx : lineNext (subSlice s gLo gHi) gp = nx at hlb ⊢
    have b1 : ¬ (gLo + nx ≤ gLo + gp ∨ gLo + nx > gHi ∨ gLo + ce < gLo + gp ∨ gLo + ce > gLo + nx) := by omega
    have b2 : ¬ (nx ≤ gp ∨ nx > (subSlice s gLo gHi).length ∨ ce < gp ∨ ce > nx) := by omega
    simp only [b1, b2, ↓reduceDIte, ↓reduceIte]
    rw [skipSp_shift s gLo gHi gp ce hg hgh hlb.2.2.1 (by omega),
        rLinesEq_shift s gLo gHi pLo pHi gp ce rp re hg hgh hp hph hlb.2.2.1 (by omega) hrp hre]
    by_cases hhit : skipSp (subSlice s gLo gHi) gp ce < ce ∧
                    rLinesEq (subSlice s gLo gHi) gp ce (subSlice s pLo pHi) rp re = 1
    · have k1 : gLo + skipSp (subSlice s gLo gHi) gp ce < gLo + ce ∧
                rLinesEq (subSlice s gLo gHi) gp ce (subSlice s pLo pHi) rp re = 1 := ⟨by omega, hhit.2⟩
      rw [if_pos k1, if_pos hhit]
    · have k1 : ¬ (gLo + skipSp (subSlice s gLo gHi) gp ce < gLo + ce ∧
                   rLinesEq (subSlice s gLo gHi) gp ce (subSlice s pLo pHi) rp re = 1) := fun ⟨h1, h2⟩ => hhit ⟨by omega, h2⟩
      rw [if_neg k1, if_neg hhit]
      exact rowInGivenR_shift s gLo gHi pLo pHi nx rp re hg hgh hp hph (by omega) hrp hre
  · have c1 : gLo + gp ≥ gHi := by omega
    have c2 : gp ≥ (subSlice s gLo gHi).length := by omega
    simp only [c1, c2, ↓reduceDIte, ↓reduceIte]
termination_by (gHi - gLo) - gp

theorem proofScanR_shift (s : List Nat) (gLo gHi pLo pHi p ph ns nt mc want : Nat)
    (hg : gLo ≤ gHi) (hgh : gHi ≤ s.length) (hp : pLo ≤ pHi) (hph : pHi ≤ s.length)
    (hpLe : p ≤ pHi - pLo) :
    proofScanR s gLo gHi (pLo + p) pHi ph ns nt mc want =
      proofScan (subSlice s gLo gHi) (subSlice s pLo pHi) p ph ns nt mc want := by
  have hpl := subSlice_length s pLo pHi hp hph
  unfold proofScanR proofScan
  by_cases hlt : p < pHi - pLo
  · have c1 : ¬ (pLo + p ≥ pHi) := by omega
    have c2 : ¬ (p ≥ (subSlice s pLo pHi).length) := by omega
    rw [dif_neg c1, dif_neg c2]
    dsimp only
    rw [lineCendR_shift s pLo pHi p hp hph hpLe, lineNextR_shift s pLo pHi p hp hph hpLe]
    have hlb := line_bounds (subSlice s pLo pHi) p (by omega)
    generalize hce : lineCend (subSlice s pLo pHi) p = ce at hlb ⊢
    generalize hnx : lineNext (subSlice s pLo pHi) p = nx at hlb ⊢
    have b1 : ¬ (pLo + nx ≤ pLo + p ∨ pLo + nx > pHi ∨ pLo + ce < pLo + p ∨ pLo + ce > pLo + nx) := by omega
    have b2 : ¬ (nx ≤ p ∨ nx > (subSlice s pLo pHi).length ∨ ce < p ∨ ce > nx) := by omega
    rw [dif_neg b1, dif_neg b2]
    rw [lineAsciiOk_shift s pLo pHi p ce hp hph hlb.2.2.1 (by omega)]
    by_cases hasc : lineAsciiOk (subSlice s pLo pHi) p ce = 0
    · rw [if_pos hasc, if_pos hasc]
    · rw [if_neg hasc, if_neg hasc]
      rw [skipSp_shift s pLo pHi p ce hp hph hlb.2.2.1 (by omega)]
      have hsb := skipSp_bounds (subSlice s pLo pHi) p ce hlb.2.2.1 (by omega)
      generalize hq : skipSp (subSlice s pLo pHi) p ce = q at hsb ⊢
      by_cases hblank : q < p ∨ q ≥ ce
      · have k1 : pLo + q < pLo + p ∨ pLo + q ≥ pLo + ce := by omega
        rw [if_pos k1, if_pos hblank]
        exact proofScanR_shift s gLo gHi pLo pHi nx ph ns nt mc want hg hgh hp hph (by omega)
      · have k1 : ¬ (pLo + q < pLo + p ∨ pLo + q ≥ pLo + ce) := by omega
        rw [if_neg k1, if_neg hblank]
        by_cases hph2 : ph = 2
        · rw [if_pos hph2, if_pos hph2]
        · rw [if_neg hph2, if_neg hph2]
          rw [tokEnd_shift s pLo pHi q ce hp hph (by omega) (by omega)]
          generalize htev : tokEnd (subSlice s pLo pHi) q ce = te
          by_cases hte1 : te ≠ q + 1
          · have k2 : pLo + te ≠ pLo + q + 1 := by omega
            rw [if_pos k2, if_pos hte1]
          · have k2 : ¬ (pLo + te ≠ pLo + q + 1) := by omega
            rw [if_neg k2, if_neg hte1]
            rw [← byteAt_subSlice s pLo pHi q (by omega) hph]
            by_cases hr : byteAt (subSlice s pLo pHi) q = 114
            · rw [if_pos hr, if_pos hr]
              by_cases hbad : ph ≠ 0 ∨ ns + nt ≥ 256
              · rw [if_pos hbad, if_pos hbad]
              · rw [if_neg hbad, if_neg hbad]
                rw [rLineCols_shift s pLo pHi p ce hp hph hlb.2.2.1 (by omega)]
                by_cases hcol0 : rLineCols (subSlice s pLo pHi) p ce = 0
                · rw [if_pos hcol0, if_pos hcol0]
                · rw [if_neg hcol0, if_neg hcol0]
                  have h0 : gLo + 0 = gLo := by omega
                  have hrig := rowInGivenR_shift s gLo gHi pLo pHi 0 p ce hg hgh hp hph (by omega) hlb.2.2.1 (by omega)
                  rw [h0] at hrig; rw [hrig]
                  by_cases hing : rowInGiven (subSlice s gLo gHi) 0 (subSlice s pLo pHi) p ce = 0
                  · rw [if_pos hing, if_pos hing]
                  · rw [if_neg hing, if_neg hing]
                    exact proofScanR_shift s gLo gHi pLo pHi nx 0 (ns + 1) nt _ want hg hgh hp hph (by omega)
            · rw [if_neg hr, if_neg hr]
              by_cases hs : byteAt (subSlice s pLo pHi) q = 115
              · rw [if_pos hs, if_pos hs]
                by_cases hbad : ns = 0 ∨ ns + nt ≥ 256
                · rw [if_pos hbad, if_pos hbad]
                · rw [if_neg hbad, if_neg hbad]
                  rw [sLineValid_shift s pLo pHi p ce (ns + nt) hp hph hlb.2.2.1 (by omega)]
                  by_cases hsv : sLineValid (subSlice s pLo pHi) p ce (ns + nt) = 0
                  · rw [if_pos hsv, if_pos hsv]
                  · rw [if_neg hsv, if_neg hsv]
                    exact proofScanR_shift s gLo gHi pLo pHi nx 1 ns (nt + 1) mc want hg hgh hp hph (by omega)
              · rw [if_neg hs, if_neg hs]
                by_cases hq113 : byteAt (subSlice s pLo pHi) q = 113
                · rw [if_pos hq113, if_pos hq113]
                  rw [qLineValid_shift s pLo pHi p ce hp hph hlb.2.2.1 (by omega)]
                  by_cases hqv : ns = 0 ∨ qLineValid (subSlice s pLo pHi) p ce = 0
                  · rw [if_pos hqv, if_pos hqv]
                  · rw [if_neg hqv, if_neg hqv]
                    exact proofScanR_shift s gLo gHi pLo pHi nx 2 ns nt mc want hg hgh hp hph (by omega)
                · rw [if_neg hq113, if_neg hq113]
  · have c1 : pLo + p ≥ pHi := by omega
    have c2 : p ≥ (subSlice s pLo pHi).length := by omega
    rw [dif_pos c1, dif_pos c2]
termination_by (pHi - pLo) - p

theorem nthNbLineR_shift (s : List Nat) (pLo pHi p k : Nat)
    (hp : pLo ≤ pHi) (hph : pHi ≤ s.length) (hpLe : p ≤ pHi - pLo) :
    nthNbLineR s (pLo + p) pHi k = pLo + nthNbLine (subSlice s pLo pHi) p k := by
  have hpl := subSlice_length s pLo pHi hp hph
  unfold nthNbLineR nthNbLine
  by_cases hlt : p < pHi - pLo
  · have c1 : ¬ (pLo + p ≥ pHi) := by omega
    have c2 : ¬ (p ≥ (subSlice s pLo pHi).length) := by omega
    simp only [c1, c2, ↓reduceDIte]
    rw [lineCendR_shift s pLo pHi p hp hph hpLe, lineNextR_shift s pLo pHi p hp hph hpLe]
    have hlb := line_bounds (subSlice s pLo pHi) p (by omega)
    generalize hce : lineCend (subSlice s pLo pHi) p = ce at hlb ⊢
    generalize hnx : lineNext (subSlice s pLo pHi) p = nx at hlb ⊢
    have b1 : ¬ (pLo + nx ≤ pLo + p ∨ pLo + nx > pHi ∨ pLo + ce < pLo + p ∨ pLo + ce > pLo + nx) := by omega
    have b2 : ¬ (nx ≤ p ∨ nx > (subSlice s pLo pHi).length ∨ ce < p ∨ ce > nx) := by omega
    simp only [b1, b2, ↓reduceDIte]
    rw [skipSp_shift s pLo pHi p ce hp hph hlb.2.2.1 (by omega)]
    generalize hq : skipSp (subSlice s pLo pHi) p ce = q
    by_cases hblank : q < p ∨ q ≥ ce
    · have k1 : pLo + q < pLo + p ∨ pLo + q ≥ pLo + ce := by omega
      simp only [k1, hblank, ↓reduceIte]
      exact nthNbLineR_shift s pLo pHi nx k hp hph (by omega)
    · have k1 : ¬ (pLo + q < pLo + p ∨ pLo + q ≥ pLo + ce) := by omega
      simp only [k1, hblank, ↓reduceIte]
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte]
      · simp only [hk0, ↓reduceIte]
        exact nthNbLineR_shift s pLo pHi nx (k - 1) hp hph (by omega)
  · have c1 : pLo + p ≥ pHi := by omega
    have c2 : p ≥ (subSlice s pLo pHi).length := by omega
    simp only [c1, c2, ↓reduceDIte]; omega
termination_by (pHi - pLo) - p

theorem evalColWR_shift (s : List Nat) (pLo pHi nStarts col row w : Nat)
    (hp : pLo ≤ pHi) (hph : pHi ≤ s.length) :
    evalColWR s pLo pHi nStarts col row w = evalColW (subSlice s pLo pHi) nStarts col row w := by
  have hpl := subSlice_length s pLo pHi hp hph
  unfold evalColWR evalColW
  dsimp only
  have h0 : pLo + 0 = pLo := by omega
  have hnb := nthNbLineR_shift s pLo pHi 0 row hp hph (by omega)
  rw [h0] at hnb; rw [hnb]
  generalize hlp : nthNbLine (subSlice s pLo pHi) 0 row = lp
  by_cases hge : lp ≥ pHi - pLo
  · have c1 : pLo + lp ≥ pHi := by omega
    have c2 : lp ≥ (subSlice s pLo pHi).length := by omega
    simp only [c1, c2, ↓reduceIte]
  · have c1 : ¬ (pLo + lp ≥ pHi) := by omega
    have c2 : ¬ (lp ≥ (subSlice s pLo pHi).length) := by omega
    simp only [c1, c2, ↓reduceIte]
    rw [lineCendR_shift s pLo pHi lp hp hph (by omega)]
    have hlb := line_bounds (subSlice s pLo pHi) lp (by omega)
    generalize hce : lineCend (subSlice s pLo pHi) lp = ce at hlb ⊢
    have b1 : ¬ (pLo + ce < pLo + lp ∨ pLo + ce > pHi) := by omega
    have b2 : ¬ (ce < lp ∨ ce > (subSlice s pLo pHi).length) := by omega
    simp only [b1, b2, ↓reduceIte]
    by_cases hlt : row < nStarts
    · simp only [hlt, ↓reduceIte, rLineCol_shift s pLo pHi lp ce col hp hph hlb.2.2.1 (by omega)]
    · simp only [hlt, ↓reduceIte,
                 sLineField_shift s pLo pHi lp ce 0 hp hph hlb.2.2.1 (by omega),
                 sLineField_shift s pLo pHi lp ce 1 hp hph hlb.2.2.1 (by omega),
                 sLineField_shift s pLo pHi lp ce 2 hp hph hlb.2.2.1 (by omega),
                 sLineField_shift s pLo pHi lp ce 3 hp hph hlb.2.2.1 (by omega),
                 sLineField_shift s pLo pHi lp ce 4 hp hph hlb.2.2.1 (by omega)]
      generalize hfi : sLineField (subSlice s pLo pHi) lp ce 0 = fi
      generalize hfa : sLineField (subSlice s pLo pHi) lp ce 1 = fa
      generalize hfj : sLineField (subSlice s pLo pHi) lp ce 2 = fj
      generalize hfb : sLineField (subSlice s pLo pHi) lp ce 3 = fb
      generalize hfd : sLineField (subSlice s pLo pHi) lp ce 4 = fd
      by_cases hfi0 : fi ≥ row
      · simp only [hfi0, ↓reduceDIte, ↓reduceIte]
      · simp only [hfi0, ↓reduceDIte, ↓reduceIte]
        by_cases hfa0 : fa = 0
        · simp only [hfa0, ↓reduceIte]
        · simp only [hfa0, ↓reduceIte]
          by_cases hfj0 : fj ≥ row
          · simp only [hfj0, ↓reduceDIte, ↓reduceIte]
          · simp only [hfj0, ↓reduceDIte, ↓reduceIte]
            by_cases hfb0 : fb = 0
            · simp only [hfb0, ↓reduceIte]
            · simp only [hfb0, ↓reduceIte]
              by_cases hfd0 : fd = 0
              · simp only [hfd0, ↓reduceIte]
              · simp only [hfd0, ↓reduceIte]
                rw [evalColWR_shift s pLo pHi nStarts col fi 0 hp hph,
                    evalColWR_shift s pLo pHi nStarts col fi 1 hp hph,
                    evalColWR_shift s pLo pHi nStarts col fj 0 hp hph,
                    evalColWR_shift s pLo pHi nStarts col fj 1 hp hph]
termination_by row

theorem rowUsedAfterR_shift (s : List Nat) (pLo pHi target stepRow totalRows : Nat)
    (hp : pLo ≤ pHi) (hph : pHi ≤ s.length) :
    rowUsedAfterR s pLo pHi target stepRow totalRows =
      rowUsedAfter (subSlice s pLo pHi) target stepRow totalRows := by
  have hpl := subSlice_length s pLo pHi hp hph
  unfold rowUsedAfterR rowUsedAfter
  by_cases hlt : stepRow < totalRows
  · have c1 : ¬ (stepRow ≥ totalRows) := by omega
    rw [if_neg c1, dif_neg c1]
    dsimp only
    have h0 : pLo + 0 = pLo := by omega
    have hnb := nthNbLineR_shift s pLo pHi 0 stepRow hp hph (by omega)
    rw [h0] at hnb; rw [hnb]
    generalize hlp : nthNbLine (subSlice s pLo pHi) 0 stepRow = lp
    by_cases hge : lp ≥ pHi - pLo
    · have k1 : pLo + lp ≥ pHi := by omega
      have k2 : lp ≥ (subSlice s pLo pHi).length := by omega
      rw [if_pos k1, if_pos k2]
    · have k1 : ¬ (pLo + lp ≥ pHi) := by omega
      have k2 : ¬ (lp ≥ (subSlice s pLo pHi).length) := by omega
      rw [if_neg k1, if_neg k2]
      rw [lineCendR_shift s pLo pHi lp hp hph (by omega)]
      have hlb := line_bounds (subSlice s pLo pHi) lp (by omega)
      generalize hce : lineCend (subSlice s pLo pHi) lp = ce at hlb ⊢
      have b1 : ¬ (pLo + ce < pLo + lp ∨ pLo + ce > pHi) := by omega
      have b2 : ¬ (ce < lp ∨ ce > (subSlice s pLo pHi).length) := by omega
      rw [if_neg b1, if_neg b2]
      rw [sLineField_shift s pLo pHi lp ce 0 hp hph hlb.2.2.1 (by omega),
          sLineField_shift s pLo pHi lp ce 2 hp hph hlb.2.2.1 (by omega)]
      split
      · rfl
      · exact rowUsedAfterR_shift s pLo pHi target (stepRow + 1) totalRows hp hph
  · have c1 : stepRow ≥ totalRows := by omega
    rw [if_pos c1, dif_pos c1]
termination_by totalRows - stepRow

theorem checkSinksColR_shift (s : List Nat) (pLo pHi nStarts col r totalRows : Nat)
    (hp : pLo ≤ pHi) (hph : pHi ≤ s.length) :
    checkSinksColR s pLo pHi nStarts col r totalRows =
      checkSinksCol (subSlice s pLo pHi) nStarts col r totalRows := by
  unfold checkSinksColR checkSinksCol
  by_cases hdone : r + 1 ≥ totalRows
  · rw [if_pos hdone, dif_pos hdone]
  · rw [if_neg hdone, dif_neg hdone]
    rw [rowUsedAfterR_shift s pLo pHi r (r + 1) totalRows hp hph,
        evalColWR_shift s pLo pHi nStarts col r 0 hp hph,
        evalColWR_shift s pLo pHi nStarts col r 1 hp hph]
    split
    · exact checkSinksColR_shift s pLo pHi nStarts col (r + 1) totalRows hp hph
    · split
      · rfl
      · exact checkSinksColR_shift s pLo pHi nStarts col (r + 1) totalRows hp hph
termination_by totalRows - r

theorem checkColsR_shift (s : List Nat) (pLo pHi nStarts totalRows col maxCols : Nat)
    (hp : pLo ≤ pHi) (hph : pHi ≤ s.length) :
    checkColsR s pLo pHi nStarts totalRows col maxCols =
      checkCols (subSlice s pLo pHi) nStarts totalRows col maxCols := by
  unfold checkColsR checkCols
  by_cases hdone : col ≥ maxCols
  · rw [if_pos hdone, dif_pos hdone]
  · rw [if_neg hdone, dif_neg hdone]
    split
    · rfl
    · rw [checkSinksColR_shift s pLo pHi nStarts col nStarts totalRows hp hph]
      split
      · rfl
      · dsimp only
        rw [evalColWR_shift s pLo pHi nStarts col (totalRows - 1) 0 hp hph,
            evalColWR_shift s pLo pHi nStarts col (totalRows - 1) 1 hp hph]
        split
        · split
          · rfl
          · exact checkColsR_shift s pLo pHi nStarts totalRows (col + 1) maxCols hp hph
        · split
          · rfl
          · exact checkColsR_shift s pLo pHi nStarts totalRows (col + 1) maxCols hp hph
termination_by maxCols - col

theorem refutesRange_eq_refutesBytes (s : List Nat) (gLo gHi pLo pHi : Nat)
    (hg : gLo ≤ gHi) (hgh : gHi ≤ s.length) (hp : pLo ≤ pHi) (hph : pHi ≤ s.length) :
    refutesRange s gLo gHi pLo pHi =
      refutesBytes (subSlice s gLo gHi) (subSlice s pLo pHi) := by
  unfold refutesRange refutesBytes
  dsimp only
  have h0g : gLo + 0 = gLo := by omega
  have h0p : pLo + 0 = pLo := by omega
  have hgv := givenValidR_shift s gLo gHi 0 hg hgh (by omega)
  rw [h0g] at hgv; rw [hgv]
  have hps0 := proofScanR_shift s gLo gHi pLo pHi 0 0 0 0 0 0 hg hgh hp hph (by omega)
  have hps1 := proofScanR_shift s gLo gHi pLo pHi 0 0 0 0 0 1 hg hgh hp hph (by omega)
  have hps2 := proofScanR_shift s gLo gHi pLo pHi 0 0 0 0 0 2 hg hgh hp hph (by omega)
  have hps3 := proofScanR_shift s gLo gHi pLo pHi 0 0 0 0 0 3 hg hgh hp hph (by omega)
  rw [h0p] at hps0 hps1 hps2 hps3
  rw [hps0, hps1, hps2, hps3]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact checkColsR_shift s pLo pHi _ _ 0 _ hp hph

/-! ## Independent stream decoder & end-to-end stream soundness theorem -/

private theorem checkCols_zero_or_one (s : List Nat) (ns tr col mc : Nat) :
    checkCols s ns tr col mc = 0 ∨ checkCols s ns tr col mc = 1 := by
  unfold checkCols
  by_cases hdone : col ≥ mc
  · rw [dif_pos hdone]; exact Or.inr rfl
  · rw [dif_neg hdone]
    by_cases htr : tr = 0
    · rw [if_pos htr]; exact Or.inl rfl
    · rw [if_neg htr]
      by_cases hsk : checkSinksCol s ns col ns tr = 0
      · rw [if_pos hsk]; exact Or.inl rfl
      · rw [if_neg hsk]
        dsimp only
        by_cases hc0 : col = 0
        · rw [if_pos hc0]
          by_cases hbad : (evalColW s ns col (tr - 1) 0 = 0 ∧ evalColW s ns col (tr - 1) 1 = 0) ∨
                          evalColW s ns col (tr - 1) 0 ≥ W62
          · rw [if_pos hbad]; exact Or.inl rfl
          · rw [if_neg hbad]; exact checkCols_zero_or_one s ns tr (col + 1) mc
        · rw [if_neg hc0]
          by_cases hbad : evalColW s ns col (tr - 1) 0 ≠ W62 ∨ evalColW s ns col (tr - 1) 1 ≠ 0
          · rw [if_pos hbad]; exact Or.inl rfl
          · rw [if_neg hbad]; exact checkCols_zero_or_one s ns tr (col + 1) mc
termination_by mc - col

def parseStreamAt (s : List Nat) (pos : Nat) : Option (List (List Nat × List Nat)) :=
  if _h0 : pos ≥ s.length then none
  else
    let sep := findSepR s pos s.length 45
    if h1 : sep < pos ∨ sep ≥ s.length then none
    else
      let pLo := lineNextR s sep s.length
      if h2 : pLo ≤ sep ∨ pLo > s.length then none
      else
        let eq := findSepR s pLo s.length 61
        if h3 : eq < pLo ∨ eq > s.length then none
        else
          let pair := (subSlice s pos sep, subSlice s pLo eq)
          if h4 : eq ≥ s.length then some [pair]
          else
            let nxt := lineNextR s eq s.length
            if h5 : nxt ≤ eq ∨ nxt ≥ s.length then none
            else
              match parseStreamAt s nxt with
              | none => none
              | some rest => some (pair :: rest)
termination_by s.length - pos
decreasing_by simp only [sep, pLo, eq, nxt] at h1 h2 h3 h4 h5; omega

def parseStream (s : List Nat) : Option (List (List Nat × List Nat)) :=
  parseStreamAt s 0

theorem streamRefutesAt_sound (s : List Nat) (pos : Nat)
    (h : streamRefutesAt s pos = 1) :
    ∃ groups, parseStreamAt s pos = some groups ∧ groups ≠ [] ∧
      ∀ pair ∈ groups,
        ∃ gs starts steps,
          parseGiven pair.1 = some gs ∧
          parseProof pair.2 = some (starts, steps) ∧
          Ode.Arithmetic.refutes gs starts steps = true ∧
          (∀ v : Nat → Int, ¬ ∀ r ∈ gs, r.holds v) := by
  unfold streamRefutesAt at h
  unfold parseStreamAt
  by_cases hge : pos ≥ s.length
  · rw [dif_pos hge] at h; omega
  · rw [dif_neg hge] at h ⊢
    generalize hsepv : findSepR s pos s.length 45 = sep at h ⊢
    by_cases hsep : sep < pos ∨ sep ≥ s.length
    · rw [dif_pos hsep] at h; omega
    · rw [dif_neg hsep] at h ⊢
      generalize hplov : lineNextR s sep s.length = pLo at h ⊢
      by_cases hplo : pLo ≤ sep ∨ pLo > s.length
      · rw [dif_pos hplo] at h; omega
      · rw [dif_neg hplo] at h ⊢
        generalize heqv : findSepR s pLo s.length 61 = eq at h ⊢
        by_cases heq : eq < pLo ∨ eq > s.length
        · rw [dif_pos heq] at h; omega
        · rw [dif_neg heq] at h ⊢
          by_cases hrr : refutesRange s pos sep pLo eq = 0
          · rw [if_pos hrr] at h; omega
          · rw [if_neg hrr] at h
            have hrb : refutesBytes (subSlice s pos sep) (subSlice s pLo eq) = 1 := by
              have hsh := refutesRange_eq_refutesBytes s pos sep pLo eq
                (by omega) (by omega) (by omega) (by omega)
              rw [← hsh]
              have h01 : refutesRange s pos sep pLo eq = 0 ∨ refutesRange s pos sep pLo eq = 1 := by
                rw [hsh]
                unfold refutesBytes
                dsimp only
                split
                · left; rfl
                · split
                  · left; rfl
                  · split
                    · left; rfl
                    · exact checkCols_zero_or_one _ _ _ _ _
              omega
            have hpair := refutesBytes_sound hrb
            by_cases hend : eq ≥ s.length
            · rw [dif_pos hend]
              refine ⟨[(subSlice s pos sep, subSlice s pLo eq)], rfl, by simp, ?_⟩
              intro pair hmem
              simp only [List.mem_singleton] at hmem
              subst hmem
              exact hpair
            · rw [dif_neg hend] at h ⊢
              dsimp only at h ⊢
              generalize hnxtv : lineNextR s eq s.length = nxt at h ⊢
              by_cases hnxt : nxt ≤ eq ∨ nxt ≥ s.length
              · rw [dif_pos hnxt] at h; omega
              · rw [dif_neg hnxt] at h ⊢
                obtain ⟨rest, hrest, _, hrest_ok⟩ := streamRefutesAt_sound s nxt h
                rw [hrest]
                refine ⟨(subSlice s pos sep, subSlice s pLo eq) :: rest, rfl, by simp, ?_⟩
                intro pair hmem
                cases List.mem_cons.mp hmem with
                | inl he => subst he; exact hpair
                | inr hr => exact hrest_ok pair hr
termination_by s.length - pos

theorem verdictLine_sound (s : List Nat)
    (h : verdictLine (streamTag s) = [49, 10]) :
    ∃ groups, parseStream s = some groups ∧ groups ≠ [] ∧
      ∀ pair ∈ groups,
        ∃ gs starts steps,
          parseGiven pair.1 = some gs ∧
          parseProof pair.2 = some (starts, steps) ∧
          Ode.Arithmetic.refutes gs starts steps = true ∧
          (∀ v : Nat → Int, ¬ ∀ r ∈ gs, r.holds v) := by
  unfold verdictLine streamTag byteAt at h
  have h1 : streamRefutesAt s 0 = 1 := by
    by_cases hsr : streamRefutesAt s 0 = 1
    · exact hsr
    · simp [hsr] at h
  exact streamRefutesAt_sound s 0 h1

end ArithStream
