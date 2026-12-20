import Arith256Spec

/-!
# Soundness of 254-bit Biased Signed Arithmetic and Token Parsers

Proves that every 254-bit arithmetic operation in `Arith256Spec` (`s254AddH`, `s254MulH`,
`s254DivH`) and every decimal/hex/signed token parser matches exact mathematical `Int`/`Nat`
arithmetic whenever it does not return its overflow/error sentinel.
-/

namespace Arith256Math
open Arith256Spec

abbrev P254 : Nat := B126 * P128 -- 2^254

theorem hB126_eq : B126 = 2 * B125 := rfl
theorem hP127_eq : P127 = 2 * B126 := rfl
theorem hP128_eq : P128 = 2 * P127 := rfl
theorem hB3x126_eq : B3x126 = 3 * B126 := rfl
theorem hB126m1_eq : B126m1 + 1 = B126 := rfl
theorem hB125_pos : 0 < B125 := by decide
theorem hB126_pos : 0 < B126 := by decide
theorem hP127_pos : 0 < P127 := by decide
theorem hP128_pos : 0 < P128 := by decide
theorem hP253_eq : B125 * P128 = 2 ^ 253 := by
  have h1 : B125 = 2 ^ 125 := by decide
  have h2 : P128 = 2 ^ 128 := by decide
  rw [h1, h2, ← Nat.pow_add]
theorem hP254_eq : P254 = 2 ^ 254 := by
  unfold P254
  rw [hB126_eq, Nat.mul_assoc, hP253_eq, Nat.mul_comm, ← Nat.pow_succ]

/-- Combine two 128-bit halves `(hi, lo)` into `hi * 2^128 + lo`. -/
def u254 (hi lo : Nat) : Nat := hi * P128 + lo

theorem u254_lt_iff {h1 l1 h2 l2 : Nat} (hl1 : l1 < P128) (hl2 : l2 < P128) :
    u254 h1 l1 < u254 h2 l2 ↔ h1 < h2 ∨ (h1 = h2 ∧ l1 < l2) := by
  unfold u254
  constructor
  · intro h
    by_cases hlt : h1 < h2
    · exact Or.inl hlt
    · by_cases heq : h1 = h2
      · subst heq; exact Or.inr ⟨rfl, by omega⟩
      · have hgt : h2 + 1 ≤ h1 := by omega
        have hmul : (h2 + 1) * P128 ≤ h1 * P128 := Nat.mul_le_mul_right P128 hgt
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  · intro h
    rcases h with hlt | ⟨rfl, hlt⟩
    · have hle : h1 + 1 ≤ h2 := hlt
      have hmul : (h1 + 1) * P128 ≤ h2 * P128 := Nat.mul_le_mul_right P128 hle
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    · omega

theorem u254_ge_iff {h1 l1 h2 l2 : Nat} (hl1 : l1 < P128) (hl2 : l2 < P128) :
    u254 h1 l1 ≥ u254 h2 l2 ↔ h1 > h2 ∨ (h1 = h2 ∧ l1 ≥ l2) := by
  have h := u254_lt_iff (h1 := h1) (h2 := h2) hl1 hl2
  constructor
  · intro hge
    by_cases hgt : h1 > h2
    · exact Or.inl hgt
    · by_cases heq : h1 = h2
      · subst heq; exact Or.inr ⟨rfl, by unfold u254 at hge; omega⟩
      · exact absurd (h.mpr (Or.inl (by omega))) (by omega)
  · intro hdisj
    have hnot : ¬ (h1 < h2 ∨ (h1 = h2 ∧ l1 < l2)) := by omega
    have hnot' := mt h.mp hnot; omega

theorem u254_inj {h1 l1 h2 l2 : Nat} (hl1 : l1 < P128) (hl2 : l2 < P128)
    (heq : u254 h1 l1 = u254 h2 l2) : h1 = h2 ∧ l1 = l2 := by
  have ha := mt (u254_lt_iff (h1 := h1) (h2 := h2) hl1 hl2).mpr (by omega : ¬ u254 h1 l1 < u254 h2 l2)
  have hb := mt (u254_lt_iff (h1 := h2) (h2 := h1) hl2 hl1).mpr (by omega : ¬ u254 h2 l2 < u254 h1 l1)
  omega

theorem u254_zero : u254 0 0 = 0 := by unfold u254; rw [Nat.zero_mul]

theorem u254_lt_P254 {h l : Nat} (hh : h < B126) (hl : l < P128) : u254 h l < P254 := by
  have := (u254_lt_iff hl hP128_pos).mpr (Or.inl hh)
  simpa [u254, P254] using this

theorem u254_hi_lt_of_lt {h l k : Nat} (hlt : u254 h l < k * P128) : h < k :=
  Nat.lt_of_not_ge fun hge => by
    have : k * P128 ≤ h * P128 := Nat.mul_le_mul_right P128 hge
    unfold u254 at hlt; omega

theorem u254_sub_B126 {h l : Nat} (hh : h ≥ B126) :
    (u254 h l : Int) - (P254 : Int) = (u254 (h - B126) l : Int) := by
  unfold u254 P254
  have hmul : (h - B126) * P128 + B126 * P128 = h * P128 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hh]
  omega

/-- Decode a biased 254-bit pair `(hi, lo)` representing `v + 2^254` for `v ∈ (-2^254, 2^254)`. -/
def decode254 (hi lo : Nat) : Option Int :=
  if hi = 0 ∧ lo = 0 then none
  else if hi < P127 ∧ lo < P128 then some ((u254 hi lo : Int) - (P254 : Int))
  else none

theorem decode254_zero : decode254 B126 0 = some 0 := by
  unfold decode254 u254 P254
  have h1 : B126 ≠ 0 := Nat.ne_of_gt hB126_pos
  have h2 : B126 < P127 := by have := hP127_eq; have := hB126_pos; omega
  have h3 : 0 < P128 := hP128_pos
  simp [h1, h2, h3]

theorem decode254_none_zero : decode254 0 0 = none := by simp [decode254]

theorem decode254_elim {hi lo : Nat} {v : Int} (h : decode254 hi lo = some v) :
    ¬(hi = 0 ∧ lo = 0) ∧ hi < P127 ∧ lo < P128 ∧ v = (u254 hi lo : Int) - (P254 : Int) := by
  unfold decode254 at h
  split at h
  · contradiction
  · split at h
    · rename_i hne hbd; injection h with hv; exact ⟨hne, hbd.1, hbd.2, hv.symm⟩
    · contradiction

theorem decode254_neg_of_lt {hi lo : Nat} {v : Int} (h : decode254 hi lo = some v)
    (hlt : hi < B126) : v < 0 := by
  obtain ⟨_, _, hlo, rfl⟩ := decode254_elim h
  have := u254_lt_P254 hlt hlo; omega

theorem decode254_eq_zero_of {hi lo : Nat} (h1 : hi = B126) (h2 : lo = 0) :
    decode254 hi lo = some 0 := by subst h1; subst h2; exact decode254_zero

theorem decode254_inj {h1 l1 h2 l2 : Nat} {v : Int}
    (d1 : decode254 h1 l1 = some v) (d2 : decode254 h2 l2 = some v) :
    h1 = h2 ∧ l1 = l2 := by
  obtain ⟨_, _, hl1, hv1⟩ := decode254_elim d1
  obtain ⟨_, _, hl2, hv2⟩ := decode254_elim d2
  exact u254_inj hl1 hl2 (by omega)

theorem decode254_val_inj {h1 l1 h2 l2 : Nat} {v1 v2 : Int}
    (d1 : decode254 h1 l1 = some v1) (d2 : decode254 h2 l2 = some v2)
    (hh : h1 = h2) (hl : l1 = l2) : v1 = v2 := by
  subst hh; subst hl; rw [d1] at d2; exact Option.some.inj d2

/-! ## `biasS254H` -/

theorem biasS254_bounds {neg mh ml : Nat} (hmh : mh < B126) (hml : ml < P128) :
    biasS254H neg mh ml 1 < P127 ∧ biasS254H neg mh ml 0 < P128 := by
  unfold biasS254H
  have h1 : ¬ mh ≥ B126 := by omega
  have hp127 := hP127_eq; have hm1 := hB126m1_eq; have hp := hP128_pos
  simp only [h1, ↓reduceIte, show (0 : Nat) ≠ 1 from by decide]
  by_cases hn : neg = 1
  · simp only [hn, ↓reduceIte]
    by_cases hml0 : ml = 0
    · simp only [hml0, ↓reduceIte]; exact ⟨by omega, hp⟩
    · simp only [hml0, ↓reduceIte]; exact ⟨by omega, by omega⟩
  · simp only [hn, ↓reduceIte]; exact ⟨by omega, hml⟩

theorem biasS254_pos {mh ml : Nat} (hmh : mh < B126) (hml : ml < P128) :
    decode254 (biasS254H 0 mh ml 1) (biasS254H 0 mh ml 0) = some (u254 mh ml : Int) := by
  unfold biasS254H decode254
  have h1 : ¬ mh ≥ B126 := by omega
  have hp127 := hP127_eq; have hb := hB126_pos
  simp only [h1, ↓reduceIte, show (0 : Nat) ≠ 1 from by decide]
  have hne : ¬ (B126 + mh = 0 ∧ ml = 0) := by omega
  have hbd : B126 + mh < P127 ∧ ml < P128 := ⟨by omega, hml⟩
  simp only [hne, ↓reduceIte, hbd, and_self]
  congr 1; unfold u254 P254; rw [Nat.add_mul]; omega

theorem biasS254_neg {mh ml : Nat} (hmh : mh < B126) (hml : ml < P128) :
    decode254 (biasS254H 1 mh ml 1) (biasS254H 1 mh ml 0) = some (-(u254 mh ml : Int)) := by
  unfold biasS254H decode254
  have h1 : ¬ mh ≥ B126 := by omega
  have hp127 := hP127_eq; have hm1 := hB126m1_eq; have hp := hP128_pos
  simp only [h1, ↓reduceIte, show (0 : Nat) ≠ 1 from by decide]
  by_cases hml0 : ml = 0
  · subst hml0
    simp only [↓reduceIte]
    have hbd : B126 - mh < P127 ∧ 0 < P128 := ⟨by omega, hp⟩
    have hne : B126 - mh ≠ 0 := by omega
    simp only [hne, false_and, ↓reduceIte, hbd, and_self]
    congr 1; unfold u254 P254
    have hmul : (B126 - mh) * P128 + mh * P128 = B126 * P128 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hmulI : (((B126 - mh) * P128 + mh * P128 : Nat) : Int) = ((B126 * P128 : Nat) : Int) :=
      congrArg Int.ofNat hmul
    rw [Int.natCast_add] at hmulI
    rw [Nat.add_zero, Nat.add_zero]; omega
  · simp only [hml0, ↓reduceIte]
    have hne : ¬ (B126m1 - mh = 0 ∧ P128 - ml = 0) := by omega
    have hbd : B126m1 - mh < P127 ∧ P128 - ml < P128 := ⟨by omega, by omega⟩
    simp only [hne, ↓reduceIte, hbd, and_self]
    congr 1; unfold u254 P254
    have hmul : (B126m1 - mh) * P128 + (mh + 1) * P128 = B126 * P128 := by
      rw [← Nat.add_mul]; congr 1; omega
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega

theorem biasS254_neg_inv {xh xl : Nat} (hxh : xh < B126) (hxl : xl < P128) (hne : ¬(xh = 0 ∧ xl = 0)) :
    biasS254H 1 xh xl 1 < B126 ∧ biasS254H 1 xh xl 0 < P128 ∧
    u254 (biasS254H 1 xh xl 1) (biasS254H 1 xh xl 0) = P254 - u254 xh xl := by
  unfold biasS254H
  have h1 : ¬ xh ≥ B126 := by omega
  have hm1 := hB126m1_eq; have hp := hP128_pos
  simp only [h1, ↓reduceIte, show (0 : Nat) ≠ 1 from by decide]
  by_cases hxl0 : xl = 0
  · subst hxl0
    simp only [↓reduceIte]
    refine ⟨by omega, hp, ?_⟩
    unfold u254 P254
    have hmul : (B126 - xh) * P128 + xh * P128 = B126 * P128 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    rw [Nat.add_zero, Nat.add_zero]
    exact Nat.eq_sub_of_add_eq hmul
  · simp only [hxl0, ↓reduceIte]
    refine ⟨by omega, by omega, ?_⟩
    unfold u254 P254
    have hmul : (B126m1 - xh) * P128 + (xh + 1) * P128 = B126 * P128 := by
      rw [← Nat.add_mul]; congr 1; omega
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega

theorem biasS254_ovf (neg mh ml h : Nat) (hov : mh ≥ B126) : biasS254H neg mh ml h = 0 := by
  simp [biasS254H, hov]

/-! ## `s254AddH` soundness -/

theorem s254Add_lo_lt (xh xl yh yl : Nat) : s254AddH xh xl yh yl 0 < P128 := by
  unfold s254AddH
  by_cases hg : xh ≥ P127 ∨ yh ≥ P127 ∨ isZero256 xh xl = 1 ∨ isZero256 yh yl = 1
  · simp only [hg, ↓reduceIte]; exact hP128_pos
  · simp only [hg, ↓reduceIte]; unfold s254AddChkH
    by_cases h1 : xh + yh + (xl + yl) / P128 < B126
    · simp only [h1, ↓reduceIte]; exact hP128_pos
    · simp only [h1, ↓reduceIte]
      by_cases h2 : xh + yh + (xl + yl) / P128 = B126 ∧ (xl + yl) % P128 = 0
      · simp only [h2, and_self, ↓reduceIte]; exact hP128_pos
      · simp only [h2, ↓reduceIte]
        by_cases h3 : xh + yh + (xl + yl) / P128 ≥ B3x126
        · simp only [h3, ↓reduceIte]; exact hP128_pos
        · simp only [h3, ↓reduceIte, show (0 : Nat) ≠ 1 from by decide]
          exact Nat.mod_lt _ hP128_pos

theorem s254Add_hi_lt (xh xl yh yl : Nat) : s254AddH xh xl yh yl 1 < P127 := by
  unfold s254AddH
  have h3 := hB3x126_eq; have h2 := hP127_eq; have hp := hP127_pos
  by_cases hg : xh ≥ P127 ∨ yh ≥ P127 ∨ isZero256 xh xl = 1 ∨ isZero256 yh yl = 1
  · simp only [hg, ↓reduceIte]; exact hp
  · simp only [hg, ↓reduceIte]; unfold s254AddChkH
    by_cases h1 : xh + yh + (xl + yl) / P128 < B126
    · simp only [h1, ↓reduceIte]; exact hp
    · simp only [h1, ↓reduceIte]
      by_cases h2' : xh + yh + (xl + yl) / P128 = B126 ∧ (xl + yl) % P128 = 0
      · simp only [h2', and_self, ↓reduceIte]; exact hp
      · simp only [h2', ↓reduceIte]
        by_cases h3' : xh + yh + (xl + yl) / P128 ≥ B3x126
        · simp only [h3', ↓reduceIte]; exact hp
        · simp only [h3', ↓reduceIte]; omega

theorem s254Add_sound {xh xl yh yl : Nat} {x y z : Int}
    (hx : decode254 xh xl = some x) (hy : decode254 yh yl = some y)
    (hz : decode254 (s254AddH xh xl yh yl 1) (s254AddH xh xl yh yl 0) = some z) :
    z = x + y := by
  obtain ⟨hnx, hxh, hxl, rfl⟩ := decode254_elim hx
  obtain ⟨hny, hyh, hyl, rfl⟩ := decode254_elim hy
  obtain ⟨hnz, _, _, hzv⟩ := decode254_elim hz
  unfold s254AddH at hnz hzv
  have hguard : ¬(xh ≥ P127 ∨ yh ≥ P127 ∨ isZero256 xh xl = 1 ∨ isZero256 yh yl = 1) := by
    have hzx : isZero256 xh xl = 0 := by unfold isZero256; simp [hnx]
    have hzy : isZero256 yh yl = 0 := by unfold isZero256; simp [hny]
    omega
  simp only [hguard, ↓reduceIte] at hnz hzv
  have hdiv : (xl + yl) / P128 * P128 + (xl + yl) % P128 = xl + yl := by
    have := Nat.div_add_mod (xl + yl) P128; rw [Nat.mul_comm] at this; exact this
  unfold s254AddChkH at hnz hzv
  by_cases h1 : xh + yh + (xl + yl) / P128 < B126
  · simp only [h1, ↓reduceIte] at hnz; simp at hnz
  · simp only [h1, ↓reduceIte] at hnz hzv
    by_cases h2 : xh + yh + (xl + yl) / P128 = B126 ∧ (xl + yl) % P128 = 0
    · simp only [h2, and_self, ↓reduceIte] at hnz; simp at hnz
    · simp only [h2, ↓reduceIte] at hnz hzv
      by_cases h3 : xh + yh + (xl + yl) / P128 ≥ B3x126
      · simp only [h3, ↓reduceIte] at hnz; simp at hnz
      · simp only [h3, ↓reduceIte, show (0 : Nat) ≠ 1 from by decide] at hzv
        have hmul : (xh + yh + (xl + yl) / P128 - B126) * P128 + B126 * P128 =
            xh * P128 + yh * P128 + (xl + yl) / P128 * P128 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.add_mul, Nat.add_mul]
        unfold u254 P254 at hzv ⊢
        omega

/-! ## `mul254Half` & `s254MulH` soundness -/

private theorem shift_hi_lo {xh xl : Nat} (hxh : xh < B126) (hxl : xl < P128) :
    let bit := xh / B125
    let nxh := xh % B125 * 2 + xl / P127
    let nxl := xl % P127 * 2
    bit < 2 ∧ nxh < B126 ∧ nxl < P128 ∧
    u254 nxh nxl = (u254 xh xl % (B125 * P128)) * 2 ∧
    bit = u254 xh xl / (B125 * P128) := by
  dsimp only
  have h126 := hB126_eq; have h128 := hP128_eq
  have hbpos := hB125_pos; have hp127 := hP127_pos; have hp128 := hP128_pos
  have hbit : xh / B125 < 2 := by
    have hdiv := Nat.div_add_mod xh B125
    exact Nat.lt_of_not_ge fun hge => by
      have := Nat.mul_le_mul_left B125 hge; omega
  have hxh_m : xh % B125 < B125 := Nat.mod_lt xh hbpos
  have hxl_d : xl / P127 < 2 := by
    have hdiv := Nat.div_add_mod xl P127
    exact Nat.lt_of_not_ge fun hge => by
      have := Nat.mul_le_mul_left P127 hge; omega
  have hxl_m : xl % P127 < P127 := Nat.mod_lt xl hp127
  have hdec_x : u254 xh xl = (xh / B125) * (B125 * P128) + ((xh % B125) * P128 + xl) := by
    unfold u254
    have := Nat.div_add_mod xh B125
    calc xh * P128 + xl = (B125 * (xh / B125) + xh % B125) * P128 + xl := by rw [this]
      _ = (xh / B125) * (B125 * P128) + ((xh % B125) * P128 + xl) := by
            rw [Nat.add_mul, Nat.mul_comm B125, Nat.mul_assoc, Nat.add_assoc]
  have hrem_lt : (xh % B125) * P128 + xl < B125 * P128 := by
    have hle : xh % B125 + 1 ≤ B125 := hxh_m
    have hmul : (xh % B125 + 1) * P128 ≤ B125 * P128 := Nat.mul_le_mul_right P128 hle
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hprod_pos : 0 < B125 * P128 := Nat.mul_pos hbpos hp128
  have hmod_eq : u254 xh xl % (B125 * P128) = (xh % B125) * P128 + xl := by
    rw [hdec_x, Nat.mul_comm (xh / B125), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hdiv_eq : u254 xh xl / (B125 * P128) = xh / B125 := by
    rw [hdec_x, Nat.mul_comm (xh / B125), Nat.mul_add_div hprod_pos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  have hdoub : u254 (xh % B125 * 2 + xl / P127) (xl % P127 * 2) = ((xh % B125) * P128 + xl) * 2 := by
    unfold u254
    have hxl_dec := Nat.div_add_mod xl P127
    rw [Nat.add_mul, Nat.add_assoc, h128]
    have h1 : xh % B125 * 2 * (2 * P127) = xh % B125 * (2 * P127) * 2 := by
      rw [Nat.mul_assoc, Nat.mul_comm 2 (2 * P127), ← Nat.mul_assoc]
    have h2 : xl / P127 * (2 * P127) + xl % P127 * 2 = xl * 2 := by
      calc xl / P127 * (2 * P127) + xl % P127 * 2
          = (P127 * (xl / P127) + xl % P127) * 2 := by
              rw [Nat.add_mul, Nat.mul_comm P127, Nat.mul_assoc, Nat.mul_comm 2 P127]
        _ = xl * 2 := by rw [hxl_dec]
    rw [h1, h2, ← Nat.add_mul]
  exact ⟨hbit, by omega, by omega, by rw [hmod_eq, hdoub], hdiv_eq.symm⟩

private theorem div_pow_step (x k : Nat) (hk : k < 254) :
    let bit := x / (B125 * P128)
    let nx := (x % (B125 * P128)) * 2
    x / 2 ^ (254 - (k + 1)) = bit * 2 ^ k + nx / 2 ^ (254 - k) := by
  dsimp only
  rw [hP253_eq]
  have hpos : 0 < 2 ^ (253 - k) := Nat.two_pow_pos _
  have hsplit : 254 - k = (253 - k) + 1 := by omega
  have hsplit1 : 254 - (k + 1) = 253 - k := by omega
  rw [hsplit1, hsplit, Nat.pow_succ 2 (253 - k), Nat.mul_div_mul_right _ _ (by decide : 0 < 2)]
  have hdecomp : x = (x / 2 ^ 253) * 2 ^ 253 + x % 2 ^ 253 := (Nat.div_add_mod' x (2 ^ 253)).symm
  have h253 : 2 ^ 253 = 2 ^ k * 2 ^ (253 - k) := by rw [← Nat.pow_add]; congr 1; omega
  calc x / 2 ^ (253 - k)
      = ((x / 2 ^ 253) * 2 ^ 253 + x % 2 ^ 253) / 2 ^ (253 - k) := by rw [← hdecomp]
    _ = ((x / 2 ^ 253) * 2 ^ k * 2 ^ (253 - k) + x % 2 ^ 253) / 2 ^ (253 - k) := by
          rw [h253, ← Nat.mul_assoc]
    _ = x / 2 ^ 253 * 2 ^ k + x % 2 ^ 253 / 2 ^ (253 - k) := by
          rw [Nat.mul_comm ((x / 2 ^ 253) * 2 ^ k), Nat.mul_add_div hpos]

private theorem u254_double {h l : Nat} (hh : h < B125) (hl : l < P128) :
    h * 2 + l / P127 < B126 ∧ l % P127 * 2 < P128 ∧
    u254 (h * 2 + l / P127) (l % P127 * 2) = u254 h l * 2 := by
  have h126 := hB126_eq; have h128 := hP128_eq; have hp := hP127_pos
  have hld : l / P127 < 2 := by
    have hdiv := Nat.div_add_mod l P127
    exact Nat.lt_of_not_ge fun hge => by
      have := Nat.mul_le_mul_left P127 hge; omega
  have hlm : l % P127 < P127 := Nat.mod_lt l hp
  refine ⟨by omega, by omega, ?_⟩
  unfold u254
  have hdec := Nat.div_add_mod l P127
  rw [Nat.add_mul, Nat.add_assoc, h128]
  have h1 : h * 2 * (2 * P127) = h * (2 * P127) * 2 := by
    rw [Nat.mul_assoc, Nat.mul_comm 2 (2 * P127), ← Nat.mul_assoc]
  have h2 : l / P127 * (2 * P127) + l % P127 * 2 = l * 2 := by
    calc l / P127 * (2 * P127) + l % P127 * 2
        = (P127 * (l / P127) + l % P127) * 2 := by
            rw [Nat.add_mul, Nat.mul_comm P127, Nat.mul_assoc, Nat.mul_comm 2 P127]
      _ = l * 2 := by rw [hdec]
  rw [h1, h2, ← Nat.add_mul]

private theorem u254_double_bit {h l b : Nat} (_hl : l < P128) (hb : b < 2) :
    l % P127 * 2 + b < P128 ∧
    u254 (h * 2 + l / P127) (l % P127 * 2 + b) = u254 h l * 2 + b := by
  have h128 := hP128_eq; have hp := hP127_pos
  have hlm : l % P127 < P127 := Nat.mod_lt l hp
  refine ⟨by omega, ?_⟩
  unfold u254
  have hdec := Nat.div_add_mod l P127
  rw [Nat.add_mul, Nat.add_assoc, h128]
  have h1 : h * 2 * (2 * P127) = h * (2 * P127) * 2 := by
    rw [Nat.mul_assoc, Nat.mul_comm 2 (2 * P127), ← Nat.mul_assoc]
  have h2 : l / P127 * (2 * P127) + l % P127 * 2 = l * 2 := by
    calc l / P127 * (2 * P127) + l % P127 * 2
        = (P127 * (l / P127) + l % P127) * 2 := by
            rw [Nat.add_mul, Nat.mul_comm P127, Nat.mul_assoc, Nat.mul_comm 2 P127]
      _ = l * 2 := by rw [hdec]
  rw [h1, ← Nat.add_assoc (l / P127 * (2 * P127)), h2, ← Nat.add_assoc, ← Nat.add_mul]

theorem mul254Half_sound (rem : Nat) : ∀ (ah al bh bl acch accl : Nat),
    rem ≤ 254 → ah < B126 → al < P128 → bh < B126 → bl < P128 → acch < B126 → accl < P128 →
    mul254Half ah al bh bl acch accl rem 1 < B126 →
    mul254Half ah al bh bl acch accl rem 0 < P128 ∧
    u254 (mul254Half ah al bh bl acch accl rem 1) (mul254Half ah al bh bl acch accl rem 0) =
      u254 acch accl * 2 ^ rem + u254 ah al * (u254 bh bl / 2 ^ (254 - rem)) := by
  induction rem with
  | zero =>
    intro ah al bh bl acch accl _ _ _ hbh hbl _ haccl _
    rw [mul254Half.eq_def, mul254Half.eq_def]
    simp only [↓reduceIte, show (0 : Nat) ≠ 1 from by decide, Nat.pow_zero, Nat.mul_one, Nat.sub_zero]
    have hlt : u254 bh bl < 2 ^ 254 := hP254_eq ▸ u254_lt_P254 hbh hbl
    rw [Nat.div_eq_of_lt hlt, Nat.mul_zero, Nat.add_zero]
    exact ⟨haccl, rfl⟩
  | succ k ih =>
    intro ah al bh bl acch accl hrem hah hal hbh hbl hacch haccl hok
    have ⟨hbit2, hnbh, hnbl, hnb_eq, hbit_eq⟩ := shift_hi_lo hbh hbl
    have hbit2' : bh / B125 < 2 := hbit2
    rw [mul254Half.eq_def] at hok
    rw [mul254Half.eq_def, mul254Half.eq_def]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hok ⊢
    by_cases hov1 : acch ≥ B125
    · simp only [hov1, ↓reduceIte] at hok; omega
    · simp only [hov1, ↓reduceIte] at hok ⊢
      have ⟨hdh, hdl, hd_eq⟩ := u254_double (by omega : acch < B125) haccl
      have hdiv_step := div_pow_step (u254 bh bl) k (by omega)
      by_cases hb1 : bh / B125 = 1
      · simp only [hb1, ↓reduceIte] at hok ⊢
        let c := if accl % P127 * 2 + al ≥ P128 then 1 else 0
        let nl := if accl % P127 * 2 + al ≥ P128 then accl % P127 * 2 + al - P128 else accl % P127 * 2 + al
        have hnl : nl < P128 := by
          dsimp only [nl]; by_cases hc : accl % P127 * 2 + al ≥ P128
          · simp only [hc, ↓reduceIte]; omega
          · simp only [hc, ↓reduceIte]; omega
        have hsum_eq : u254 (acch * 2 + accl / P127 + ah + c) nl = u254 acch accl * 2 + u254 ah al := by
          dsimp only [c, nl]; unfold u254 at hd_eq ⊢
          by_cases hc : accl % P127 * 2 + al ≥ P128
          · simp only [hc, ↓reduceIte]
            have hlo : P128 + (accl % P127 * 2 + al - P128) = accl % P127 * 2 + al := by omega
            calc (acch * 2 + accl / P127 + ah + 1) * P128 + (accl % P127 * 2 + al - P128)
                = ((acch * 2 + accl / P127) * P128 + ah * P128) + (P128 + (accl % P127 * 2 + al - P128)) := by
                    rw [Nat.add_mul (acch * 2 + accl / P127 + ah) 1 P128, Nat.one_mul,
                        Nat.add_mul (acch * 2 + accl / P127) ah P128, Nat.add_assoc]
              _ = ((acch * 2 + accl / P127) * P128 + ah * P128) + (accl % P127 * 2 + al) := by rw [hlo]
              _ = ((acch * 2 + accl / P127) * P128 + accl % P127 * 2) + (ah * P128 + al) := by
                    rw [Nat.add_assoc ((acch * 2 + accl / P127) * P128),
                        Nat.add_left_comm (ah * P128) (accl % P127 * 2),
                        ← Nat.add_assoc ((acch * 2 + accl / P127) * P128)]
              _ = (acch * P128 + accl) * 2 + (ah * P128 + al) := by rw [hd_eq]
          · simp only [hc, ↓reduceIte]
            calc (acch * 2 + accl / P127 + ah + 0) * P128 + (accl % P127 * 2 + al)
                = ((acch * 2 + accl / P127) * P128 + ah * P128) + (accl % P127 * 2 + al) := by
                    rw [Nat.add_zero, Nat.add_mul (acch * 2 + accl / P127) ah P128]
              _ = ((acch * 2 + accl / P127) * P128 + accl % P127 * 2) + (ah * P128 + al) := by
                    rw [Nat.add_assoc ((acch * 2 + accl / P127) * P128),
                        Nat.add_left_comm (ah * P128) (accl % P127 * 2),
                        ← Nat.add_assoc ((acch * 2 + accl / P127) * P128)]
              _ = (acch * P128 + accl) * 2 + (ah * P128 + al) := by rw [hd_eq]
        by_cases hov2 : acch * 2 + accl / P127 + ah + c ≥ B126
        · dsimp only [c] at hov2; simp only [hov2, ↓reduceIte] at hok; omega
        · dsimp only [c] at hov2; simp only [hov2, ↓reduceIte] at hok ⊢
          have hstep := ih ah al
            (bh % B125 * 2 + bl / P127) (bl % P127 * 2)
            (acch * 2 + accl / P127 + ah + c) nl
            (by omega) hah hal hnbh hnbl (by dsimp only [c]; omega) hnl hok
          refine ⟨hstep.1, ?_⟩
          change u254 (mul254Half ah al (bh % B125 * 2 + bl / P127) (bl % P127 * 2)
                (acch * 2 + accl / P127 + ah + c) nl k 1)
              (mul254Half ah al (bh % B125 * 2 + bl / P127) (bl % P127 * 2)
                (acch * 2 + accl / P127 + ah + c) nl k 0) = _
          rw [hstep.2, hsum_eq, hnb_eq]
          have hb_val : u254 bh bl / (B125 * P128) = 1 := hbit_eq.symm.trans hb1
          rw [hdiv_step, hb_val, Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.pow_succ]
          have h1 : u254 acch accl * 2 * 2 ^ k = u254 acch accl * (2 ^ k * 2) := by
            rw [Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]
          rw [h1]; omega
      · simp only [hb1, ↓reduceIte] at hok ⊢
        have hstep := ih ah al
          (bh % B125 * 2 + bl / P127) (bl % P127 * 2)
          (acch * 2 + accl / P127) (accl % P127 * 2)
          (by omega) hah hal hnbh hnbl hdh hdl hok
        refine ⟨hstep.1, ?_⟩
        rw [hstep.2, hd_eq, hnb_eq]
        have hbz : bh / B125 = 0 := by
          cases hq : bh / B125 with
          | zero => rfl
          | succ m =>
            cases m with
            | zero => exact absurd hq hb1
            | succ m' => rw [hq] at hbit2'; exact absurd hbit2' (by omega)
        have hb_val : u254 bh bl / (B125 * P128) = 0 := hbit_eq.symm.trans hbz
        rw [hdiv_step, hb_val, Nat.zero_mul, Nat.zero_add, Nat.pow_succ]
        have h1 : u254 acch accl * 2 * 2 ^ k = u254 acch accl * (2 ^ k * 2) := by
          rw [Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]
        rw [h1]

theorem mul254H_sound {ah al bh bl : Nat} (hah : ah < B126) (hal : al < P128) (hbl : bl < P128)
    (hok : mul254H ah al bh bl 1 < B126) :
    bh < B126 ∧ mul254H ah al bh bl 0 < P128 ∧
    u254 (mul254H ah al bh bl 1) (mul254H ah al bh bl 0) = u254 ah al * u254 bh bl := by
  unfold mul254H at hok ⊢
  by_cases hbh : bh ≥ B126
  · simp only [hbh, ↓reduceIte] at hok; omega
  · simp only [hbh, ↓reduceIte] at hok ⊢
    by_cases ha1 : ah = 0 ∧ al = 1
    · simp only [ha1, and_self, ↓reduceIte, show (0 : Nat) ≠ 1 from by decide]
      exact ⟨by omega, hbl, by unfold u254; rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul]⟩
    · simp only [ha1, ↓reduceIte] at hok ⊢
      by_cases hb0 : bh = 0 ∧ bl = 0
      · simp only [hb0, and_self, ↓reduceIte]
        exact ⟨by omega, hP128_pos, by unfold u254; rw [Nat.zero_mul, Nat.add_zero, Nat.mul_zero]⟩
      · simp only [hb0, ↓reduceIte] at hok ⊢
        have hm := mul254Half_sound 254 ah al bh bl 0 0 (Nat.le_refl _) hah hal (by omega) hbl
          hB126_pos hP128_pos hok
        refine ⟨by omega, hm.1, ?_⟩
        rw [hm.2, u254_zero, Nat.zero_mul, Nat.zero_add, Nat.sub_self, Nat.pow_zero, Nat.div_one]

theorem s254Mul_sound {ah al xh xl : Nat} {x z : Int}
    (hal : al < P128) (hx : decode254 xh xl = some x)
    (hz : decode254 (s254MulH ah al xh xl 1) (s254MulH ah al xh xl 0) = some z) :
    ah < B126 ∧ u254 ah al > 0 ∧ z = (u254 ah al : Int) * x := by
  obtain ⟨hnx, hxh, hxl, rfl⟩ := decode254_elim hx
  obtain ⟨hnz, _, _, _⟩ := decode254_elim hz
  unfold s254MulH at hz hnz
  by_cases hg : ah ≥ B126 ∨ xh ≥ P127 ∨ (ah = 0 ∧ al = 0) ∨ (xh = 0 ∧ xl = 0)
  · simp only [hg, ↓reduceIte] at hnz; simp at hnz
  · simp only [hg, ↓reduceIte] at hz hnz
    have hah : ah < B126 := by omega
    have hapos : u254 ah al > 0 := by
      unfold u254; by_cases ha0 : ah = 0
      · subst ha0; omega
      · have := Nat.mul_le_mul_right P128 (by omega : 1 ≤ ah); have := hP128_pos; omega
    by_cases hxp : xh ≥ B126
    · simp only [hxp, ↓reduceIte] at hz hnz
      by_cases hmh : mul254H ah al (xh - B126) xl 1 ≥ B126
      · rw [biasS254_ovf 0 _ _ 1 hmh, biasS254_ovf 0 _ _ 0 hmh] at hnz
        exact absurd ⟨rfl, rfl⟩ hnz
      · have ⟨_, hml, hprod⟩ := mul254H_sound (bh := xh - B126) hah hal hxl (by omega)
        have hd := biasS254_pos (by omega : mul254H ah al (xh - B126) xl 1 < B126) hml
        rw [hd] at hz; injection hz with hzeq
        refine ⟨hah, hapos, ?_⟩
        rw [← hzeq, hprod, u254_sub_B126 hxp, Int.natCast_mul]
    · simp only [hxp, ↓reduceIte] at hz hnz
      unfold s254MulNegH at hz hnz
      have ⟨_, hbl, hbeq⟩ := biasS254_neg_inv (by omega) hxl hnx
      by_cases hmh : mul254H ah al (biasS254H 1 xh xl 1) (biasS254H 1 xh xl 0) 1 ≥ B126
      · rw [biasS254_ovf 1 _ _ 1 hmh, biasS254_ovf 1 _ _ 0 hmh] at hnz
        exact absurd ⟨rfl, rfl⟩ hnz
      · have ⟨_, hml, hprod⟩ := mul254H_sound (bh := biasS254H 1 xh xl 1) hah hal hbl (by omega)
        have hd := biasS254_neg (by omega : mul254H ah al (biasS254H 1 xh xl 1) (biasS254H 1 xh xl 0) 1 < B126) hml
        rw [hd] at hz; injection hz with hzeq
        refine ⟨hah, hapos, ?_⟩
        rw [← hzeq, hprod, hbeq]
        have hle : u254 xh xl ≤ P254 := Nat.le_of_lt (u254_lt_P254 (by omega) hxl)
        rw [Int.natCast_mul, Int.ofNat_sub hle, ← Int.mul_neg]
        congr 1; omega

/-! ## `div254Half` & `s254DivH` soundness -/

private theorem divStep_sound {rh rl bit dh dl : Nat}
    (hrh : rh < B126) (hrl : rl < P128) (hbit : bit < 2)
    (hdh : dh < B126) (hdl : dl < P128) (hrd : u254 rh rl < u254 dh dl) :
    let qb := divStepQb rh rl bit dh dl
    let srh := divStepRh rh rl bit dh dl
    let srl := divStepRl rh rl bit dh dl
    qb < 2 ∧ srh < B126 ∧ srl < P128 ∧
    u254 srh srl < u254 dh dl ∧
    qb * u254 dh dl + u254 srh srl = u254 rh rl * 2 + bit := by
  dsimp only
  unfold divStepQb divStepRh divStepRl dstepQb dstepRh dstepRl
  let nrh := rh * 2 + rl / P127
  let nrl := rl % P127 * 2 + bit
  have ⟨hnrl0, hnr0⟩ := u254_double_bit (h := rh) hrl hbit
  have hnrl : nrl < P128 := hnrl0
  have hnr : u254 nrh nrl = u254 rh rl * 2 + bit := hnr0
  have hcmp := u254_ge_iff (h1 := nrh) (h2 := dh) hnrl hdl
  change (if nrh > dh ∨ nrh = dh ∧ nrl ≥ dl then 1 else 0) < 2 ∧ _
  by_cases hge : nrh > dh ∨ (nrh = dh ∧ nrl ≥ dl)
  · have hge_u : rh * 2 + rl / P127 > dh ∨ rh * 2 + rl / P127 = dh ∧ rl % P127 * 2 + bit ≥ dl := hge
    simp only [hge, hge_u, ↓reduceIte]
    have hge' : u254 nrh nrl ≥ u254 dh dl := hcmp.mpr hge
    have hlt2 : u254 nrh nrl - u254 dh dl < u254 dh dl := by omega
    have hlt254 : u254 nrh nrl - u254 dh dl < B126 * P128 := Nat.lt_trans hlt2 (u254_lt_P254 hdh hdl)
    by_cases hlo : nrl ≥ dl
    · have hlo_u : rl % P127 * 2 + bit ≥ dl := hlo
      have hsub_u : u254 (nrh - dh) (nrl - dl) = u254 nrh nrl - u254 dh dl := by
        unfold u254
        have hmul : (nrh - dh) * P128 + dh * P128 = nrh * P128 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      have hsub_hi : nrh - dh < B126 := u254_hi_lt_of_lt (hsub_u.symm ▸ hlt254)
      have hmod : (nrh + B126 - dh - 0) % B126 = nrh - dh := by
        have : nrh + B126 - dh - 0 = (nrh - dh) + B126 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_hi]
      simp only [hlo_u, ↓reduceIte]
      change (1 : Nat) < 2 ∧ (nrh + B126 - dh - 0) % B126 < B126 ∧ nrl - dl < P128 ∧
        u254 ((nrh + B126 - dh - 0) % B126) (nrl - dl) < u254 dh dl ∧
        1 * u254 dh dl + u254 ((nrh + B126 - dh - 0) % B126) (nrl - dl) = u254 rh rl * 2 + bit
      rw [hmod, hsub_u, Nat.one_mul]
      exact ⟨by decide, hsub_hi, by omega, hlt2, by omega⟩
    · have hlo_u : ¬ rl % P127 * 2 + bit ≥ dl := hlo
      have hgt : nrh ≥ dh + 1 := by omega
      have hsub_u : u254 (nrh - dh - 1) (P128 + nrl - dl) = u254 nrh nrl - u254 dh dl := by
        unfold u254
        have hmul : (nrh - dh - 1) * P128 + (dh + 1) * P128 = nrh * P128 := by
          rw [← Nat.add_mul]; congr 1; omega
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      have hsub_hi : nrh - dh - 1 < B126 := u254_hi_lt_of_lt (hsub_u.symm ▸ hlt254)
      have hmod : (nrh + B126 - dh - 1) % B126 = nrh - dh - 1 := by
        have : nrh + B126 - dh - 1 = (nrh - dh - 1) + B126 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_hi]
      simp only [hlo_u, ↓reduceIte]
      change (1 : Nat) < 2 ∧ (nrh + B126 - dh - 1) % B126 < B126 ∧ P128 + nrl - dl < P128 ∧
        u254 ((nrh + B126 - dh - 1) % B126) (P128 + nrl - dl) < u254 dh dl ∧
        1 * u254 dh dl + u254 ((nrh + B126 - dh - 1) % B126) (P128 + nrl - dl) = u254 rh rl * 2 + bit
      rw [hmod, hsub_u, Nat.one_mul]
      exact ⟨by decide, hsub_hi, by omega, hlt2, by omega⟩
  · have hge_u : ¬ (rh * 2 + rl / P127 > dh ∨ rh * 2 + rl / P127 = dh ∧ rl % P127 * 2 + bit ≥ dl) := hge
    simp only [hge, hge_u, ↓reduceIte]
    have hlt' : u254 nrh nrl < u254 dh dl := by have := mt hcmp.mp hge; omega
    have hnrh_lt : nrh < B126 := u254_hi_lt_of_lt (Nat.lt_trans hlt' (u254_lt_P254 hdh hdl))
    refine ⟨by decide, ?_, hnrl, ?_, ?_⟩
    · change nrh % B126 < B126; rw [Nat.mod_eq_of_lt hnrh_lt]; exact hnrh_lt
    · change u254 (nrh % B126) nrl < u254 dh dl; rw [Nat.mod_eq_of_lt hnrh_lt]; exact hlt'
    · change 0 * u254 dh dl + u254 (nrh % B126) nrl = u254 rh rl * 2 + bit
      rw [Nat.mod_eq_of_lt hnrh_lt, Nat.zero_mul, Nat.zero_add]; exact hnr

private theorem div254Half_zero (xh xl dh dl qh ql rh rl want : Nat) :
    div254Half xh xl dh dl qh ql rh rl 0 want =
      (if want = 3 then qh else if want = 2 then ql else if want = 1 then rh else rl) := by
  rw [div254Half.eq_def]; simp

private theorem div254Half_succ (xh xl dh dl qh ql rh rl k want : Nat) :
    div254Half xh xl dh dl qh ql rh rl (k + 1) want =
      div254Half (xh % B125 * 2 + xl / P127) (xl % P127 * 2) dh dl
        (qh % B125 * 2 + ql / P127) (ql % P127 * 2 + divStepQb rh rl (xh / B125) dh dl)
        (divStepRh rh rl (xh / B125) dh dl) (divStepRl rh rl (xh / B125) dh dl) k want := by
  rw [div254Half.eq_def]; simp

theorem div254Half_sound (rem : Nat) : ∀ (xh xl dh dl qh ql rh rl : Nat),
    rem ≤ 254 → xh < B126 → xl < P128 → dh < B126 → dl < P128 →
    u254 dh dl > 0 → qh < B126 → ql < P128 → rh < B126 → rl < P128 →
    u254 rh rl < u254 dh dl → u254 qh ql < 2 ^ (254 - rem) →
    div254Half xh xl dh dl qh ql rh rl rem 3 < B126 ∧
    div254Half xh xl dh dl qh ql rh rl rem 2 < P128 ∧
    div254Half xh xl dh dl qh ql rh rl rem 1 < B126 ∧
    div254Half xh xl dh dl qh ql rh rl rem 0 < P128 ∧
    u254 (div254Half xh xl dh dl qh ql rh rl rem 1) (div254Half xh xl dh dl qh ql rh rl rem 0) < u254 dh dl ∧
    u254 (div254Half xh xl dh dl qh ql rh rl rem 3) (div254Half xh xl dh dl qh ql rh rl rem 2) * u254 dh dl +
      u254 (div254Half xh xl dh dl qh ql rh rl rem 1) (div254Half xh xl dh dl qh ql rh rl rem 0) =
      (u254 qh ql * u254 dh dl + u254 rh rl) * 2 ^ rem + u254 xh xl / 2 ^ (254 - rem) := by
  induction rem with
  | zero =>
    intro xh xl dh dl qh ql rh rl _ hxh hxl _ _ _ hqh hql hrh hrl hrd _
    simp only [div254Half_zero, ↓reduceIte, show (2 : Nat) ≠ 3 from by decide,
      show (1 : Nat) ≠ 3 from by decide, show (1 : Nat) ≠ 2 from by decide,
      show (0 : Nat) ≠ 3 from by decide, show (0 : Nat) ≠ 2 from by decide,
      show (0 : Nat) ≠ 1 from by decide, Nat.pow_zero, Nat.mul_one, Nat.sub_zero]
    have hlt : u254 xh xl < 2 ^ 254 := hP254_eq ▸ u254_lt_P254 hxh hxl
    rw [Nat.div_eq_of_lt hlt, Nat.add_zero]
    exact ⟨hqh, hql, hrh, hrl, hrd, rfl⟩
  | succ k ih =>
    intro xh xl dh dl qh ql rh rl hrem hxh hxl hdh hdl hdpos hqh hql hrh hrl hrd hqbd
    have ⟨hbit, hnxh, hnxl, hnx_eq, hbit_eq⟩ := shift_hi_lo hxh hxl
    have ⟨hqb, hsrh, hsrl, hsrd, hdeq⟩ := divStep_sound hrh hrl hbit hdh hdl hrd
    have hq_small : u254 qh ql < B125 * P128 := by
      rw [hP253_eq]
      exact Nat.lt_of_lt_of_le hqbd (Nat.pow_le_pow_right (by decide) (by omega))
    have hqh_small : qh < B125 := u254_hi_lt_of_lt hq_small
    have ⟨hnql, hnq_eq0⟩ := u254_double_bit (h := qh) hql hqb
    have hnqh : qh % B125 * 2 + ql / P127 < B126 := by
      rw [Nat.mod_eq_of_lt hqh_small]; exact (u254_double hqh_small hql).1
    have hnq_eq : u254 (qh % B125 * 2 + ql / P127) (ql % P127 * 2 + divStepQb rh rl (xh / B125) dh dl) =
        u254 qh ql * 2 + divStepQb rh rl (xh / B125) dh dl := by
      rw [Nat.mod_eq_of_lt hqh_small]; exact hnq_eq0
    have hnq_bd : u254 (qh % B125 * 2 + ql / P127) (ql % P127 * 2 + divStepQb rh rl (xh / B125) dh dl) <
        2 ^ (254 - k) := by
      rw [hnq_eq]
      have hsp : 254 - k = (254 - (k + 1)) + 1 := by omega
      rw [hsp, Nat.pow_succ]; omega
    have hstep := ih
      (xh % B125 * 2 + xl / P127) (xl % P127 * 2) dh dl
      (qh % B125 * 2 + ql / P127) (ql % P127 * 2 + divStepQb rh rl (xh / B125) dh dl)
      (divStepRh rh rl (xh / B125) dh dl) (divStepRl rh rl (xh / B125) dh dl)
      (by omega) hnxh hnxl hdh hdl hdpos hnqh hnql hsrh hsrl hsrd hnq_bd
    have hdiv_step := div_pow_step (u254 xh xl) k (by omega)
    simp only [div254Half_succ]
    refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1, ?_⟩
    rw [hstep.2.2.2.2.2, hnq_eq, hnx_eq, Nat.add_mul (u254 qh ql * 2), Nat.add_assoc, hdeq, hdiv_step, ← hbit_eq]
    have h1 : (u254 qh ql * 2 * u254 dh dl + (u254 rh rl * 2 + xh / B125)) * 2 ^ k =
        (u254 qh ql * u254 dh dl + u254 rh rl) * (2 ^ k * 2) + xh / B125 * 2 ^ k := by
      have h2 : u254 qh ql * 2 * u254 dh dl = u254 qh ql * u254 dh dl * 2 := by
        rw [Nat.mul_assoc, Nat.mul_comm 2, ← Nat.mul_assoc]
      rw [h2, ← Nat.add_assoc, ← Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]
    rw [h1, Nat.pow_succ]; omega

private theorem u254_pos_of_ne_zero {h l : Nat} (hne : ¬(h = 0 ∧ l = 0)) : u254 h l > 0 := by
  unfold u254
  by_cases hh : h = 0
  · subst hh; omega
  · have := Nat.mul_le_mul_right P128 (by omega : 1 ≤ h); have := hP128_pos; omega

theorem s254Div_bounds {xh xl dh dl fm : Nat} (hxl : xl < P128) (hdl : dl < P128) :
    s254DivH xh xl dh dl fm 1 < P127 ∧ s254DivH xh xl dh dl fm 0 < P128 := by
  unfold s254DivH
  have hp127 := hP127_pos; have hp128 := hP128_pos; have h2b := hP127_eq
  by_cases hg : dh ≥ B126 ∨ xh ≥ P127 ∨ isZero256 dh dl = 1 ∨ isZero256 xh xl = 1
  · simp only [hg, ↓reduceIte]; exact ⟨hp127, hp128⟩
  · simp only [hg, ↓reduceIte]
    have hdh : dh < B126 := by omega
    have hxh : xh < P127 := by omega
    have hdnz : ¬(dh = 0 ∧ dl = 0) := by
      intro h0; apply hg; exact Or.inr (Or.inr (Or.inl (by unfold isZero256; simp [h0])))
    have hxnz : ¬(xh = 0 ∧ xl = 0) := by
      intro h0; apply hg; exact Or.inr (Or.inr (Or.inr (by unfold isZero256; simp [h0])))
    have hdpos : u254 dh dl > 0 := u254_pos_of_ne_zero hdnz
    by_cases hd1 : isOne256 dh dl = 1
    · simp only [hd1, ↓reduceIte, show (0 : Nat) ≠ 1 from by decide]; exact ⟨hxh, hxl⟩
    · simp only [hd1, ↓reduceIte]
      by_cases hxp : xh ≥ B126
      · simp only [hxp, ↓reduceIte]; unfold s254DivPosH
        by_cases hm0 : isZero256 (xh - B126) xl = 1
        · simp only [hm0, ↓reduceIte, show (0 : Nat) ≠ 1 from by decide]
          exact ⟨by have := hB126_pos; omega, hp128⟩
        · simp only [hm0, ↓reduceIte]
          have hd := div254Half_sound 254 (xh - B126) xl dh dl 0 0 0 0 (Nat.le_refl _)
            (by omega) hxl hdh hdl hdpos hB126_pos hp128 hB126_pos hp128
            (by simp [u254]; exact hdpos) (by simp [u254])
          by_cases hf : fm = 0 ∧ isZero256 (div254Half (xh - B126) xl dh dl 0 0 0 0 254 1)
              (div254Half (xh - B126) xl dh dl 0 0 0 0 254 0) = 0
          · simp only [hf, and_self, ↓reduceIte]; exact ⟨hp127, hp128⟩
          · simp only [hf, ↓reduceIte, show (0 : Nat) ≠ 1 from by decide]
            exact ⟨by have := hd.1; omega, hd.2.1⟩
      · simp only [hxp, ↓reduceIte]; unfold s254DivNegH
        have ⟨hmh, hml, _⟩ := biasS254_neg_inv (by omega) hxl hxnz
        have hmg : ¬ biasS254H 1 xh xl 1 ≥ B126 := by omega
        simp only [hmg, ↓reduceIte]
        have hd := div254Half_sound 254 (biasS254H 1 xh xl 1) (biasS254H 1 xh xl 0) dh dl
          0 0 0 0 (Nat.le_refl _) hmh hml hdh hdl hdpos hB126_pos hp128 hB126_pos hp128
          (by simp [u254]; exact hdpos) (by simp [u254])
        by_cases hr1 : isZero256 (div254Half (biasS254H 1 xh xl 1) (biasS254H 1 xh xl 0) dh dl 0 0 0 0 254 1)
            (div254Half (biasS254H 1 xh xl 1) (biasS254H 1 xh xl 0) dh dl 0 0 0 0 254 0) = 1
        · simp only [hr1, ↓reduceIte]; exact biasS254_bounds hd.1 hd.2.1
        · simp only [hr1, ↓reduceIte]
          by_cases hf0 : fm = 0
          · simp only [hf0, ↓reduceIte]; exact ⟨hp127, hp128⟩
          · simp only [hf0, ↓reduceIte]; unfold biasNegIncH
            by_cases hov : div254Half (biasS254H 1 xh xl 1) (biasS254H 1 xh xl 0) dh dl 0 0 0 0 254 3 +
                (div254Half (biasS254H 1 xh xl 1) (biasS254H 1 xh xl 0) dh dl 0 0 0 0 254 2 + 1) / P128 ≥ B126
            · rw [biasS254_ovf _ _ _ _ hov, biasS254_ovf _ _ _ _ hov]; exact ⟨hp127, hp128⟩
            · exact biasS254_bounds (by omega) (Nat.mod_lt _ hp128)

theorem s254Div_sound {xh xl dh dl fm : Nat} {x z : Int}
    (hdl : dl < P128) (hx : decode254 xh xl = some x)
    (hz : decode254 (s254DivH xh xl dh dl fm 1) (s254DivH xh xl dh dl fm 0) = some z) :
    dh < B126 ∧ u254 dh dl > 0 ∧
    (fm = 0 → z * (u254 dh dl : Int) = x) ∧
    (fm = 1 → z = x / (u254 dh dl : Int)) := by
  obtain ⟨hnx, hxh, hxl, rfl⟩ := decode254_elim hx
  obtain ⟨hnz, _, _, _⟩ := decode254_elim hz
  have h2b := hP127_eq; have hb := hB126_pos; have hp := hP128_pos
  unfold s254DivH at hz hnz
  by_cases hg : dh ≥ B126 ∨ xh ≥ P127 ∨ isZero256 dh dl = 1 ∨ isZero256 xh xl = 1
  · simp only [hg, ↓reduceIte] at hnz; simp at hnz
  · simp only [hg, ↓reduceIte] at hz hnz
    have hdh : dh < B126 := by omega
    have hdnz : ¬(dh = 0 ∧ dl = 0) := by
      intro h0; apply hg; exact Or.inr (Or.inr (Or.inl (by unfold isZero256; simp [h0])))
    have hdpos : u254 dh dl > 0 := u254_pos_of_ne_zero hdnz
    refine ⟨hdh, hdpos, ?_, ?_⟩
    · intro hfm0
      by_cases hd1 : isOne256 dh dl = 1
      · simp only [hd1, ↓reduceIte, show (0 : Nat) ≠ 1 from by decide] at hz
        rw [hx] at hz; injection hz with hzx
        have h1 : dh = 0 ∧ dl = 1 := by unfold isOne256 at hd1; split at hd1 <;> omega
        have hd_eq : u254 dh dl = 1 := by unfold u254; rw [h1.1, h1.2, Nat.zero_mul, Nat.zero_add]
        rw [← hzx, hd_eq]; omega
      · simp only [hd1, ↓reduceIte] at hz hnz
        by_cases hxp : xh ≥ B126
        · simp only [hxp, ↓reduceIte] at hz hnz
          unfold s254DivPosH at hz hnz
          by_cases hm0 : isZero256 (xh - B126) xl = 1
          · simp only [hm0, ↓reduceIte, show (0 : Nat) ≠ 1 from by decide] at hz
            rw [decode254_zero] at hz
            have hz0 : z = 0 := (Option.some.inj hz).symm
            rw [hz0]
            have h0 : xh - B126 = 0 ∧ xl = 0 := by unfold isZero256 at hm0; split at hm0 <;> omega
            have hx0 : (u254 xh xl : Int) - (P254 : Int) = 0 := by
              rw [u254_sub_B126 hxp, h0.1, h0.2, u254_zero]; rfl
            rw [hx0, Int.zero_mul]
          · simp only [hm0, ↓reduceIte] at hz hnz
            have hd := div254Half_sound 254 (xh - B126) xl dh dl 0 0 0 0 (Nat.le_refl _)
              (by omega) hxl hdh hdl hdpos hb hp hb hp (by rw [u254_zero]; exact hdpos)
              (by rw [u254_zero, Nat.sub_self, Nat.pow_zero]; exact Nat.zero_lt_one)
            let qh := div254Half (xh - B126) xl dh dl 0 0 0 0 254 3
            let ql := div254Half (xh - B126) xl dh dl 0 0 0 0 254 2
            let rh := div254Half (xh - B126) xl dh dl 0 0 0 0 254 1
            let rl := div254Half (xh - B126) xl dh dl 0 0 0 0 254 0
            by_cases hr0 : isZero256 rh rl = 0
            · dsimp only [rh, rl] at hr0
              simp only [hfm0, hr0, and_self, ↓reduceIte] at hnz
              simp at hnz
            · dsimp only [rh, rl] at hr0
              simp only [hfm0, hr0, and_false, ↓reduceIte, show (0 : Nat) ≠ 1 from by decide] at hz
              have hrh0 : rh = 0 ∧ rl = 0 := by unfold isZero256 at hr0; split at hr0 <;> omega
              have hdec : decode254 (B126 + qh) ql = some (u254 qh ql : Int) := by
                have := biasS254_pos hd.1 hd.2.1; unfold biasS254H at this
                have hqlt : ¬ qh ≥ B126 := by have := hd.1; dsimp only [qh]; omega
                simpa [qh, ql, hqlt] using this
              rw [hdec] at hz; injection hz with hzq; rw [← hzq]
              have hmul := hd.2.2.2.2.2
              rw [u254_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.zero_add,
                  Nat.sub_self, Nat.pow_zero, Nat.div_one] at hmul
              have hr_val : u254 rh rl = 0 := by rw [hrh0.1, hrh0.2, u254_zero]
              have hmul' : u254 qh ql * u254 dh dl = u254 (xh - B126) xl := by
                change u254 qh ql * u254 dh dl + u254 rh rl = _ at hmul; omega
              rw [← Int.natCast_mul, hmul', u254_sub_B126 hxp]
        · simp only [hxp, ↓reduceIte] at hz hnz
          unfold s254DivNegH at hz hnz
          have ⟨hmh, hml, hmeq⟩ := biasS254_neg_inv (by omega) hxl hnx
          have hmg : ¬ biasS254H 1 xh xl 1 ≥ B126 := by omega
          simp only [hmg, ↓reduceIte] at hz hnz
          have hd := div254Half_sound 254 (biasS254H 1 xh xl 1) (biasS254H 1 xh xl 0) dh dl 0 0 0 0 (Nat.le_refl _)
            hmh hml hdh hdl hdpos hb hp hb hp (by rw [u254_zero]; exact hdpos)
            (by rw [u254_zero, Nat.sub_self, Nat.pow_zero]; exact Nat.zero_lt_one)
          let qh := div254Half (biasS254H 1 xh xl 1) (biasS254H 1 xh xl 0) dh dl 0 0 0 0 254 3
          let ql := div254Half (biasS254H 1 xh xl 1) (biasS254H 1 xh xl 0) dh dl 0 0 0 0 254 2
          let rh := div254Half (biasS254H 1 xh xl 1) (biasS254H 1 xh xl 0) dh dl 0 0 0 0 254 1
          let rl := div254Half (biasS254H 1 xh xl 1) (biasS254H 1 xh xl 0) dh dl 0 0 0 0 254 0
          by_cases hr1 : isZero256 rh rl = 1
          · dsimp only [rh, rl] at hr1
            simp only [hr1, ↓reduceIte] at hz
            rw [biasS254_neg hd.1 hd.2.1] at hz; injection hz with hzq; rw [← hzq]
            have hrh0 : rh = 0 ∧ rl = 0 := by unfold isZero256 at hr1; split at hr1 <;> omega
            have hmul := hd.2.2.2.2.2
            rw [u254_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.zero_add,
                Nat.sub_self, Nat.pow_zero, Nat.div_one] at hmul
            have hr_val : u254 rh rl = 0 := by rw [hrh0.1, hrh0.2, u254_zero]
            have hmul' : u254 qh ql * u254 dh dl = P254 - u254 xh xl := by
              change u254 qh ql * u254 dh dl + u254 rh rl = _ at hmul; omega
            have hle : u254 xh xl ≤ P254 := Nat.le_of_lt (u254_lt_P254 (by omega) hxl)
            rw [Int.neg_mul, ← Int.natCast_mul, hmul', Int.ofNat_sub hle]; omega
          · dsimp only [rh, rl] at hr1
            simp only [hr1, hfm0, ↓reduceIte] at hnz
            simp at hnz
    · intro hfm1
      by_cases hd1 : isOne256 dh dl = 1
      · simp only [hd1, ↓reduceIte, show (0 : Nat) ≠ 1 from by decide] at hz
        rw [hx] at hz; injection hz with hzx
        have h1 : dh = 0 ∧ dl = 1 := by unfold isOne256 at hd1; split at hd1 <;> omega
        have hd_eq : u254 dh dl = 1 := by unfold u254; rw [h1.1, h1.2, Nat.zero_mul, Nat.zero_add]
        rw [← hzx, hd_eq]; simp
      · simp only [hd1, ↓reduceIte] at hz hnz
        by_cases hxp : xh ≥ B126
        · simp only [hxp, ↓reduceIte] at hz hnz
          unfold s254DivPosH at hz hnz
          by_cases hm0 : isZero256 (xh - B126) xl = 1
          · simp only [hm0, ↓reduceIte, show (0 : Nat) ≠ 1 from by decide] at hz
            rw [decode254_zero] at hz
            have hz0 : z = 0 := (Option.some.inj hz).symm
            rw [hz0]
            have h0 : xh - B126 = 0 ∧ xl = 0 := by unfold isZero256 at hm0; split at hm0 <;> omega
            have hx0 : (u254 xh xl : Int) - (P254 : Int) = 0 := by
              rw [u254_sub_B126 hxp, h0.1, h0.2, u254_zero]; rfl
            rw [hx0, Int.zero_ediv]
          · simp only [hm0, ↓reduceIte] at hz hnz
            have hd := div254Half_sound 254 (xh - B126) xl dh dl 0 0 0 0 (Nat.le_refl _)
              (by omega) hxl hdh hdl hdpos hb hp hb hp (by rw [u254_zero]; exact hdpos)
              (by rw [u254_zero, Nat.sub_self, Nat.pow_zero]; exact Nat.zero_lt_one)
            let qh := div254Half (xh - B126) xl dh dl 0 0 0 0 254 3
            let ql := div254Half (xh - B126) xl dh dl 0 0 0 0 254 2
            let rh := div254Half (xh - B126) xl dh dl 0 0 0 0 254 1
            let rl := div254Half (xh - B126) xl dh dl 0 0 0 0 254 0
            simp only [hfm1, show (1 : Nat) ≠ 0 from by decide, false_and, ↓reduceIte,
              show (0 : Nat) ≠ 1 from by decide] at hz
            have hdec : decode254 (B126 + qh) ql = some (u254 qh ql : Int) := by
              have := biasS254_pos hd.1 hd.2.1; unfold biasS254H at this
              have hqlt : ¬ qh ≥ B126 := by have := hd.1; dsimp only [qh]; omega
              simpa [qh, ql, hqlt] using this
            rw [hdec] at hz; injection hz with hzq; rw [← hzq]
            have hmul := hd.2.2.2.2.2
            rw [u254_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.zero_add,
                Nat.sub_self, Nat.pow_zero, Nat.div_one] at hmul
            have hrem := hd.2.2.2.2.1
            have hnat : u254 (xh - B126) xl / u254 dh dl = u254 qh ql := by
              have h1 : u254 (xh - B126) xl = u254 dh dl * u254 qh ql + u254 rh rl := by
                rw [Nat.mul_comm]; change u254 qh ql * u254 dh dl + u254 rh rl = _ at hmul; omega
              rw [h1, Nat.mul_add_div hdpos, Nat.div_eq_of_lt hrem, Nat.add_zero]
            rw [u254_sub_B126 hxp, ← Int.natCast_ediv, hnat]
        · simp only [hxp, ↓reduceIte] at hz hnz
          unfold s254DivNegH at hz hnz
          have ⟨hmh, hml, hmeq⟩ := biasS254_neg_inv (by omega) hxl hnx
          have hmg : ¬ biasS254H 1 xh xl 1 ≥ B126 := by omega
          simp only [hmg, ↓reduceIte] at hz hnz
          have hd := div254Half_sound 254 (biasS254H 1 xh xl 1) (biasS254H 1 xh xl 0) dh dl 0 0 0 0 (Nat.le_refl _)
            hmh hml hdh hdl hdpos hb hp hb hp (by rw [u254_zero]; exact hdpos)
            (by rw [u254_zero, Nat.sub_self, Nat.pow_zero]; exact Nat.zero_lt_one)
          let qh := div254Half (biasS254H 1 xh xl 1) (biasS254H 1 xh xl 0) dh dl 0 0 0 0 254 3
          let ql := div254Half (biasS254H 1 xh xl 1) (biasS254H 1 xh xl 0) dh dl 0 0 0 0 254 2
          let rh := div254Half (biasS254H 1 xh xl 1) (biasS254H 1 xh xl 0) dh dl 0 0 0 0 254 1
          let rl := div254Half (biasS254H 1 xh xl 1) (biasS254H 1 xh xl 0) dh dl 0 0 0 0 254 0
          have hmul := hd.2.2.2.2.2
          rw [u254_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.zero_add,
              Nat.sub_self, Nat.pow_zero, Nat.div_one] at hmul
          have hle : u254 xh xl ≤ P254 := Nat.le_of_lt (u254_lt_P254 (by omega) hxl)
          have hxneg : (u254 xh xl : Int) - (P254 : Int) = -((u254 qh ql * u254 dh dl + u254 rh rl : Nat) : Int) := by
            have hmul' : u254 qh ql * u254 dh dl + u254 rh rl = P254 - u254 xh xl := by
              change u254 qh ql * u254 dh dl + u254 rh rl = _ at hmul; rw [hmul, hmeq]
            rw [hmul', Int.ofNat_sub hle]; omega
          by_cases hr1 : isZero256 rh rl = 1
          · dsimp only [rh, rl] at hr1
            simp only [hr1, ↓reduceIte] at hz
            rw [biasS254_neg hd.1 hd.2.1] at hz; injection hz with hzq; rw [← hzq]
            have hrh0 : rh = 0 ∧ rl = 0 := by unfold isZero256 at hr1; split at hr1 <;> omega
            have hr_val : u254 rh rl = 0 := by rw [hrh0.1, hrh0.2, u254_zero]
            rw [hxneg, hr_val, Nat.add_zero, Int.natCast_mul, ← Int.neg_mul,
                Int.mul_ediv_cancel _ (by omega : (u254 dh dl : Int) ≠ 0)]
          · dsimp only [rh, rl] at hr1
            simp only [hr1, hfm1, show (1 : Nat) ≠ 0 from by decide, ↓reduceIte] at hz hnz
            unfold biasNegIncH at hz hnz
            let c := (ql + 1) / P128
            let nql := (ql + 1) % P128
            let nqh := qh + c
            have hnq_eq : u254 nqh nql = u254 qh ql + 1 := by
              dsimp only [nqh, nql, c]; unfold u254
              have hdm := Nat.div_add_mod (ql + 1) P128
              rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm ((ql + 1) / P128) P128]; omega
            by_cases hnqov : nqh ≥ B126
            · dsimp only [nqh, c, qh, ql] at hnqov
              rw [biasS254_ovf 1 _ _ 1 hnqov, biasS254_ovf 1 _ _ 0 hnqov] at hnz
              simp at hnz
            · dsimp only [nqh, c, qh, ql] at hnqov
              rw [biasS254_neg (by omega) (Nat.mod_lt _ hp)] at hz
              injection hz with hzq; rw [← hzq]
              change -((u254 nqh nql : Nat) : Int) = _
              rw [hnq_eq, hxneg]
              have hrnz : ¬(rh = 0 ∧ rl = 0) := by unfold isZero256 at hr1; split at hr1 <;> omega
              have hrpos : 0 < u254 rh rl := u254_pos_of_ne_zero hrnz
              have hrlt : u254 rh rl < u254 dh dl := hd.2.2.2.2.1
              have hrew : -((u254 qh ql * u254 dh dl + u254 rh rl : Nat) : Int) =
                  (u254 dh dl : Int) * (-((u254 qh ql + 1 : Nat) : Int)) +
                  ((u254 dh dl - u254 rh rl : Nat) : Int) := by
                rw [Int.natCast_add, Int.natCast_mul, Int.natCast_add, Int.ofNat_sub (by omega : u254 rh rl ≤ u254 dh dl)]
                have hdist : (u254 dh dl : Int) * (-((u254 qh ql : Int) + ((1 : Nat) : Int))) =
                    -(u254 qh ql : Int) * (u254 dh dl : Int) - (u254 dh dl : Int) := by
                  rw [Int.mul_neg, Int.mul_add, Int.natCast_one, Int.mul_one, Int.mul_comm (u254 dh dl : Int) (u254 qh ql : Int), Int.neg_mul]; omega
                rw [hdist, Int.neg_add, Int.neg_mul]; omega
              rw [hrew, Int.mul_add_ediv_left _ _ (by omega : (u254 dh dl : Int) ≠ 0)]
              have h0 : ((u254 dh dl - u254 rh rl : Nat) : Int) / (u254 dh dl : Int) = 0 := by
                rw [← Int.natCast_ediv, Nat.div_eq_of_lt (by omega)]; rfl
              rw [h0, Int.add_zero]

/-! ## Parser & evaluation bounds -/

theorem dec254Half_lo_lt (s : List Nat) (p ed ah al : Nat) (hal : al < P128) :
    dec254Half s p ed ah al 0 < P128 := by
  unfold dec254Half; dsimp only
  split
  · simp [hal]
  · split
    · simp
    · split
      · simp
      · exact dec254Half_lo_lt s (p + 1) ed _ _ (Nat.mod_lt _ hP128_pos)
termination_by ed - p

theorem hex254Half_lo_lt (s : List Nat) (p ed ah al : Nat) (hal : al < P128) :
    hex254Half s p ed ah al 0 < P128 := by
  unfold hex254Half; dsimp only
  split
  · simp [hal]
  · split
    · simp
    · split
      · simp
      · exact hex254Half_lo_lt s (p + 1) ed _ _ (Nat.mod_lt _ hP128_pos)
termination_by ed - p

theorem parseU254H_lo_lt (s : List Nat) (p ed : Nat) : parseU254H s p ed 0 < P128 := by
  unfold parseU254H; split
  · simp
  · exact dec254Half_lo_lt s p ed 0 0 hP128_pos

theorem parseRmagH_lo_lt (s : List Nat) (p ed : Nat) : parseRmagH s p ed 0 < P128 := by
  unfold parseRmagH; split
  · simp
  · split
    · split
      · simp
      · exact hex254Half_lo_lt s (p + 2) ed 0 0 hP128_pos
    · exact dec254Half_lo_lt s p ed 0 0 hP128_pos

theorem parseS254H_bounds (s : List Nat) (p ed : Nat) :
    parseS254H s p ed 1 < P127 ∧ parseS254H s p ed 0 < P128 := by
  unfold parseS254H
  by_cases h0 : p ≥ ed ∨ ed > s.length
  · simp only [h0, ↓reduceIte]; exact ⟨hP127_pos, hP128_pos⟩
  · simp only [h0, ↓reduceIte]
    by_cases hneg : byteAt s p = 45
    · simp only [hneg, ↓reduceIte]
      by_cases hm : parseRmagH s (p + 1) ed 1 ≥ B126
      · rw [biasS254_ovf _ _ _ _ hm, biasS254_ovf _ _ _ _ hm]; exact ⟨hP127_pos, hP128_pos⟩
      · exact biasS254_bounds (by omega) (parseRmagH_lo_lt s (p + 1) ed)
    · simp only [hneg, ↓reduceIte]
      by_cases hm : parseRmagH s p ed 1 ≥ B126
      · rw [biasS254_ovf _ _ _ _ hm, biasS254_ovf _ _ _ _ hm]; exact ⟨hP127_pos, hP128_pos⟩
      · exact biasS254_bounds (by omega) (parseRmagH_lo_lt s p ed)

theorem parseS254H_decode_of_ne_zero {s : List Nat} {p ed : Nat}
    (hne : ¬(parseS254H s p ed 1 = 0 ∧ parseS254H s p ed 0 = 0)) :
    ∃ v : Int, decode254 (parseS254H s p ed 1) (parseS254H s p ed 0) = some v := by
  have ⟨h1, h0⟩ := parseS254H_bounds s p ed
  refine ⟨(u254 (parseS254H s p ed 1) (parseS254H s p ed 0) : Int) - (P254 : Int), ?_⟩
  simp [decode254, hne, h1, h0]

theorem qStepCoefH_lo_lt (s : List Nat) (ql qend st slot : Nat) :
    qStepCoefH s ql qend st slot 0 < P128 := by
  unfold qStepCoefH; dsimp only
  split
  · simp
  · split
    · simp; decide
    · split
      · simp
      · split
        · simp
        · exact parseU254H_lo_lt s _ _

theorem sparseColValH_bounds (s : List Nat) (p cend col : Nat) :
    sparseColValH s p cend col 1 < P127 ∧ sparseColValH s p cend col 0 < P128 := by
  unfold sparseColValH
  have h127 := hP127_pos; have h128 := hP128_pos
  have hb126 : B126 < P127 := by have := hP127_eq; have := hB126_pos; omega
  let a := skipSp s p cend
  by_cases h1 : a ≥ cend ∨ a ≥ s.length
  · dsimp only [a] at h1; simp only [h1, ↓reduceIte, show (0 : Nat) ≠ 1 from by decide]
    exact ⟨hb126, h128⟩
  · dsimp only [a] at h1; simp only [h1, ↓reduceIte]
    by_cases h2 : a < p
    · dsimp only [a] at h2; simp only [h2, ↓reduceIte]; exact ⟨h127, h128⟩
    · dsimp only [a] at h2; simp only [h2, ↓reduceIte]
      let e := tokEnd s a cend
      by_cases h3 : e ≤ a ∨ e > cend
      · dsimp only [e, a] at h3; simp only [h3, ↓reduceIte]; exact ⟨h127, h128⟩
      · dsimp only [e, a] at h3; simp only [h3, ↓reduceIte]
        let cp := findColon s a e
        by_cases h4 : cp < a ∨ cp ≥ e
        · dsimp only [cp, e, a] at h4; simp only [h4, ↓reduceIte]; exact ⟨h127, h128⟩
        · dsimp only [cp, e, a] at h4; simp only [h4, ↓reduceIte]
          by_cases h5 : parseSmallNat s a cp 65536 = col
          · dsimp only [cp, a] at h5
            rw [ite_eq_left_iff.mpr fun h0 => absurd h5 h0, ite_eq_left_iff.mpr fun h0 => absurd h5 h0]
            exact parseS254H_bounds s _ _
          · dsimp only [cp, a] at h5
            rw [ite_eq_right_iff.mpr fun h0 => absurd h0 h5, ite_eq_right_iff.mpr fun h0 => absurd h0 h5]
            exact sparseColValH_bounds s e cend col
termination_by cend - p
decreasing_by dsimp only [e, a] at *; omega

theorem sparseRowValH_bounds (s : List Nat) (p cend isConst col : Nat) :
    sparseRowValH s p cend isConst col 1 < P127 ∧ sparseRowValH s p cend isConst col 0 < P128 := by
  unfold sparseRowValH
  by_cases h1 : skipSp s p cend < p ∨ skipSp s p cend ≥ cend ∨ skipSp s p cend ≥ s.length
  · simp only [h1, ↓reduceIte]; exact ⟨hP127_pos, hP128_pos⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : skipSp s (skipSp s p cend + 1) cend < skipSp s p cend + 1 ∨
        skipSp s (skipSp s p cend + 1) cend > cend
    · simp only [h2, ↓reduceIte]; exact ⟨hP127_pos, hP128_pos⟩
    · simp only [h2, ↓reduceIte]
      by_cases h3 : tokEnd s (skipSp s (skipSp s p cend + 1) cend) cend <
          skipSp s (skipSp s p cend + 1) cend ∨
          tokEnd s (skipSp s (skipSp s p cend + 1) cend) cend > cend
      · simp only [h3, ↓reduceIte]; exact ⟨hP127_pos, hP128_pos⟩
      · simp only [h3, ↓reduceIte]
        by_cases h4 : isConst = 1
        · simp only [h4, ↓reduceIte]; exact parseS254H_bounds s _ _
        · simp only [h4, ↓reduceIte]; exact sparseColValH_bounds s _ cend col

theorem evalRowH_bounds (s : List Nat) (dictStart ql qend nr isConst col rowIdx : Nat) :
    evalRowH s dictStart ql qend nr isConst col rowIdx 1 < P127 ∧
    evalRowH s dictStart ql qend nr isConst col rowIdx 0 < P128 := by
  unfold evalRowH
  by_cases h1 : skipSp s ql qend < ql ∨ skipSp s ql qend ≥ qend ∨ skipSp s ql qend ≥ s.length
  · simp only [h1, ↓reduceIte]; exact ⟨hP127_pos, hP128_pos⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : findQPipe s (skipSp s ql qend + 1) qend < skipSp s ql qend + 1 ∨
        findQPipe s (skipSp s ql qend + 1) qend > qend
    · simp only [h2, ↓reduceIte]; exact ⟨hP127_pos, hP128_pos⟩
    · simp only [h2, ↓reduceIte]
      by_cases h3 : rowIdx < nr
      · simp only [h3, ↓reduceIte]
        by_cases h4 : nthDLine s dictStart ql (qIdAt s (skipSp s ql qend + 1) (findQPipe s (skipSp s ql qend + 1) qend) rowIdx) ≥ ql
        · simp only [h4, ↓reduceIte]; exact ⟨hP127_pos, hP128_pos⟩
        · simp only [h4, ↓reduceIte]
          by_cases h5 : lineCend s (nthDLine s dictStart ql (qIdAt s (skipSp s ql qend + 1) (findQPipe s (skipSp s ql qend + 1) qend) rowIdx)) <
              nthDLine s dictStart ql (qIdAt s (skipSp s ql qend + 1) (findQPipe s (skipSp s ql qend + 1) qend) rowIdx) ∨
              lineCend s (nthDLine s dictStart ql (qIdAt s (skipSp s ql qend + 1) (findQPipe s (skipSp s ql qend + 1) qend) rowIdx)) > s.length
          · simp only [h5, ↓reduceIte]; exact ⟨hP127_pos, hP128_pos⟩
          · simp only [h5, ↓reduceIte]; exact sparseRowValH_bounds s _ _ isConst col
      · simp only [h3, ↓reduceIte]
        by_cases h4 : qStepIdx s ql qend nr (rowIdx - nr) 0 ≥ rowIdx ∨
            qStepIdx s ql qend nr (rowIdx - nr) 1 ≥ rowIdx
        · simp only [h4, ↓reduceIte]; exact ⟨hP127_pos, hP128_pos⟩
        · simp only [h4, ↓reduceIte]
          exact s254Div_bounds (s254Add_lo_lt _ _ _ _) (qStepCoefH_lo_lt s ql qend _ 4)

theorem s254Mul_bounds {ah al xh xl : Nat} (hal : al < P128) (hxl : xl < P128) :
    s254MulH ah al xh xl 1 < P127 ∧ s254MulH ah al xh xl 0 < P128 := by
  unfold s254MulH
  by_cases hg : ah ≥ B126 ∨ xh ≥ P127 ∨ (ah = 0 ∧ al = 0) ∨ (xh = 0 ∧ xl = 0)
  · simp only [hg, ↓reduceIte]; exact ⟨hP127_pos, hP128_pos⟩
  · simp only [hg, ↓reduceIte]
    by_cases hxp : xh ≥ B126
    · simp only [hxp, ↓reduceIte]
      by_cases hm : mul254H ah al (xh - B126) xl 1 ≥ B126
      · rw [biasS254_ovf _ _ _ _ hm, biasS254_ovf _ _ _ _ hm]; exact ⟨hP127_pos, hP128_pos⟩
      · have ⟨_, hml, _⟩ := mul254H_sound (by omega) hal hxl (by omega : mul254H ah al (xh - B126) xl 1 < B126)
        exact biasS254_bounds (by omega) hml
    · simp only [hxp, ↓reduceIte]; unfold s254MulNegH
      have ⟨_, hbl, _⟩ := biasS254_neg_inv (xh := xh) (xl := xl) (by omega) hxl (by omega)
      by_cases hm : mul254H ah al (biasS254H 1 xh xl 1) (biasS254H 1 xh xl 0) 1 ≥ B126
      · rw [biasS254_ovf _ _ _ _ hm, biasS254_ovf _ _ _ _ hm]; exact ⟨hP127_pos, hP128_pos⟩
      · have ⟨_, hml, _⟩ := mul254H_sound (by omega) hal hbl
          (by omega : mul254H ah al (biasS254H 1 xh xl 1) (biasS254H 1 xh xl 0) 1 < B126)
        exact biasS254_bounds (by omega) hml

end Arith256Math
