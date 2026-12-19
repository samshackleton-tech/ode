import X86TabDec

/-!
Core byte-list, little-endian, ModRM/SIB/disp8/disp32, and prefix round-trip lemmas
used by both `X86TabSound` and `X86TabComplete`.
-/

namespace X86Tab

def modeScale (mode : Nat) : Nat :=
  if mode ≤ 1 then 1 else if mode = 2 then 4 else 64

def modeHasIdx (mode : Nat) : Bool :=
  mode == 1 || mode == 4

/-! ## Generic `List Nat` slice and byte helpers -/

theorem getD_eq_getElem {b : List Nat} {i : Nat} (h : i < b.length) :
    b.getD i 0 = b[i] := by
  simp [List.getD, List.getElem?_eq_getElem h]

theorem byte_lt_of_all {b : List Nat} (hb : ∀ x ∈ b, x < 256) {i : Nat} (h : i < b.length) :
    b.getD i 0 < 256 := by
  rw [getD_eq_getElem h]
  exact hb _ (List.getElem_mem h)

theorem bytesValid_iff {bs : List Nat} : bytesValid bs = true ↔ ∀ x ∈ bs, x < 256 := by
  unfold bytesValid
  simp [List.all_eq_true]

theorem bytesValid_take_drop {b : List Nat} (hb : ∀ x ∈ b, x < 256) (p k : Nat) :
    bytesValid ((b.drop p).take k) = true := by
  rw [bytesValid_iff]
  intro x hx
  exact hb x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

theorem take_drop_zero (b : List Nat) (p : Nat) : (b.drop p).take 0 = [] := rfl

theorem take_drop_succ {b : List Nat} {p k : Nat} (h : p + k < b.length) :
    (b.drop p).take (k + 1) = (b.drop p).take k ++ [b.getD (p + k) 0] := by
  have hk : k < (b.drop p).length := by simp; omega
  rw [List.take_succ_eq_append_getElem hk, getD_eq_getElem h]
  simp [List.getElem_drop]

theorem take_drop_add (b : List Nat) (p a c : Nat) :
    (b.drop p).take (a + c) = (b.drop p).take a ++ (b.drop (p + a)).take c := by
  rw [List.take_add, List.drop_drop]

theorem take_drop_one {b : List Nat} {p : Nat} (h : p < b.length) :
    (b.drop p).take 1 = [b.getD p 0] := by
  have := take_drop_succ (b := b) (p := p) (k := 0) (by omega)
  simpa using this

theorem take_drop_two {b : List Nat} {p : Nat} (h : p + 2 ≤ b.length) :
    (b.drop p).take 2 = [b.getD p 0, b.getD (p + 1) 0] := by
  rw [take_drop_succ (by omega), take_drop_one (by omega)]; rfl

theorem take_drop_three {b : List Nat} {p : Nat} (h : p + 3 ≤ b.length) :
    (b.drop p).take 3 = [b.getD p 0, b.getD (p + 1) 0, b.getD (p + 2) 0] := by
  rw [take_drop_succ (by omega), take_drop_two (by omega)]; rfl

theorem take_drop_four {b : List Nat} {p : Nat} (h : p + 4 ≤ b.length) :
    (b.drop p).take 4 = [b.getD p 0, b.getD (p + 1) 0, b.getD (p + 2) 0, b.getD (p + 3) 0] := by
  rw [take_drop_succ (by omega), take_drop_three (by omega)]; rfl

theorem take_drop_five {b : List Nat} {p : Nat} (h : p + 5 ≤ b.length) :
    (b.drop p).take 5 = [b.getD p 0, b.getD (p + 1) 0, b.getD (p + 2) 0, b.getD (p + 3) 0, b.getD (p + 4) 0] := by
  rw [take_drop_succ (by omega), take_drop_four (by omega)]; rfl

theorem take_drop_six {b : List Nat} {p : Nat} (h : p + 6 ≤ b.length) :
    (b.drop p).take 6 = [b.getD p 0, b.getD (p + 1) 0, b.getD (p + 2) 0, b.getD (p + 3) 0, b.getD (p + 4) 0, b.getD (p + 5) 0] := by
  rw [take_drop_succ (by omega), take_drop_five (by omega)]; rfl

theorem getD_append_mid {pre enc suf : List Nat} {k : Nat} (hk : k < enc.length) :
    (pre ++ enc ++ suf).getD (pre.length + k) 0 = enc[k] := by
  have hlt : pre.length + k < (pre ++ enc ++ suf).length := by simp; omega
  rw [getD_eq_getElem hlt]
  have h1 : pre.length + k < (pre ++ enc).length := by simp; omega
  rw [List.getElem_append_left h1, List.getElem_append_right (by omega)]
  simp

theorem getD_append_zero {pre enc suf : List Nat} (hk : 0 < enc.length) :
    (pre ++ enc ++ suf).getD pre.length 0 = enc[0] := by
  simpa using getD_append_mid (pre := pre) (enc := enc) (suf := suf) (k := 0) hk

theorem length_take_drop {b : List Nat} {p k : Nat} (h : p + k ≤ b.length) :
    ((b.drop p).take k).length = k := by
  simp; omega

/-! ## `u32` little-endian and signed `disp8 * scale8` round-trip -/

theorem rdU32LE_lt {b : List Nat} (hb : ∀ x ∈ b, x < 256) {p : Nat} (h : p + 4 ≤ b.length) :
    rdU32LE b p < 4294967296 := by
  unfold rdU32LE
  have h0 := byte_lt_of_all hb (i := p) (by omega)
  have h1 := byte_lt_of_all hb (i := p + 1) (by omega)
  have h2 := byte_lt_of_all hb (i := p + 2) (by omega)
  have h3 := byte_lt_of_all hb (i := p + 3) (by omega)
  omega

theorem encodeU32LE_rdU32LE {b : List Nat} (hb : ∀ x ∈ b, x < 256) {p : Nat} (h : p + 4 ≤ b.length) :
    encodeU32LE (rdU32LE b p) = (b.drop p).take 4 := by
  rw [take_drop_four h]
  unfold encodeU32LE rdU32LE
  have h0 := byte_lt_of_all hb (i := p) (by omega)
  have h1 := byte_lt_of_all hb (i := p + 1) (by omega)
  have h2 := byte_lt_of_all hb (i := p + 2) (by omega)
  have h3 := byte_lt_of_all hb (i := p + 3) (by omega)
  simp only [List.cons.injEq, and_true]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem rdU32LE_encodeU32LE {pre suf : List Nat} {d : Nat} (hd : d < 4294967296) :
    rdU32LE (pre ++ encodeU32LE d ++ suf) pre.length = d := by
  unfold rdU32LE
  have hlen : (encodeU32LE d).length = 4 := rfl
  have g0 := getD_append_mid (pre := pre) (enc := encodeU32LE d) (suf := suf) (k := 0) (by omega)
  have g1 := getD_append_mid (pre := pre) (enc := encodeU32LE d) (suf := suf) (k := 1) (by omega)
  have g2 := getD_append_mid (pre := pre) (enc := encodeU32LE d) (suf := suf) (k := 2) (by omega)
  have g3 := getD_append_mid (pre := pre) (enc := encodeU32LE d) (suf := suf) (k := 3) (by omega)
  simp only [Nat.add_zero] at g0
  rw [g0, g1, g2, g3]
  simp only [encodeU32LE, List.getElem_cons_zero, List.getElem_cons_succ]
  omega

def sx8Scaled (d8 scale8 : Nat) : Nat :=
  if d8 < 128 then d8 * scale8 else 4294967296 - (256 - d8) * scale8

theorem sx8Scaled_props {d8 scale8 : Nat} (hd : d8 < 256)
    (hs : scale8 = 1 ∨ scale8 = 4 ∨ scale8 = 64) :
    sx8Scaled d8 scale8 < 4294967296 ∧
    dispFits8 (sx8Scaled d8 scale8) scale8 = true ∧
    disp8Byte (sx8Scaled d8 scale8) scale8 = d8 ∧
    (sx8Scaled d8 scale8 = 0 ↔ d8 = 0) := by
  unfold sx8Scaled dispFits8 disp8Byte
  rcases hs with rfl | rfl | rfl
  · by_cases h : d8 < 128
    · simp only [h, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨by omega, ⟨by omega, Or.inl (by omega)⟩, ?_, by omega⟩
      have hc : d8 * 1 ≤ 127 * 1 := by omega
      simp only [hc, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨by omega, ⟨by omega, Or.inr (by omega)⟩, ?_, by omega⟩
      have hc : ¬(4294967296 - (256 - d8) * 1 ≤ 127 * 1) := by omega
      simp only [hc, ↓reduceIte]; omega
  · by_cases h : d8 < 128
    · simp only [h, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨by omega, ⟨by omega, Or.inl (by omega)⟩, ?_, by omega⟩
      have hc : d8 * 4 ≤ 127 * 4 := by omega
      simp only [hc, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨by omega, ⟨by omega, Or.inr (by omega)⟩, ?_, by omega⟩
      have hc : ¬(4294967296 - (256 - d8) * 4 ≤ 127 * 4) := by omega
      simp only [hc, ↓reduceIte]; omega
  · by_cases h : d8 < 128
    · simp only [h, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨by omega, ⟨by omega, Or.inl (by omega)⟩, ?_, by omega⟩
      have hc : d8 * 64 ≤ 127 * 64 := by omega
      simp only [hc, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨by omega, ⟨by omega, Or.inr (by omega)⟩, ?_, by omega⟩
      have hc : ¬(4294967296 - (256 - d8) * 64 ≤ 127 * 64) := by omega
      simp only [hc, ↓reduceIte]; omega

theorem disp8Byte_lt {d32 scale8 : Nat} (hd : d32 < 4294967296)
    (hs : scale8 = 1 ∨ scale8 = 4 ∨ scale8 = 64)
    (hf : dispFits8 d32 scale8 = true) :
    disp8Byte d32 scale8 < 256 ∧ (disp8Byte d32 scale8 = 0 ↔ d32 = 0) := by
  unfold dispFits8 at hf
  unfold disp8Byte
  rcases hs with rfl | rfl | rfl <;> simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hf <;> split <;> omega

theorem modeScale_cases {mode : Nat} : modeScale mode = 1 ∨ modeScale mode = 4 ∨ modeScale mode = 64 := by
  unfold modeScale
  by_cases h1 : mode ≤ 1
  · left; simp [h1]
  · by_cases h2 : mode = 2
    · right; left; simp [h2]
    · right; right; simp [h1, h2]

theorem dispFits8_mode_iff {d32 mode : Nat} (_hd : d32 < 4294967296) :
    dispFits8 d32 (modeScale mode) = true ↔
      if mode ≤ 1 then d32 ≤ 127 ∨ d32 ≥ 4294967168
      else if mode = 2 then d32 % 4 = 0 ∧ (d32 ≤ 508 ∨ d32 ≥ 4294966784)
      else d32 % 64 = 0 ∧ (d32 ≤ 8128 ∨ d32 ≥ 4294959104) := by
  unfold dispFits8 modeScale
  by_cases h1 : mode ≤ 1
  · simp [h1, Nat.mod_one]
  · by_cases h2 : mode = 2
    · simp [h2]
    · simp [h1, h2]

/-! ## Universal `parseMem` Soundness, Completeness, and `mem`/`memIdx` Disjointness -/

theorem parseDisp_sound {b : List Nat} (hb : ∀ x ∈ b, x < 256)
    {pos after md base7 mode tl : Nat}
    (hpos : pos + after ≤ b.length) (_ha : after = 1 ∨ after = 2) (hmd : md < 3) (_hb7 : base7 < 8)
    (_hm : mode < 5) (hres : parseDisp b pos after md base7 mode = tl) (hne : tl ≠ 0) :
    after ≤ tl ∧ tl ≤ after + 4 ∧ pos + tl ≤ b.length ∧
    ∃ disp, disp < 4294967296 ∧
      (let p :=
        if disp == 0 && base7 != 5 then (0, [])
        else if dispFits8 disp (modeScale mode) then (1, [disp8Byte disp (modeScale mode)])
        else (2, encodeU32LE disp)
       p.1 = md ∧ (b.drop (pos + after)).take (tl - after) = p.2) := by
  unfold parseDisp at hres
  dsimp only at hres
  by_cases h0 : md = 0
  · subst h0
    simp only [↓reduceIte] at hres
    by_cases h5 : base7 = 5
    · simp only [h5, ↓reduceIte] at hres; exact absurd hres.symm hne
    · simp only [h5, ↓reduceIte] at hres
      subst hres
      have hb0 : ((0 : Nat) == 0 && base7 != 5) = true := by simp [h5]
      refine ⟨by omega, by omega, by omega, 0, by omega, ?_⟩
      simp only [hb0, ↓reduceIte, Nat.sub_self, take_drop_zero, and_self]
  · by_cases h1 : md = 1
    · subst h1
      simp only [h0, ↓reduceIte] at hres
      by_cases hrem : b.length - pos < after + 1
      · simp only [hrem, ↓reduceIte] at hres; exact absurd hres.symm hne
      · simp only [hrem, ↓reduceIte] at hres
        by_cases hz : b.getD (pos + after) 0 = 0 ∧ base7 ≠ 5
        · rw [ite_eq_left hz] at hres; exact absurd hres.symm hne
        · rw [ite_eq_right hz] at hres
          subst hres
          have hlt : pos + after < b.length := by omega
          have hd8 : b.getD (pos + after) 0 < 256 := byte_lt_of_all hb hlt
          have hs := modeScale_cases (mode := mode)
          have hp := sx8Scaled_props hd8 hs
          refine ⟨by omega, by omega, by omega, sx8Scaled (b.getD (pos + after) 0) (modeScale mode), hp.1, ?_⟩
          have hb_cond : (sx8Scaled (b.getD (pos + after) 0) (modeScale mode) == 0 && base7 != 5) = false := by
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
            by_cases hb5 : base7 = 5
            · right; exact hb5
            · left; intro hsz; exact hz ⟨hp.2.2.2.mp hsz, hb5⟩
          simp only [hb_cond, Bool.false_eq_true, ↓reduceIte, hp.2.1, hp.2.2.1, Nat.add_sub_cancel_left]
          exact ⟨trivial, take_drop_one hlt⟩
    · have h2 : md = 2 := by omega
      subst h2
      simp only [h0, h1, ↓reduceIte] at hres
      by_cases hrem : b.length - pos < after + 4
      · simp only [hrem, ↓reduceIte] at hres; exact absurd hres.symm hne
      · simp only [hrem, ↓reduceIte] at hres
        have hlt4 : pos + after + 4 ≤ b.length := by omega
        have hd32 : rdU32LE b (pos + after) < 4294967296 := rdU32LE_lt hb hlt4
        by_cases hz : rdU32LE b (pos + after) = 0 ∧ base7 ≠ 5
        · rw [ite_eq_left hz] at hres; exact absurd hres.symm hne
        · rw [ite_eq_right hz] at hres
          have hfit_false : dispFits8 (rdU32LE b (pos + after)) (modeScale mode) = false ∧ tl = after + 4 := by
            have hiff := dispFits8_mode_iff (mode := mode) hd32
            by_cases hm1 : mode ≤ 1
            · simp only [hm1, ↓reduceIte] at hres hiff
              by_cases hc : rdU32LE b (pos + after) ≤ 127 ∨ rdU32LE b (pos + after) ≥ 4294967168
              · rw [ite_eq_left hc] at hres; exact absurd hres.symm hne
              · rw [ite_eq_right hc] at hres
                exact ⟨Bool.eq_false_iff.mpr (fun hf => hc (hiff.mp hf)), hres.symm⟩
            · by_cases hm2 : mode = 2
              · simp only [hm2, ↓reduceIte] at hres
                have hiff2 := dispFits8_mode_iff (mode := 2) hd32
                simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte] at hiff2
                by_cases hc : rdU32LE b (pos + after) % 4 = 0 ∧ (rdU32LE b (pos + after) ≤ 508 ∨ rdU32LE b (pos + after) ≥ 4294966784)
                · rw [ite_eq_left hc] at hres; exact absurd hres.symm hne
                · rw [ite_eq_right hc] at hres
                  exact ⟨Bool.eq_false_iff.mpr (fun hf => hc (hiff2.mp (hm2 ▸ hf))), hres.symm⟩
              · simp only [hm1, hm2, ↓reduceIte] at hres hiff
                by_cases hc : rdU32LE b (pos + after) % 64 = 0 ∧ (rdU32LE b (pos + after) ≤ 8128 ∨ rdU32LE b (pos + after) ≥ 4294959104)
                · rw [ite_eq_left hc] at hres; exact absurd hres.symm hne
                · rw [ite_eq_right hc] at hres
                  exact ⟨Bool.eq_false_iff.mpr (fun hf => hc (hiff.mp hf)), hres.symm⟩
          rcases hfit_false with ⟨hff, rfl⟩
          refine ⟨by omega, by omega, by omega, rdU32LE b (pos + after), hd32, ?_⟩
          have hb_cond : (rdU32LE b (pos + after) == 0 && base7 != 5) = false := by
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
            by_cases hb5 : base7 = 5
            · right; exact hb5
            · left; intro hsz; exact hz ⟨hsz, hb5⟩
          simp only [hb_cond, Bool.false_eq_true, ↓reduceIte, hff, Nat.add_sub_cancel_left]
          exact ⟨trivial, (encodeU32LE_rdU32LE hb hlt4).symm⟩

private theorem bool_or_false {p q : Bool} (hp : p = false) (hq : q = false) : (p || q) = false := by
  simp [hp, hq]

theorem parseMem_sound {b : List Nat} (hb : ∀ x ∈ b, x < 256)
    {pos rx rb mode tl : Nat}
    (hpos : pos < b.length) (hrx : rx < 2) (hrb : rb < 2) (hm : mode < 5)
    (hres : parseMem b pos (b.getD pos 0) rx mode = tl) (hne : tl ≠ 0) :
    1 ≤ tl ∧ tl ≤ 6 ∧ pos + tl ≤ b.length ∧
    ∃ base disp idx,
      encodeMemTail ((b.getD pos 0 / 8) % 8) base disp idx (modeHasIdx mode) (modeScale mode)
        = some (rx, rb, (b.drop pos).take tl) := by
  have hmrm : b.getD pos 0 < 256 := byte_lt_of_all hb hpos
  unfold parseMem at hres
  dsimp only at hres
  by_cases hbad : b.getD pos 0 / 64 ≥ 3 ∨ (b.getD pos 0 / 64 = 0 ∧ b.getD pos 0 % 8 = 5)
  · simp only [hbad, ↓reduceIte] at hres; exact absurd hres.symm hne
  · simp only [hbad, ↓reduceIte] at hres
    have hmd : b.getD pos 0 / 64 < 3 := by omega
    by_cases hhi : mode = 1 ∨ mode = 4
    · have hhi_b : modeHasIdx mode = true := by unfold modeHasIdx; rcases hhi with rfl | rfl <;> rfl
      have h1 : (if mode = 1 ∨ mode = 4 then (1 : Nat) else 0) = 1 := by simp [hhi]
      rw [h1] at hres
      simp only [↓reduceIte] at hres
      by_cases hlow : b.getD pos 0 % 8 ≠ 4 ∨ b.length - pos < 2
      · simp only [hlow, ↓reduceIte] at hres; exact absurd hres.symm hne
      · simp only [hlow, ↓reduceIte] at hres
        have hlow4 : b.getD pos 0 % 8 = 4 := by omega
        have hp1 : pos + 1 < b.length := by omega
        have hsib : b.getD (pos + 1) 0 < 256 := byte_lt_of_all hb hp1
        by_cases hsbad : b.getD (pos + 1) 0 / 64 ≠ 0 ∨ (b.getD (pos + 1) 0 / 8) % 8 + rx * 8 = 4
        · simp only [hsbad, ↓reduceIte] at hres; exact absurd hres.symm hne
        · simp only [hsbad, ↓reduceIte] at hres
          have hsc0 : b.getD (pos + 1) 0 / 64 = 0 := by omega
          have hidx4 : (b.getD (pos + 1) 0 / 8) % 8 + rx * 8 ≠ 4 := by omega
          obtain ⟨ha1, ha2, hlen, disp, hdisp, hm_eq, hdb⟩ :=
            parseDisp_sound hb (by omega) (Or.inr rfl) hmd (by omega) hm hres hne
          refine ⟨by omega, by omega, hlen, b.getD (pos + 1) 0 % 8 + rb * 8, disp, (b.getD (pos + 1) 0 / 8) % 8 + rx * 8, ?_⟩
          unfold encodeMemTail
          rw [hhi_b]
          have hnot1 : (decide (b.getD (pos + 1) 0 % 8 + rb * 8 ≥ 16) || decide (disp ≥ 4294967296)) = false :=
            bool_or_false (decide_eq_false (by omega)) (decide_eq_false (by omega))
          have hnot2 : (decide ((b.getD (pos + 1) 0 / 8) % 8 + rx * 8 ≥ 16) || ((b.getD (pos + 1) 0 / 8) % 8 + rx * 8 == 4)) = false :=
            bool_or_false (decide_eq_false (by omega)) (beq_false_of_ne hidx4)
          simp only [hnot1, hnot2, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            show (b.getD (pos + 1) 0 % 8 + rb * 8) % 8 = b.getD (pos + 1) 0 % 8 by omega,
            show (b.getD (pos + 1) 0 % 8 + rb * 8) / 8 = rb by omega,
            show ((b.getD (pos + 1) 0 / 8) % 8 + rx * 8) / 8 = rx by omega,
            show ((b.getD (pos + 1) 0 / 8) % 8 + rx * 8) % 8 = (b.getD (pos + 1) 0 / 8) % 8 by omega]
          have hmrm_eq : (b.getD pos 0 / 64) * 64 + ((b.getD pos 0 / 8) % 8) * 8 + 4 = b.getD pos 0 := by omega
          have hsib_eq : ((b.getD (pos + 1) 0 / 8) % 8) * 8 + b.getD (pos + 1) 0 % 8 = b.getD (pos + 1) 0 := by omega
          have htake : (b.drop pos).take tl = b.getD pos 0 :: b.getD (pos + 1) 0 :: (b.drop (pos + 2)).take (tl - 2) := by
            conv => lhs; rw [show tl = 2 + (tl - 2) by omega]
            rw [take_drop_add, take_drop_two (by omega)]; rfl
          rw [htake, hdb, hm_eq, hmrm_eq, hsib_eq]
          rfl
    · have hhi_b : modeHasIdx mode = false := by
        unfold modeHasIdx
        have : mode ≠ 1 ∧ mode ≠ 4 := ⟨fun h => hhi (Or.inl h), fun h => hhi (Or.inr h)⟩
        simp [this.1, this.2]
      have h0 : (if mode = 1 ∨ mode = 4 then (1 : Nat) else 0) = 0 := by simp [hhi]
      rw [h0, ite_eq_right (by omega : ¬((0 : Nat) = 1))] at hres
      by_cases hrx0 : rx ≠ 0
      · rw [ite_eq_left hrx0] at hres; exact absurd hres.symm hne
      · rw [ite_eq_right hrx0] at hres
        have hrxz : rx = 0 := by omega
        subst hrxz
        by_cases hlow4 : b.getD pos 0 % 8 = 4
        · simp only [hlow4, ↓reduceIte] at hres
          by_cases hsibok : b.length - pos < 2 ∨ b.getD (pos + 1) 0 ≠ 36
          · simp only [hsibok, ↓reduceIte] at hres; exact absurd hres.symm hne
          · simp only [hsibok, ↓reduceIte] at hres
            have hsib36 : b.getD (pos + 1) 0 = 36 := by omega
            obtain ⟨ha1, ha2, hlen, disp, hdisp, hm_eq, hdb⟩ :=
              parseDisp_sound hb (by omega) (Or.inr rfl) hmd (by omega) hm hres hne
            refine ⟨by omega, by omega, hlen, 4 + rb * 8, disp, 0, ?_⟩
            unfold encodeMemTail
            rw [hhi_b]
            have hnot1 : (decide (4 + rb * 8 ≥ 16) || decide (disp ≥ 4294967296)) = false :=
              bool_or_false (decide_eq_false (by omega)) (decide_eq_false (by omega))
            simp only [hnot1, Bool.false_and, Bool.not_false, Bool.true_and, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              show (4 + rb * 8) % 8 = 4 by omega,
              show (4 + rb * 8) / 8 = rb by omega, beq_self_eq_true]
            have hmrm_eq : (b.getD pos 0 / 64) * 64 + ((b.getD pos 0 / 8) % 8) * 8 + 4 = b.getD pos 0 := by omega
            have htake : (b.drop pos).take tl = b.getD pos 0 :: 36 :: (b.drop (pos + 2)).take (tl - 2) := by
              conv => lhs; rw [show tl = 2 + (tl - 2) by omega]
              rw [take_drop_add, take_drop_two (by omega), hsib36]; rfl
            rw [htake, hdb, hm_eq, hmrm_eq]
            rfl
        · simp only [hlow4, ↓reduceIte] at hres
          obtain ⟨ha1, ha2, hlen, disp, hdisp, hm_eq, hdb⟩ :=
            parseDisp_sound hb (by omega) (Or.inl rfl) hmd (by omega) hm hres hne
          refine ⟨by omega, by omega, hlen, b.getD pos 0 % 8 + rb * 8, disp, 0, ?_⟩
          unfold encodeMemTail
          rw [hhi_b]
          have hnot1 : (decide (b.getD pos 0 % 8 + rb * 8 ≥ 16) || decide (disp ≥ 4294967296)) = false :=
            bool_or_false (decide_eq_false (by omega)) (decide_eq_false (by omega))
          simp only [hnot1, Bool.false_and, Bool.not_false, Bool.true_and, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            show (b.getD pos 0 % 8 + rb * 8) % 8 = b.getD pos 0 % 8 by omega,
            show (b.getD pos 0 % 8 + rb * 8) / 8 = rb by omega,
            show (b.getD pos 0 % 8 == 4) = false from beq_false_of_ne hlow4]
          have hmrm_eq : (b.getD pos 0 / 64) * 64 + ((b.getD pos 0 / 8) % 8) * 8 + b.getD pos 0 % 8 = b.getD pos 0 := by omega
          have htake : (b.drop pos).take tl = b.getD pos 0 :: (b.drop (pos + 1)).take (tl - 1) := by
            conv => lhs; rw [show tl = 1 + (tl - 1) by omega]
            rw [take_drop_add, take_drop_one hpos]; rfl
          rw [htake, hdb, hm_eq, hmrm_eq]
          rfl

theorem parseDisp_complete {base7 disp mode : Nat} {pre head suf : List Nat}
    (_hb7 : base7 < 8) (hdisp : disp < 4294967296) (_hm : mode < 5) (_hhead : head.length = 1 ∨ head.length = 2) :
    let p :=
      if disp == 0 && base7 != 5 then (0, [])
      else if dispFits8 disp (modeScale mode) then (1, [disp8Byte disp (modeScale mode)])
      else (2, encodeU32LE disp)
    p.1 < 3 ∧ ¬(p.1 = 0 ∧ base7 = 5) ∧
    parseDisp (pre ++ (head ++ p.2) ++ suf) pre.length head.length p.1 base7 mode = head.length + p.2.length := by
  have hsc := modeScale_cases (mode := mode)
  by_cases hmd0 : disp = 0 ∧ base7 ≠ 5
  · have hb0 : (disp == 0 && base7 != 5) = true := by simp [hmd0.1, hmd0.2]
    simp only [hb0, ↓reduceIte]
    refine ⟨by omega, by omega, ?_⟩
    unfold parseDisp
    simp only [↓reduceIte, hmd0.2, List.length_nil, Nat.add_zero]
  · have hb0 : (disp == 0 && base7 != 5) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
      by_cases hb5 : base7 = 5
      · right; exact hb5
      · left; intro hd0; exact hmd0 ⟨hd0, hb5⟩
    by_cases hf8 : dispFits8 disp (modeScale mode) = true
    · simp only [hb0, Bool.false_eq_true, ↓reduceIte, hf8]
      refine ⟨by omega, by omega, ?_⟩
      have hd8 := disp8Byte_lt hdisp hsc hf8
      have hnotz : ¬(disp8Byte disp (modeScale mode) = 0 ∧ base7 ≠ 5) := fun ⟨hz, h5⟩ => hmd0 ⟨hd8.2.mp hz, h5⟩
      unfold parseDisp
      have hrem : ¬((pre ++ (head ++ [disp8Byte disp (modeScale mode)]) ++ suf).length - pre.length < head.length + 1) := by
        simp
      have hget : (pre ++ (head ++ [disp8Byte disp (modeScale mode)]) ++ suf).getD (pre.length + head.length) 0 =
          disp8Byte disp (modeScale mode) := by
        have hsp : pre ++ (head ++ [disp8Byte disp (modeScale mode)]) ++ suf =
            (pre ++ head) ++ [disp8Byte disp (modeScale mode)] ++ suf := by simp [List.append_assoc]
        rw [hsp, ← List.length_append]
        exact getD_append_zero (pre := pre ++ head) (enc := [disp8Byte disp (modeScale mode)]) (suf := suf) (by simp)
      simp only [show ¬((1 : Nat) = 0) by omega, ↓reduceIte, hrem, hget, hnotz, List.length_cons, List.length_nil]
    · simp only [hb0, Bool.false_eq_true, ↓reduceIte, hf8]
      refine ⟨by omega, by omega, ?_⟩
      have hiff := dispFits8_mode_iff (mode := mode) hdisp
      unfold parseDisp
      have hrem : ¬((pre ++ (head ++ encodeU32LE disp) ++ suf).length - pre.length < head.length + 4) := by
        simp [encodeU32LE]
      have hrd : rdU32LE (pre ++ (head ++ encodeU32LE disp) ++ suf) (pre.length + head.length) = disp := by
        have hsp : pre ++ (head ++ encodeU32LE disp) ++ suf = (pre ++ head) ++ encodeU32LE disp ++ suf := by
          simp [List.append_assoc]
        rw [hsp]
        simpa [List.length_append] using rdU32LE_encodeU32LE (pre := pre ++ head) (suf := suf) hdisp
      have hlen4 : (encodeU32LE disp).length = 4 := rfl
      simp only [show ¬((2 : Nat) = 0) by omega, show ¬((2 : Nat) = 1) by omega, ↓reduceIte, hrem, hrd, hmd0, hlen4]
      by_cases hm1 : mode ≤ 1
      · simp only [hm1, ↓reduceIte] at hiff ⊢
        have hnc : ¬(disp ≤ 127 ∨ disp ≥ 4294967168) := fun h => hf8 (hiff.mpr h)
        simp only [hnc, ↓reduceIte]
      · by_cases hm2 : mode = 2
        · subst hm2
          simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte] at hiff ⊢
          have hnc : ¬(disp % 4 = 0 ∧ (disp ≤ 508 ∨ disp ≥ 4294966784)) := fun h => hf8 (hiff.mpr h)
          simp only [hnc, ↓reduceIte]
        · simp only [hm1, hm2, ↓reduceIte] at hiff ⊢
          have hnc : ¬(disp % 64 = 0 ∧ (disp ≤ 8128 ∨ disp ≥ 4294959104)) := fun h => hf8 (hiff.mpr h)
          simp only [hnc, ↓reduceIte]

theorem parseMem_complete {reg3 base disp idx mode rx rb : Nat} {tail pre suf : List Nat}
    (hreg : reg3 < 8) (hm : mode < 5)
    (he : encodeMemTail reg3 base disp idx (modeHasIdx mode) (modeScale mode) = some (rx, rb, tail)) :
    ∃ mrm rest,
      tail = mrm :: rest ∧ mrm < 256 ∧ mrm / 64 < 3 ∧ ¬(mrm / 64 = 0 ∧ mrm % 8 = 5) ∧
      (mrm / 8) % 8 = reg3 ∧
      parseMem (pre ++ tail ++ suf) pre.length mrm rx mode = tail.length ∧
      (modeHasIdx mode = true → parseMem (pre ++ tail ++ suf) pre.length mrm rx (mode - 1) = 0) := by
  unfold encodeMemTail at he
  by_cases hbd : base ≥ 16 ∨ disp ≥ 4294967296
  · have hbt : (decide (base ≥ 16) || decide (disp ≥ 4294967296)) = true := by
      rcases hbd with h | h <;> simp [h]
    simp [hbt] at he
  · have hbf : (decide (base ≥ 16) || decide (disp ≥ 4294967296)) = false :=
      bool_or_false (decide_eq_false (by omega)) (decide_eq_false (by omega))
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at he
    have hbase : base < 16 := by omega
    have hdisp : disp < 4294967296 := by omega
    obtain ⟨md, db, hpair⟩ : ∃ md db,
        (if disp == 0 && base % 8 != 5 then (0, [])
         else if dispFits8 disp (modeScale mode) then (1, [disp8Byte disp (modeScale mode)])
         else (2, encodeU32LE disp)) = (md, db) := ⟨_, _, rfl⟩
    by_cases hhi : modeHasIdx mode = true
    · rw [hhi] at he
      by_cases hix : idx ≥ 16 ∨ idx = 4
      · have hixt : (decide (idx ≥ 16) || idx == 4) = true := by rcases hix with h | h <;> simp [h]
        simp [hixt] at he
      · have hixf : (decide (idx ≥ 16) || idx == 4) = false :=
          bool_or_false (decide_eq_false (by omega)) (beq_false_of_ne (by omega))
        simp only [hixf, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at he
        rw [hpair] at he
        have hidx : idx < 16 := by omega
        have hidx4 : idx ≠ 4 := by omega
        have hmod14 : mode = 1 ∨ mode = 4 := by unfold modeHasIdx at hhi; simp at hhi; omega
        have hdp := parseDisp_complete (base7 := base % 8) (disp := disp) (mode := mode)
          (pre := pre) (head := [md * 64 + reg3 * 8 + 4, (idx % 8) * 8 + base % 8]) (suf := suf)
          (by omega) hdisp hm (Or.inr rfl)
        dsimp only at hdp
        rw [hpair] at hdp
        rcases hdp with ⟨hmd_lt, _, hpd⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl, rfl⟩
        refine ⟨md * 64 + reg3 * 8 + 4, ((idx % 8) * 8 + base % 8) :: db, rfl, by omega, by omega, by omega, by omega, ?_, ?_⟩
        · unfold parseMem
          have hrem : ¬((pre ++ (md * 64 + reg3 * 8 + 4) :: ((idx % 8) * 8 + base % 8) :: db ++ suf).length - pre.length < 2) := by
            simp
          have g1 : (pre ++ (md * 64 + reg3 * 8 + 4) :: ((idx % 8) * 8 + base % 8) :: db ++ suf).getD (pre.length + 1) 0 =
              (idx % 8) * 8 + base % 8 :=
            getD_append_mid (pre := pre) (enc := (md * 64 + reg3 * 8 + 4) :: ((idx % 8) * 8 + base % 8) :: db) (suf := suf) (k := 1) (by simp)
          have h1_eq : (if mode = 1 ∨ mode = 4 then (1 : Nat) else 0) = 1 := by simp [hmod14]
          dsimp only
          simp only [List.singleton_append]
          rw [show (md * 64 + reg3 * 8 + 4) / 64 = md by omega,
              show (md * 64 + reg3 * 8 + 4) % 8 = 4 by omega, h1_eq,
              ite_eq_right (show ¬(md ≥ 3 ∨ md = 0 ∧ (4 : Nat) = 5) by omega),
              ite_eq_left rfl,
              ite_eq_right (show ¬((4 : Nat) ≠ 4 ∨ (pre ++ (md * 64 + reg3 * 8 + 4) :: ((idx % 8) * 8 + base % 8) :: db ++ suf).length - pre.length < 2) by
                intro h; rcases h with h | h; exact h rfl; exact hrem h),
              g1,
              show ((idx % 8) * 8 + base % 8) / 64 = 0 by omega,
              show (((idx % 8) * 8 + base % 8) / 8) % 8 + idx / 8 * 8 = idx by omega,
              show ((idx % 8) * 8 + base % 8) % 8 = base % 8 by omega,
              ite_eq_right (show ¬((0 : Nat) ≠ 0 ∨ idx = 4) by omega)]
          simpa [List.length_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hpd
        · intro _
          unfold parseMem
          have hm' : ¬(mode - 1 = 1 ∨ mode - 1 = 4) := by omega
          have h0_eq : (if mode - 1 = 1 ∨ mode - 1 = 4 then (1 : Nat) else 0) = 0 := by
            simp only [hm', ↓reduceIte]
          have g1 : (pre ++ (md * 64 + reg3 * 8 + 4) :: ((idx % 8) * 8 + base % 8) :: db ++ suf).getD (pre.length + 1) 0 =
              (idx % 8) * 8 + base % 8 :=
            getD_append_mid (pre := pre) (enc := (md * 64 + reg3 * 8 + 4) :: ((idx % 8) * 8 + base % 8) :: db) (suf := suf) (k := 1) (by simp)
          dsimp only
          simp only [List.singleton_append]
          rw [show (md * 64 + reg3 * 8 + 4) / 64 = md by omega,
              show (md * 64 + reg3 * 8 + 4) % 8 = 4 by omega, h0_eq,
              ite_eq_right (show ¬(md ≥ 3 ∨ md = 0 ∧ (4 : Nat) = 5) by omega),
              ite_eq_right (show ¬((0 : Nat) = 1) by omega)]
          by_cases hrx0 : idx / 8 = 0
          · have hne36 : (idx % 8) * 8 + base % 8 ≠ 36 := by omega
            rw [hrx0, ite_eq_right (show ¬((0 : Nat) ≠ 0) by omega), ite_eq_left rfl, g1,
                ite_eq_left (Or.inr hne36)]
          · rw [ite_eq_left hrx0]
    · have hhi_f : modeHasIdx mode = false := Bool.eq_false_iff.mpr hhi
      rw [hhi_f] at he
      by_cases hix0 : idx ≠ 0
      · have hne : (idx != 0) = true := bne_iff_ne.mpr hix0
        simp [hne] at he
      · have hiz : idx = 0 := by omega
        subst hiz
        simp only [Bool.false_and, Bool.not_false, Bool.true_and, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at he
        rw [hpair] at he
        have hmode_no : ¬(mode = 1 ∨ mode = 4) := by
          intro h; rcases h with rfl | rfl <;> simp [modeHasIdx] at hhi_f
        have h0_eq : (if mode = 1 ∨ mode = 4 then (1 : Nat) else 0) = 0 := by simp only [hmode_no, ↓reduceIte]
        by_cases hb4 : base % 8 = 4
        · simp only [hb4, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
          rcases he with ⟨rfl, rfl, rfl⟩
          have hdp := parseDisp_complete (base7 := 4) (disp := disp) (mode := mode)
            (pre := pre) (head := [md * 64 + reg3 * 8 + 4, 36]) (suf := suf)
            (by omega) hdisp hm (Or.inr rfl)
          dsimp only at hdp
          rw [← hb4, hpair] at hdp
          rcases hdp with ⟨hmd_lt, _, hpd⟩
          refine ⟨md * 64 + reg3 * 8 + 4, 36 :: db, rfl, by omega, by omega, by omega, by omega, ?_, fun hc => absurd hc hhi⟩
          unfold parseMem
          have hrem : ¬((pre ++ (md * 64 + reg3 * 8 + 4) :: 36 :: db ++ suf).length - pre.length < 2) := by
            simp
          have g1 : (pre ++ (md * 64 + reg3 * 8 + 4) :: 36 :: db ++ suf).getD (pre.length + 1) 0 = 36 :=
            getD_append_mid (pre := pre) (enc := (md * 64 + reg3 * 8 + 4) :: 36 :: db) (suf := suf) (k := 1) (by simp)
          dsimp only
          simp only [List.singleton_append]
          rw [show (md * 64 + reg3 * 8 + 4) / 64 = md by omega,
              show (md * 64 + reg3 * 8 + 4) % 8 = 4 by omega, h0_eq,
              ite_eq_right (show ¬(md ≥ 3 ∨ md = 0 ∧ (4 : Nat) = 5) by omega),
              ite_eq_right (show ¬((0 : Nat) = 1) by omega),
              ite_eq_right (show ¬((0 : Nat) ≠ 0) by omega),
              ite_eq_left rfl, g1,
              ite_eq_right (show ¬((pre ++ (md * 64 + reg3 * 8 + 4) :: 36 :: db ++ suf).length - pre.length < 2 ∨ (36 : Nat) ≠ 36) by
                intro h; rcases h with h | h; exact hrem h; exact h rfl)]
          simpa [hb4, List.length_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hpd
        · have hb4f : (base % 8 == 4) = false := beq_false_of_ne hb4
          simp only [hb4f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
          rcases he with ⟨rfl, rfl, rfl⟩
          have hdp := parseDisp_complete (base7 := base % 8) (disp := disp) (mode := mode)
            (pre := pre) (head := [md * 64 + reg3 * 8 + base % 8]) (suf := suf)
            (by omega) hdisp hm (Or.inl rfl)
          dsimp only at hdp
          rw [hpair] at hdp
          rcases hdp with ⟨hmd_lt, hnot05, hpd⟩
          refine ⟨md * 64 + reg3 * 8 + base % 8, db, rfl, by omega, by omega, by omega, by omega, ?_, fun hc => absurd hc hhi⟩
          unfold parseMem
          dsimp only
          rw [show (md * 64 + reg3 * 8 + base % 8) / 64 = md by omega,
              show (md * 64 + reg3 * 8 + base % 8) % 8 = base % 8 by omega, h0_eq]
          simp only [show ¬(md ≥ 3 ∨ md = 0 ∧ base % 8 = 5) by omega,
            show ¬((0 : Nat) = 1) by omega, show ¬((0 : Nat) ≠ 0) by omega, hb4, ↓reduceIte]
          simpa [List.length_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hpd

end X86Tab
