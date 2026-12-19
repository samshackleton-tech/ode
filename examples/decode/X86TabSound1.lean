import X86TabSound

/-!
Soundness of `decLit`, `decEvex`, and `decVex` against `specWays` / `encodeWay`.
-/

namespace X86Tab

theorem sound_if {P : Prop} [Decidable P] {a b : Nat} {Q : Nat → Prop}
    (ht : P → a ≠ 0 → Q a) (hf : ¬P → b ≠ 0 → Q b) :
    (if P then a else b) ≠ 0 → Q (if P then a else b) := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte]; exact ht hp
  · simp only [hp, ↓reduceIte]; exact hf hp

theorem sound_elif {P : Prop} [Decidable P] {a b : Nat} {Q : Nat → Prop}
    (ht : P → a ≠ 0 → Q a) (hf : b ≠ 0 → Q b) :
    (if P then a else b) ≠ 0 → Q (if P then a else b) :=
  sound_if ht (fun _ => hf)

theorem sound_zero {Q : Nat → Prop} : (0 : Nat) ≠ 0 → Q 0 := fun h => (h rfl).elim

theorem take_drop_cons {b : List Nat} {p n : Nat} (h : p < b.length) :
    (b.drop p).take (n + 1) = b.getD p 0 :: (b.drop (p + 1)).take n := by
  have h1 : (b.drop p).take (1 + n) = (b.drop p).take 1 ++ (b.drop (p + 1)).take n := take_drop_add b p 1 n
  rw [Nat.add_comm] at h1
  rw [h1, take_drop_one h]
  rfl

private theorem mk_lit_at {b : List Nat} {at_ k n rid wid : Nat} {lit : List Nat}
    (hk : k < 184) (hkind : (wayAt k).kind = .lit) (hnd : (wayAt k).need = 0)
    (hrid : (wayAt k).rowId = rid) (hwid : (wayAt k).wayId = wid)
    (hlit : (wayAt k).lit = lit) (hlen : lit.length = n)
    (h1 : 1 ≤ n) (h15 : n ≤ 15) (hbnd : at_ + n ≤ b.length)
    (heq : (b.drop at_).take n = lit) :
    MatchesWay specWays b at_ (packRes rid wid 0 n) := by
  have h := mk_lit (b := b) (at_ := at_) (w := wayAt k) (wayAt_mem k hk) hkind hnd (by rw [hlit, hlen]; exact h1)
    (by rw [hlit, hlen]; exact h15) (by rw [hlit, hlen]; exact hbnd) (by rw [hlit, hlen]; exact heq)
  rwa [hrid, hwid, hlit, hlen] at h

private theorem isNopTail9_slice {b : List Nat} {pos : Nat} (h : isNopTail9 b pos = 1) :
    pos + 9 ≤ b.length ∧ (b.drop pos).take 9 = [46, 15, 31, 132, 0, 0, 0, 0, 0] := by
  unfold isNopTail9 at h
  by_cases hc : pos + 9 ≤ b.length
      ∧ b.getD pos 0 = 46 ∧ b.getD (pos + 1) 0 = 15 ∧ b.getD (pos + 2) 0 = 31 ∧ b.getD (pos + 3) 0 = 132
      ∧ b.getD (pos + 4) 0 = 0 ∧ b.getD (pos + 5) 0 = 0 ∧ b.getD (pos + 6) 0 = 0 ∧ b.getD (pos + 7) 0 = 0
      ∧ b.getD (pos + 8) 0 = 0
  · rcases hc with ⟨hl, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨hl, ?_⟩
    rw [take_drop_cons (by omega), h0, take_drop_cons (by omega), h1,
        take_drop_cons (by omega), h2, take_drop_cons (by omega), h3,
        take_drop_cons (by omega), h4, take_drop_cons (by omega), h5,
        take_drop_cons (by omega), h6, take_drop_cons (by omega), h7,
        take_drop_cons (by omega), h8, take_drop_zero]
  · simp only [hc, ↓reduceIte] at h; contradiction

private theorem decLit66_sound {b : List Nat} {at_ : Nat} :
    decLit66 b at_ ≠ 0 → MatchesWay specWays b at_ (decLit66 b at_) := by
  unfold decLit66; dsimp only
  refine sound_if (fun _ => sound_zero) (fun h0 => ?_)
  have hb0 : b.getD at_ 0 = 102 := by omega
  have hrem2 : at_ + 2 ≤ b.length := by omega
  refine sound_elif (fun h1 _ => mk_lit_at (k := 90) (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide) hrem2
    (by rw [take_drop_cons (by omega), hb0, take_drop_cons (by omega), h1, take_drop_zero]; rfl)) ?_
  refine sound_elif (fun h2 => ?_) ?_
  · refine sound_elif (fun h3 _ => mk_lit_at (k := 94) (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by omega)
      (by rw [take_drop_cons (by omega), hb0, take_drop_cons (by omega), h2.2.1, take_drop_cons (by omega), h2.2.2,
              take_drop_cons (by omega), h3.1, take_drop_cons (by omega), h3.2.1, take_drop_cons (by omega), h3.2.2, take_drop_zero]; rfl)) ?_
    refine sound_elif (fun h4 _ => mk_lit_at (k := 97) (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by omega)
      (by rw [take_drop_cons (by omega), hb0, take_drop_cons (by omega), h2.2.1, take_drop_cons (by omega), h2.2.2,
              take_drop_cons (by omega), h4.2.1, take_drop_cons (by omega), h4.2.2.1, take_drop_cons (by omega), h4.2.2.2.1,
              take_drop_cons (by omega), h4.2.2.2.2.1, take_drop_cons (by omega), h4.2.2.2.2.2.1,
              take_drop_cons (by omega), h4.2.2.2.2.2.2, take_drop_zero]; rfl)) sound_zero
  · refine sound_elif (fun h5 _ => by
      obtain ⟨hl, hs⟩ := isNopTail9_slice h5
      exact mk_lit_at (k := 98) (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by omega)
        (by rw [take_drop_cons (by omega), hb0, hs]; rfl)) ?_
    refine sound_elif (fun h6 _ => by
      obtain ⟨hl, hs⟩ := isNopTail9_slice h6.2.2
      exact mk_lit_at (k := 99) (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by omega)
        (by rw [take_drop_cons (by omega), hb0, take_drop_cons (by omega), h6.2.1, hs]; rfl)) ?_
    refine sound_elif (fun h7 _ => by
      obtain ⟨hl, hs⟩ := isNopTail9_slice h7.2.2.2
      exact mk_lit_at (k := 100) (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by omega)
        (by rw [take_drop_cons (by omega), hb0, take_drop_cons (by omega), h7.2.1, take_drop_cons (by omega), h7.2.2.1, hs]; rfl)) ?_
    refine sound_elif (fun h8 _ => by
      obtain ⟨hl, hs⟩ := isNopTail9_slice h8.2.2.2.2
      exact mk_lit_at (k := 101) (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by omega)
        (by rw [take_drop_cons (by omega), hb0, take_drop_cons (by omega), h8.2.1, take_drop_cons (by omega), h8.2.2.1,
                take_drop_cons (by omega), h8.2.2.2.1, hs]; rfl)) ?_
    refine sound_elif (fun h9 _ => by
      obtain ⟨hl, hs⟩ := isNopTail9_slice h9.2.2.2.2.2
      exact mk_lit_at (k := 102) (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by omega)
        (by rw [take_drop_cons (by omega), hb0, take_drop_cons (by omega), h9.2.1, take_drop_cons (by omega), h9.2.2.1,
                take_drop_cons (by omega), h9.2.2.2.1, take_drop_cons (by omega), h9.2.2.2.2.1, hs]; rfl)) ?_
    refine sound_elif (fun h10 _ => by
      obtain ⟨hl, hs⟩ := isNopTail9_slice h10.2.2.2.2.2.2
      exact mk_lit_at (k := 103) (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by omega)
        (by rw [take_drop_cons (by omega), hb0, take_drop_cons (by omega), h10.2.1, take_drop_cons (by omega), h10.2.2.1,
                take_drop_cons (by omega), h10.2.2.2.1, take_drop_cons (by omega), h10.2.2.2.2.1,
                take_drop_cons (by omega), h10.2.2.2.2.2.1, hs]; rfl)) sound_zero

theorem decLit_sound {b : List Nat} {at_ : Nat} :
    decLit b at_ ≠ 0 → MatchesWay specWays b at_ (decLit b at_) := by
  unfold decLit; dsimp only
  refine sound_if (fun _ => sound_zero) (fun h0 => ?_)
  refine sound_elif (fun h1 _ => mk_lit_at (k := 73) (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by omega)
    (by rw [take_drop_cons (by omega), h1, take_drop_zero]; rfl)) ?_
  refine sound_elif (fun h2 _ => mk_lit_at (k := 89) (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by omega)
    (by rw [take_drop_cons (by omega), h2, take_drop_zero]; rfl)) ?_
  refine sound_elif (fun h3 => ?_) ?_
  · refine sound_elif (fun h4 _ => mk_lit_at (k := 74) (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by omega)
      (by rw [take_drop_cons (by omega), h3, take_drop_cons (by omega), h4.2, take_drop_zero]; rfl)) ?_
    refine sound_elif (fun h5 => ?_) sound_zero
    refine sound_elif (fun h6 _ => mk_lit_at (k := 91) (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by omega)
      (by rw [take_drop_cons (by omega), h3, take_drop_cons (by omega), h5.2, take_drop_cons (by omega), h6, take_drop_zero]; rfl)) ?_
    refine sound_elif (fun h7 _ => mk_lit_at (k := 92) (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by omega)
      (by rw [take_drop_cons (by omega), h3, take_drop_cons (by omega), h5.2, take_drop_cons (by omega), h7.1,
              take_drop_cons (by omega), h7.2.2, take_drop_zero]; rfl)) ?_
    refine sound_elif (fun h8 _ => mk_lit_at (k := 93) (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by omega)
      (by rw [take_drop_cons (by omega), h3, take_drop_cons (by omega), h5.2, take_drop_cons (by omega), h8.1,
              take_drop_cons (by omega), h8.2.2.1, take_drop_cons (by omega), h8.2.2.2, take_drop_zero]; rfl)) ?_
    refine sound_elif (fun h9 _ => mk_lit_at (k := 95) (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by omega)
      (by rw [take_drop_cons (by omega), h3, take_drop_cons (by omega), h5.2, take_drop_cons (by omega), h9.1,
              take_drop_cons (by omega), h9.2.2.1, take_drop_cons (by omega), h9.2.2.2.1,
              take_drop_cons (by omega), h9.2.2.2.2.1, take_drop_cons (by omega), h9.2.2.2.2.2, take_drop_zero]; rfl)) ?_
    refine sound_elif (fun h10 _ => mk_lit_at (k := 96) (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by omega)
      (by rw [take_drop_cons (by omega), h3, take_drop_cons (by omega), h5.2, take_drop_cons (by omega), h10.1,
              take_drop_cons (by omega), h10.2.2.1, take_drop_cons (by omega), h10.2.2.2.1,
              take_drop_cons (by omega), h10.2.2.2.2.1, take_drop_cons (by omega), h10.2.2.2.2.2.1,
              take_drop_cons (by omega), h10.2.2.2.2.2.2, take_drop_zero]; rfl)) sound_zero
  · refine sound_elif (fun h11 => ?_) ?_
    · refine sound_elif (fun h12 _ => mk_lit_at (k := 104) (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by omega)
        (by rw [take_drop_cons (by omega), h11, take_drop_cons (by omega), h12.2.1,
                take_drop_cons (by omega), h12.2.2.1, take_drop_cons (by omega), h12.2.2.2, take_drop_zero]; rfl)) sound_zero
    · refine sound_elif (fun _ => decLit66_sound) sound_zero

/-! ## EVEX soundness -/

private theorem decEvexMem_sound {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ : Nat}
    (hrem : at_ + 6 ≤ b.length) (hb0 : b.getD at_ 0 = 98)
    (h0_3 : (b.getD (at_ + 1) 0 / 8) % 2 = 0) (h1_2 : (b.getD (at_ + 2) 0 / 4) % 2 = 1)
    (h2_7 : b.getD (at_ + 3) 0 / 128 = 0) (h2_4 : (b.getD (at_ + 3) 0 / 16) % 2 = 0)
    (hl2 : (b.getD (at_ + 3) 0 / 32) % 4 = 2) :
    decEvexMem b at_ ≠ 0 → MatchesWay specWays b at_ (decEvexMem b at_) := by
  unfold decEvexMem; dsimp only
  refine sound_if (fun _ => sound_zero) (fun h0 => ?_)
  have hw0 : b.getD (at_ + 2) 0 / 128 = 0 := by omega
  have hk0 : b.getD (at_ + 3) 0 % 8 = 0 := by omega
  refine sound_elif (fun h1 => ?_) ?_
  · refine sound_elif (fun h2 => sound_elif (fun h3 _ => mk_evex_rip hb (w := wayAt 161) (wayAt_mem 161 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) hb0 h0_3 h1_2 h2_7 h2_4 h1.1 hw0 h1.2.1 hl2 hk0 h3.1 h3.2.1 (fun _ => h1.2.2.2) h1.2.2.1 h2.1 h2.2) sound_zero)
      (sound_elif (fun h4 _ => mk_evex_mem hb (w := wayAt 162) (wayAt_mem 162 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) hrem hb0 h0_3 h1_2 h2_7 h2_4 h1.1 hw0 h1.2.1 hl2 hk0 (fun _ => h1.2.2.2) h1.2.2.1 rfl h4) sound_zero)
  · refine sound_elif (fun h5 => sound_elif (fun h6 _ => mk_evex_mem hb (w := wayAt 165) (wayAt_mem 165 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) hrem hb0 h0_3 h1_2 h2_7 h2_4 h5.1 hw0 h5.2.1 hl2 hk0 (fun _ => h5.2.2.2) h5.2.2.1 rfl h6) sound_zero) ?_
    refine sound_elif (fun h7 => sound_elif (fun h8 _ => mk_evex_mem hb (w := wayAt 166) (wayAt_mem 166 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) hrem hb0 h0_3 h1_2 h2_7 h2_4 h7.1 hw0 h7.2.1 hl2 hk0 (fun _ => h7.2.2.2) h7.2.2.1 rfl h8)
      (sound_elif (fun h9 _ => mk_evex_mem hb (w := wayAt 167) (wayAt_mem 167 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) hrem hb0 h0_3 h1_2 h2_7 h2_4 h7.1 hw0 h7.2.1 hl2 hk0 (fun _ => h7.2.2.2) h7.2.2.1 rfl h9) sound_zero)) ?_
    refine sound_elif (fun h10 => sound_elif (fun h11 _ => mk_evex_mem hb (w := wayAt 168) (wayAt_mem 168 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) hrem hb0 h0_3 h1_2 h2_7 h2_4 h10.1 hw0 h10.2.1 hl2 hk0 (fun _ => h10.2.2.2) h10.2.2.1 rfl h11) sound_zero) ?_
    refine sound_elif (fun h12 => sound_elif (fun h13 _ => mk_evex_mem hb (w := wayAt 169) (wayAt_mem 169 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) hrem hb0 h0_3 h1_2 h2_7 h2_4 h12.1 hw0 h12.2.1 hl2 hk0 (fun _ => h12.2.2.2) h12.2.2.1 rfl h13) sound_zero) ?_
    refine sound_elif (fun h14 => sound_elif (fun h15 _ => mk_evex_mem hb (w := wayAt 170) (wayAt_mem 170 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) hrem hb0 h0_3 h1_2 h2_7 h2_4 h14.1 hw0 h14.2.1 hl2 hk0 (fun _ => h14.2.2.2) h14.2.2.1 rfl h15) sound_zero) ?_
    refine sound_elif (fun h16 => sound_elif (fun h17 => sound_elif (fun h18 _ => mk_evex_rip hb (w := wayAt 172) (wayAt_mem 172 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) hb0 h0_3 h1_2 h2_7 h2_4 h16.1 hw0 h16.2.1 hl2 hk0 h18.1 h18.2.1 (by intro h; cases h) h16.2.2 h17.1 h17.2) sound_zero)
      (sound_elif (fun h19 _ => mk_evex_mem hb (w := wayAt 171) (wayAt_mem 171 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) hrem hb0 h0_3 h1_2 h2_7 h2_4 h16.1 hw0 h16.2.1 hl2 hk0 (by intro h; cases h) h16.2.2 rfl h19) sound_zero)) sound_zero

private theorem decEvexReg_sound {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ : Nat}
    (hrem : at_ + 6 ≤ b.length) (hb0 : b.getD at_ 0 = 98)
    (h0_3 : (b.getD (at_ + 1) 0 / 8) % 2 = 0) (h1_2 : (b.getD (at_ + 2) 0 / 4) % 2 = 1)
    (h2_7 : b.getD (at_ + 3) 0 / 128 = 0) (h2_4 : (b.getD (at_ + 3) 0 / 16) % 2 = 0)
    (hl2 : (b.getD (at_ + 3) 0 / 32) % 4 = 2) (hmd3 : b.getD (at_ + 5) 0 / 64 = 3) :
    decEvexReg b at_ ≠ 0 → MatchesWay specWays b at_ (decEvexReg b at_) := by
  have hp0 := byte_lt_of_all hb (i := at_ + 1) (by omega)
  have hp1 := byte_lt_of_all hb (i := at_ + 2) (by omega)
  have hmrm := byte_lt_of_all hb (i := at_ + 5) (by omega)
  have hreg32 : regLimOk .vec32 ((b.getD (at_ + 5) 0 / 8) % 8 + (1 - b.getD (at_ + 1) 0 / 128) * 8 + (1 - (b.getD (at_ + 1) 0 / 16) % 2) * 16) = true := by
    simp [regLimOk]; omega
  have hrm32 : regLimOk .vec32 (b.getD (at_ + 5) 0 % 8 + (1 - (b.getD (at_ + 1) 0 / 32) % 2) * 8 + (1 - (b.getD (at_ + 1) 0 / 64) % 2) * 16) = true := by
    simp [regLimOk]; omega
  have hrem0 : at_ + 6 + 0 ≤ b.length := hrem
  unfold decEvexReg; dsimp only
  refine sound_if (fun h0 => ?_) (fun h0 => ?_)
  · refine sound_elif (fun h1 => sound_elif (fun h2 _ => mk_evex_reg hb (w := wayAt 181) (immLen := 0) (wayAt_mem 181 (by decide)) rfl rfl rfl rfl rfl hrem0 (by decide) hb0 h0_3 h1_2 h2_7 h2_4 h1.1 h0 h1.2.1 hl2 h2 hmd3 h1.2.2 (by intro h; cases h) hreg32 hrm32 trivial (immOk_none _ _))
      (sound_elif (fun h3 _ => mk_evex_reg hb (w := wayAt 182) (immLen := 0) (wayAt_mem 182 (by decide)) rfl rfl rfl rfl rfl hrem0 (by decide) hb0 h0_3 h1_2 h2_7 h2_4 h1.1 h0 h1.2.1 hl2 h3 hmd3 h1.2.2 (by intro h; cases h) hreg32 hrm32 trivial (immOk_none _ _)) sound_zero)) sound_zero
  · have hw0 : b.getD (at_ + 2) 0 / 128 = 0 := by omega
    refine sound_elif (fun h4 _ => mk_evex_reg hb (w := wayAt 160) (immLen := 0) (wayAt_mem 160 (by decide)) rfl rfl rfl rfl rfl hrem0 (by decide) hb0 h0_3 h1_2 h2_7 h2_4 h4.1 hw0 h4.2.1 hl2 h4.2.2.1 hmd3 h4.2.2.2.1 (fun _ => h4.2.2.2.2.1) hreg32 (by change regLimOk .gpr16 _ = true; unfold regLimOk; simp only [decide_eq_true_eq]; omega) trivial (immOk_none _ _)) ?_
    refine sound_elif (fun h5 => sound_elif (fun h6 _ => mk_evex_reg hb (w := wayAt 173) (immLen := 1) (wayAt_mem 173 (by decide)) rfl rfl rfl rfl rfl (by omega) (by decide) hb0 h0_3 h1_2 h2_7 h2_4 h5.1 hw0 h5.2.1 hl2 h6.1 hmd3 h5.2.2 (by intro h; cases h) (by change regLimOk .mask8 _ = true; unfold regLimOk; simp only [decide_eq_true_eq]; omega) hrm32 trivial (immOk_fix hb (by omega) h6.2.2.2.2))
      (sound_elif (fun h7 _ => mk_evex_reg hb (w := wayAt 183) (immLen := 1) (wayAt_mem 183 (by decide)) rfl rfl rfl rfl rfl (by omega) (by decide) hb0 h0_3 h1_2 h2_7 h2_4 h5.1 hw0 h5.2.1 hl2 h7.1 hmd3 h5.2.2 (by intro h; cases h) hreg32 hrm32 trivial (immOk_imm1 hb (by omega))) sound_zero)) ?_
    refine sound_elif (fun h8 _ => mk_evex_reg hb (w := wayAt 164) (immLen := 0) (wayAt_mem 164 (by decide)) rfl rfl rfl rfl rfl hrem0 (by decide) hb0 h0_3 h1_2 h2_7 h2_4 h8.1 hw0 h8.2.1 hl2 h8.2.2.1 hmd3 h8.2.2.2.1 (fun _ => h8.2.2.2.2) hreg32 hrm32 trivial (immOk_none _ _)) ?_
    refine sound_elif (fun h9 => ?_) sound_zero
    refine sound_elif (fun h10 _ => mk_evex_reg hb (w := wayAt 163) (immLen := 0) (wayAt_mem 163 (by decide)) rfl rfl rfl rfl rfl hrem0 (by decide) hb0 h0_3 h1_2 h2_7 h2_4 h9.1 hw0 h9.2 hl2 h10.1 hmd3 h10.2.1 (fun _ => h10.2.2) hreg32 hrm32 trivial (immOk_none _ _)) ?_
    refine sound_elif (fun h11 => sound_if (fun h12 _ => mk_evex_reg hb (w := wayAt 174) (immLen := 0) (wayAt_mem 174 (by decide)) rfl rfl rfl rfl rfl hrem0 (by decide) hb0 h0_3 h1_2 h2_7 h2_4 h9.1 hw0 h9.2 hl2 h11 hmd3 h12 (by intro h; cases h) hreg32 hrm32 trivial (immOk_none _ _))
      (fun h12 _ => mk_evex_reg hb (w := wayAt 175) (immLen := 0) (wayAt_mem 175 (by decide)) rfl rfl rfl rfl rfl hrem0 (by decide) hb0 h0_3 h1_2 h2_7 h2_4 h9.1 hw0 h9.2 hl2 h11 hmd3 (by change b.getD (at_ + 3) 0 % 8 = 0; omega) (by intro h; cases h) hreg32 hrm32 trivial (immOk_none _ _))) ?_
    refine sound_if (fun _ => sound_zero) (fun hk => ?_)
    have hk0 : b.getD (at_ + 3) 0 % 8 = 0 := by omega
    refine sound_elif (fun h14 => sound_if (fun h15 _ => mk_evex_reg hb (w := wayAt 176) (immLen := 0) (wayAt_mem 176 (by decide)) rfl rfl rfl rfl rfl hrem0 (by decide) hb0 h0_3 h1_2 h2_7 h2_4 h9.1 hw0 h9.2 hl2 h14 hmd3 hk0 (by intro h; cases h) hreg32 hrm32 h15 (immOk_none _ _))
      (fun h15 _ => mk_evex_reg hb (w := wayAt 177) (immLen := 0) (wayAt_mem 177 (by decide)) rfl rfl rfl rfl rfl hrem0 (by decide) hb0 h0_3 h1_2 h2_7 h2_4 h9.1 hw0 h9.2 hl2 h14 hmd3 hk0 (by intro h; cases h) hreg32 hrm32 h15 (immOk_none _ _))) ?_
    refine sound_elif (fun h16 _ => mk_evex_reg hb (w := wayAt 178) (immLen := 1) (wayAt_mem 178 (by decide)) rfl rfl rfl rfl rfl (by omega) (by decide) hb0 h0_3 h1_2 h2_7 h2_4 h9.1 hw0 h9.2 hl2 h16.1 hmd3 hk0 (by intro h; cases h) ⟨by decide, h16.2.1, h16.2.2.1, h16.2.2.2.1⟩ hrm32 trivial (immOk_imm1 hb (by omega))) ?_
    refine sound_elif (fun h17 _ => mk_evex_reg hb (w := wayAt 179) (immLen := 0) (wayAt_mem 179 (by decide)) rfl rfl rfl rfl rfl hrem0 (by decide) hb0 h0_3 h1_2 h2_7 h2_4 h9.1 hw0 h9.2 hl2 h17 hmd3 hk0 (by intro h; cases h) hreg32 hrm32 trivial (immOk_none _ _)) ?_
    refine sound_elif (fun h18 _ => mk_evex_reg hb (w := wayAt 180) (immLen := 0) (wayAt_mem 180 (by decide)) rfl rfl rfl rfl rfl hrem0 (by decide) hb0 h0_3 h1_2 h2_7 h2_4 h9.1 hw0 h9.2 hl2 h18 hmd3 hk0 (by intro h; cases h) hreg32 hrm32 trivial (immOk_none _ _)) sound_zero

theorem decEvex_sound {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ : Nat} :
    decEvex b at_ ≠ 0 → MatchesWay specWays b at_ (decEvex b at_) := by
  unfold decEvex; dsimp only
  refine sound_if (fun _ => sound_zero) (fun h0 => ?_)
  have hrem : at_ + 6 ≤ b.length := by omega
  have hb0 : b.getD at_ 0 = 98 := by omega
  have hp0 := byte_lt_of_all hb (i := at_ + 1) (by omega)
  have hmrm := byte_lt_of_all hb (i := at_ + 5) (by omega)
  refine sound_if (fun _ => sound_zero) (fun h1 => ?_)
  have h0_3 : (b.getD (at_ + 1) 0 / 8) % 2 = 0 := by omega
  have h1_2 : (b.getD (at_ + 2) 0 / 4) % 2 = 1 := by omega
  have h2_7 : b.getD (at_ + 3) 0 / 128 = 0 := by omega
  have h2_4 : (b.getD (at_ + 3) 0 / 16) % 2 = 0 := by omega
  refine sound_if (fun h2 => ?_) (fun _ => ?_)
  · refine sound_if (fun _ => sound_zero) (fun h3 => ?_)
    have hw0 : b.getD (at_ + 2) 0 / 128 = 0 := by omega
    have hpp1 : b.getD (at_ + 2) 0 % 4 = 1 := by omega
    have hmp1 : b.getD (at_ + 1) 0 % 8 = 1 := by omega
    have hk0 : b.getD (at_ + 3) 0 % 8 = 0 := by omega
    have hmd3 : b.getD (at_ + 5) 0 / 64 = 3 := by omega
    have hreg32 : regLimOk .vec32 ((b.getD (at_ + 5) 0 / 8) % 8 + (1 - b.getD (at_ + 1) 0 / 128) * 8 + (1 - (b.getD (at_ + 1) 0 / 16) % 2) * 16) = true := by simp [regLimOk]; omega
    have hrm32 : regLimOk .vec32 (b.getD (at_ + 5) 0 % 8 + (1 - (b.getD (at_ + 1) 0 / 32) % 2) * 8 + (1 - (b.getD (at_ + 1) 0 / 64) % 2) * 16) = true := by simp [regLimOk]; omega
    refine sound_elif (fun h4 _ => mk_evex_reg hb (w := wayAt 129) (immLen := 0) (wayAt_mem 129 (by decide)) rfl rfl rfl rfl rfl hrem (by decide) hb0 h0_3 h1_2 h2_7 h2_4 hmp1 hw0 hpp1 h2 h4 hmd3 hk0 (by intro h; cases h) hreg32 hrm32 trivial (immOk_none _ _)) ?_
    refine sound_elif (fun h5 _ => mk_evex_reg hb (w := wayAt 130) (immLen := 1) (wayAt_mem 130 (by decide)) rfl rfl rfl rfl rfl (by omega) (by decide) hb0 h0_3 h1_2 h2_7 h2_4 hmp1 hw0 hpp1 h2 h5.1 hmd3 hk0 (by intro h; cases h) ⟨by decide, h5.2.1, h5.2.2.1, h5.2.2.2.1⟩ hrm32 trivial (immOk_imm1 hb (by omega))) sound_zero
  · refine sound_if (fun _ => sound_zero) (fun hl => ?_)
    have hl2 : (b.getD (at_ + 3) 0 / 32) % 4 = 2 := by omega
    refine sound_if (fun _ => decEvexMem_sound hb hrem hb0 h0_3 h1_2 h2_7 h2_4 hl2)
      (fun hmd => decEvexReg_sound hb hrem hb0 h0_3 h1_2 h2_7 h2_4 hl2 (by omega))

/-! ## VEX soundness -/

private theorem decVexMem_sound {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ pos vinfo : Nat}
    (hvh : VexHeadMatch b at_ pos vinfo) (hpos : pos < b.length) :
    decVexMem b at_ pos vinfo ≠ 0 → MatchesWay specWays b at_ (decVexMem b at_ pos vinfo) := by
  unfold decVexMem; dsimp only
  refine sound_if (fun _ => sound_zero) (fun h0 => ?_)
  have hw0 : (vinfo / 4096) % 2 = 0 := by omega
  have hv0 : vinfo / 65536 = 0 := by omega
  have hmp1 : (vinfo / 256) % 4 = 1 := by omega
  refine sound_elif (fun h1 => sound_elif (fun h2 _ => mk_vex_rip hb (w := wayAt 117) (wayAt_mem 117 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hvh (by omega) h1.1 hmp1 h1.2 hw0 h2.2.2.1 h2.2.2.2.1 hv0 h2.1 h2.2.1) sound_zero) ?_
  refine sound_if (fun _ => sound_zero) (fun htl => ?_)
  refine sound_elif (fun h4 _ => mk_vex_mem hb (w := wayAt 109) (wayAt_mem 109 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hvh hpos h4.2 hmp1 h4.1 hw0 hv0 rfl htl) ?_
  refine sound_elif (fun h5 _ => mk_vex_mem hb (w := wayAt 110) (wayAt_mem 110 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hvh hpos h5.2 hmp1 h5.1 hw0 hv0 rfl htl) ?_
  refine sound_elif (fun h6 _ => mk_vex_mem hb (w := wayAt 112) (wayAt_mem 112 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hvh hpos h6.2 hmp1 h6.1 hw0 hv0 rfl htl) ?_
  refine sound_elif (fun h7 _ => mk_vex_mem hb (w := wayAt 113) (wayAt_mem 113 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hvh hpos h7.2 hmp1 h7.1 hw0 hv0 rfl htl) ?_
  refine sound_elif (fun h8 _ => mk_vex_mem hb (w := wayAt 115) (wayAt_mem 115 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hvh hpos h8.2 hmp1 h8.1 hw0 hv0 rfl htl) sound_zero

private theorem decVexReg_sound {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ pos vinfo : Nat}
    (hvh : VexHeadMatch b at_ pos vinfo) (hpos : pos < b.length) (hmd3 : b.getD pos 0 / 64 = 3) :
    decVexReg b at_ pos vinfo ≠ 0 → MatchesWay specWays b at_ (decVexReg b at_ pos vinfo) := by
  have hpos0 : pos + 1 + 0 ≤ b.length := by omega
  unfold decVexReg; dsimp only
  refine sound_if (fun _ => sound_zero) (fun hrx => ?_)
  have hrx0 : (vinfo / 16384) % 2 = 0 := by omega
  refine sound_if (fun hw1 => sound_elif (fun h2 _ => mk_vex_reg hb (w := wayAt 124) (immLen := 0) (wayAt_mem 124 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl hvh hpos0 (by decide) h2.2.2.1 h2.1 h2.2.1 hw1 hrx0 hmd3 (fun _ => h2.2.2.2) rfl (immOk_none _ _)) sound_zero) (fun hw => ?_)
  have hw0 : (vinfo / 4096) % 2 = 0 := by omega
  refine sound_elif (fun h3 => ?_) ?_
  · refine sound_elif (fun h4 _ => mk_vex_reg hb (w := wayAt 120) (immLen := 0) (wayAt_mem 120 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl hvh hpos0 (by decide) h4.1 h3.1 h3.2 hw0 hrx0 hmd3 (fun _ => h4.2) rfl (immOk_none _ _)) ?_
    refine sound_elif (fun h5 _ => mk_vex_reg hb (w := wayAt 144) (immLen := 1) (wayAt_mem 144 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl hvh (by omega) (by decide) h5.1 h3.1 h3.2 hw0 hrx0 hmd3 (by intro h; cases h) rfl (immOk_imm1 hb (by omega))) sound_zero
  · refine sound_elif (fun h6 => ?_) ?_
    · refine sound_elif (fun h7 _ => mk_vex_reg hb (w := wayAt 121) (immLen := 0) (wayAt_mem 121 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl hvh hpos0 (by decide) h7.1 h6.1 h6.2 hw0 hrx0 hmd3 (fun _ => h7.2) rfl (immOk_none _ _)) ?_
      refine sound_elif (fun h8 _ => mk_vex_reg hb (w := wayAt 122) (immLen := 0) (wayAt_mem 122 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl hvh hpos0 (by decide) h8.1 h6.1 h6.2 hw0 hrx0 hmd3 (fun _ => h8.2) rfl (immOk_none _ _)) ?_
      refine sound_elif (fun h9 _ => mk_vex_reg hb (w := wayAt 142) (immLen := 1) (wayAt_mem 142 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl hvh (by omega) (by decide) h9.1 h6.1 h6.2 hw0 hrx0 hmd3 (fun _ => h9.2.1) rfl (immOk_imm1 hb (by omega))) ?_
      refine sound_elif (fun h10 _ => mk_vex_reg hb (w := wayAt 126) (immLen := 0) (wayAt_mem 126 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl hvh hpos0 (by decide) h10 h6.1 h6.2 hw0 hrx0 hmd3 (by intro h; cases h) rfl (immOk_none _ _)) ?_
      refine sound_elif (fun h11 _ => mk_vex_reg hb (w := wayAt 128) (immLen := 0) (wayAt_mem 128 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl hvh hpos0 (by decide) h11 h6.1 h6.2 hw0 hrx0 hmd3 (by intro h; cases h) rfl (immOk_none _ _)) ?_
      refine sound_elif (fun h12 _ => mk_vex_reg hb (w := wayAt 136) (immLen := 0) (wayAt_mem 136 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl hvh hpos0 (by decide) h12 h6.1 h6.2 hw0 hrx0 hmd3 (by intro h; cases h) rfl (immOk_none _ _)) ?_
      refine sound_elif (fun h13 _ => mk_vex_reg hb (w := wayAt 138) (immLen := 0) (wayAt_mem 138 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl hvh hpos0 (by decide) h13 h6.1 h6.2 hw0 hrx0 hmd3 (by intro h; cases h) rfl (immOk_none _ _)) ?_
      refine sound_elif (fun h14 _ => mk_vex_reg hb (w := wayAt 146) (immLen := 0) (wayAt_mem 146 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl hvh hpos0 (by decide) h14 h6.1 h6.2 hw0 hrx0 hmd3 (by intro h; cases h) rfl (immOk_none _ _)) ?_
      refine sound_elif (fun h15 _ => mk_vex_reg hb (w := wayAt 148) (immLen := 0) (wayAt_mem 148 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl hvh hpos0 (by decide) h15 h6.1 h6.2 hw0 hrx0 hmd3 (by intro h; cases h) rfl (immOk_none _ _)) ?_
      refine sound_elif (fun h16 _ => mk_vex_reg hb (w := wayAt 150) (immLen := 0) (wayAt_mem 150 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl hvh hpos0 (by decide) h16 h6.1 h6.2 hw0 hrx0 hmd3 (by intro h; cases h) rfl (immOk_none _ _)) ?_
      refine sound_elif (fun h17 => sound_elif (fun h18 _ => mk_vex_reg hb (w := wayAt 132) (immLen := 1) (wayAt_mem 132 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl hvh (by omega) (by decide) h17.1 h6.1 h6.2 hw0 hrx0 hmd3 (by intro h; cases h) ⟨by decide, h18, h17.2.1⟩ (immOk_imm1 hb (by omega)))
        (sound_elif (fun h19 _ => mk_vex_reg hb (w := wayAt 134) (immLen := 1) (wayAt_mem 134 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl hvh (by omega) (by decide) h17.1 h6.1 h6.2 hw0 hrx0 hmd3 (by intro h; cases h) ⟨by decide, h19, h17.2.1⟩ (immOk_imm1 hb (by omega))) sound_zero)) sound_zero
    · refine sound_elif (fun h20 _ => mk_vex_reg hb (w := wayAt 140) (immLen := 0) (wayAt_mem 140 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl hvh hpos0 (by decide) h20.2.2 h20.1 h20.2.1 hw0 hrx0 hmd3 (by intro h; cases h) rfl (immOk_none _ _)) ?_
      refine sound_elif (fun h21 => ?_) sound_zero
      refine sound_elif (fun h22 _ => mk_vex_reg hb (w := wayAt 151) (immLen := 1) (wayAt_mem 151 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl hvh (by omega) (by decide) h22 h21.1 h21.2.1 hw0 hrx0 hmd3 (by intro h; cases h) rfl (immOk_imm1 hb (by omega))) ?_
      refine sound_elif (fun h23 => ?_) sound_zero
      refine sound_elif (fun h24 _ => mk_vex_reg hb (w := wayAt 153) (immLen := 1) (wayAt_mem 153 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl hvh (by omega) (by decide) h23 h21.1 h21.2.1 hw0 hrx0 hmd3 (by intro h; cases h) rfl (immOk_fix hb (by omega) h24)) ?_
      refine sound_elif (fun h25 _ => mk_vex_reg hb (w := wayAt 154) (immLen := 1) (wayAt_mem 154 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl hvh (by omega) (by decide) h23 h21.1 h21.2.1 hw0 hrx0 hmd3 (by intro h; cases h) rfl (immOk_fix hb (by omega) h25)) ?_
      refine sound_elif (fun h26 _ => mk_vex_reg hb (w := wayAt 155) (immLen := 1) (wayAt_mem 155 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl hvh (by omega) (by decide) h23 h21.1 h21.2.1 hw0 hrx0 hmd3 (by intro h; cases h) rfl (immOk_fix hb (by omega) h26)) sound_zero

theorem vexInfo_unpack {op mp pp wbit rr rx rb v : Nat}
    (hop : op < 256) (hmp : mp < 4) (hpp : pp < 4) (hw : wbit < 2)
    (hrr : rr < 2) (hrx : rx < 2) (hrb : rb < 2) (_hv : v < 16) :
    let x := op + mp * 256 + pp * 1024 + wbit * 4096 + rr * 8192 + rx * 16384 + rb * 32768 + v * 65536
    x % 256 = op ∧ (x / 256) % 4 = mp ∧ (x / 1024) % 4 = pp ∧ (x / 4096) % 2 = wbit ∧
    (x / 8192) % 2 = rr ∧ (x / 16384) % 2 = rx ∧ (x / 32768) % 2 = rb ∧ x / 65536 = v := by
  intro x
  have hx : x = op + 256 * (mp + 4 * (pp + 4 * (wbit + 2 * (rr + 2 * (rx + 2 * (rb + 2 * v)))))) := by
    dsimp only [x]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hop]
  · have h1 : x / 256 = mp + 4 * (pp + 4 * (wbit + 2 * (rr + 2 * (rx + 2 * (rb + 2 * v))))) := by
      rw [hx, Nat.add_mul_div_left _ _ (Nat.zero_lt_succ _), Nat.div_eq_of_lt hop, Nat.zero_add]
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmp]
  · have h1 : x / 1024 = pp + 4 * (wbit + 2 * (rr + 2 * (rx + 2 * (rb + 2 * v)))) := by
      have : x = (op + mp * 256) + 1024 * (pp + 4 * (wbit + 2 * (rr + 2 * (rx + 2 * (rb + 2 * v))))) := by dsimp only [x]; omega
      rw [this, Nat.add_mul_div_left _ _ (Nat.zero_lt_succ _), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpp]
  · have h1 : x / 4096 = wbit + 2 * (rr + 2 * (rx + 2 * (rb + 2 * v))) := by
      have : x = (op + mp * 256 + pp * 1024) + 4096 * (wbit + 2 * (rr + 2 * (rx + 2 * (rb + 2 * v)))) := by dsimp only [x]; omega
      rw [this, Nat.add_mul_div_left _ _ (Nat.zero_lt_succ _), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw]
  · have h1 : x / 8192 = rr + 2 * (rx + 2 * (rb + 2 * v)) := by
      have : x = (op + mp * 256 + pp * 1024 + wbit * 4096) + 8192 * (rr + 2 * (rx + 2 * (rb + 2 * v))) := by dsimp only [x]; omega
      rw [this, Nat.add_mul_div_left _ _ (Nat.zero_lt_succ _), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrr]
  · have h1 : x / 16384 = rx + 2 * (rb + 2 * v) := by
      have : x = (op + mp * 256 + pp * 1024 + wbit * 4096 + rr * 8192) + 16384 * (rx + 2 * (rb + 2 * v)) := by dsimp only [x]; omega
      rw [this, Nat.add_mul_div_left _ _ (Nat.zero_lt_succ _), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrx]
  · have h1 : x / 32768 = rb + 2 * v := by
      have : x = (op + mp * 256 + pp * 1024 + wbit * 4096 + rr * 8192 + rx * 16384) + 32768 * (rb + 2 * v) := by dsimp only [x]; omega
      rw [this, Nat.add_mul_div_left _ _ (Nat.zero_lt_succ _), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrb]
  · have : x = (op + mp * 256 + pp * 1024 + wbit * 4096 + rr * 8192 + rx * 16384 + rb * 32768) + 65536 * v := by dsimp only [x]; omega
    rw [this, Nat.add_mul_div_left _ _ (Nat.zero_lt_succ _), Nat.div_eq_of_lt (by omega), Nat.zero_add]

private theorem vex2_p1_eq {p1 : Nat} (h : p1 < 256) (hl : (p1 / 4) % 2 = 0) :
    (1 - (1 - p1 / 128)) * 128 + ((15 - (15 - (p1 / 8) % 16)) * 8 + p1 % 4) = p1 := by omega

private theorem vex3_p1_eq {p1 : Nat} (_h : p1 < 256) :
    (1 - (1 - p1 / 128)) * 128 + (1 - (1 - (p1 / 64) % 2)) * 64 + (1 - (1 - (p1 / 32) % 2)) * 32 + p1 % 32 = p1 := by omega

private theorem vex3_p2_eq {p2 : Nat} (h : p2 < 256) (hl : (p2 / 4) % 2 = 0) :
    p2 / 128 * 128 + ((15 - (15 - (p2 / 8) % 16)) * 8 + p2 % 4) = p2 := by omega

private theorem vex2_head_match {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ : Nat}
    (hrem : at_ + 4 ≤ b.length) (hb0 : b.getD at_ 0 = 197) (hl0 : (b.getD (at_ + 1) 0 / 4) % 2 = 0) :
    VexHeadMatch b at_ (at_ + 3)
      (b.getD (at_ + 2) 0 + 256 + (b.getD (at_ + 1) 0 % 4) * 1024 +
        (1 - b.getD (at_ + 1) 0 / 128) * 8192 + (15 - (b.getD (at_ + 1) 0 / 8) % 16) * 65536) := by
  have hp1 := byte_lt_of_all hb (i := at_ + 1) (by omega)
  have hop := byte_lt_of_all hb (i := at_ + 2) (by omega)
  have hu := vexInfo_unpack (op := b.getD (at_ + 2) 0) (mp := 1) (pp := b.getD (at_ + 1) 0 % 4)
    (wbit := 0) (rr := 1 - b.getD (at_ + 1) 0 / 128) (rx := 0) (rb := 0)
    (v := 15 - (b.getD (at_ + 1) 0 / 8) % 16)
    hop (by decide) (by omega) (by decide) (by omega) (by decide) (by decide) (by omega)
  simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at hu
  rcases hu with ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
  refine ⟨by omega, by omega, by omega, by rw [u7]; clear u0 u1 u2 u3 u4 u5 u6 u7; omega,
          by rw [u1]; decide, by rw [u1]; decide, ?_⟩
  dsimp only
  rw [u0, u1, u2, u3, u4, u5, u6, u7]
  clear u0 u1 u2 u3 u4 u5 u6 u7
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, List.length_cons, List.length_nil]
  refine ⟨?_, by omega⟩
  rw [show at_ + 3 - at_ = 3 by omega, take_drop_three (by omega), hb0]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
  exact ⟨(vex2_p1_eq hp1 hl0).symm, trivial⟩

private theorem vex3_head_match {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ : Nat}
    (hrem : at_ + 5 ≤ b.length) (hb0 : b.getD at_ 0 = 196)
    (hl0 : (b.getD (at_ + 2) 0 / 4) % 2 = 0)
    (hmp1 : b.getD (at_ + 1) 0 % 32 ≥ 1) (hmp3 : b.getD (at_ + 1) 0 % 32 < 4)
    (hnc : ¬(1 - (b.getD (at_ + 1) 0 / 64) % 2 = 0 ∧ 1 - (b.getD (at_ + 1) 0 / 32) % 2 = 0 ∧
             b.getD (at_ + 2) 0 / 128 = 0 ∧ b.getD (at_ + 1) 0 % 32 = 1)) :
    VexHeadMatch b at_ (at_ + 4)
      (b.getD (at_ + 3) 0 + (b.getD (at_ + 1) 0 % 32) * 256 + (b.getD (at_ + 2) 0 % 4) * 1024 +
        (b.getD (at_ + 2) 0 / 128) * 4096 + (1 - b.getD (at_ + 1) 0 / 128) * 8192 +
        (1 - (b.getD (at_ + 1) 0 / 64) % 2) * 16384 + (1 - (b.getD (at_ + 1) 0 / 32) % 2) * 32768 +
        (15 - (b.getD (at_ + 2) 0 / 8) % 16) * 65536) := by
  have hp1 := byte_lt_of_all hb (i := at_ + 1) (by omega)
  have hp2 := byte_lt_of_all hb (i := at_ + 2) (by omega)
  have hop := byte_lt_of_all hb (i := at_ + 3) (by omega)
  have hnot2 : ((1 - (b.getD (at_ + 1) 0 / 64) % 2 == 0 && 1 - (b.getD (at_ + 1) 0 / 32) % 2 == 0 &&
      b.getD (at_ + 2) 0 / 128 == 0 && b.getD (at_ + 1) 0 % 32 == 1)) = false := by
    apply Bool.eq_false_iff.mpr; intro ht
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hnc ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩
  clear hnc
  have hu := vexInfo_unpack (op := b.getD (at_ + 3) 0) (mp := b.getD (at_ + 1) 0 % 32)
    (pp := b.getD (at_ + 2) 0 % 4) (wbit := b.getD (at_ + 2) 0 / 128)
    (rr := 1 - b.getD (at_ + 1) 0 / 128) (rx := 1 - (b.getD (at_ + 1) 0 / 64) % 2)
    (rb := 1 - (b.getD (at_ + 1) 0 / 32) % 2) (v := 15 - (b.getD (at_ + 2) 0 / 8) % 16)
    hop hmp3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rcases hu with ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
  refine ⟨by omega, by omega, by omega, by rw [u7]; clear u0 u1 u2 u3 u4 u5 u6 u7; omega,
          by rw [u1]; exact hmp1, by rw [u1]; exact Nat.le_of_lt_succ hmp3, ?_⟩
  dsimp only
  rw [u0, u1, u2, u3, u4, u5, u6, u7, hnot2]
  clear u0 u1 u2 u3 u4 u5 u6 u7 hnot2
  simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
  refine ⟨?_, by omega⟩
  rw [show at_ + 4 - at_ = 4 by omega, take_drop_four (by omega), hb0]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
  exact ⟨(vex3_p1_eq hp1).symm, (vex3_p2_eq hp2 hl0).symm, trivial⟩

theorem decVex_sound {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ : Nat} :
    decVex b at_ ≠ 0 → MatchesWay specWays b at_ (decVex b at_) := by
  unfold decVex; dsimp only
  refine sound_if (fun _ => sound_zero) (fun h0 => ?_)
  refine sound_if (fun h1 => ?_) (fun _ => ?_)
  · refine sound_if (fun _ => sound_zero) (fun h2 => ?_)
    have hp1 := byte_lt_of_all hb (i := at_ + 1) (by omega)
    refine sound_if (fun h3 => sound_elif (fun h4 _ => mk_vex_none (w := wayAt 159) (wayAt_mem 159 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) h1 (by omega) h3) sound_zero) (fun _ => ?_)
    refine sound_if (fun _ => sound_zero) (fun h5 => ?_)
    have hvh := vex2_head_match hb (by omega) h1 (by omega)
    have hmrm := byte_lt_of_all hb (i := at_ + 3) (by omega)
    refine sound_if (fun _ => decVexMem_sound hb hvh (by omega))
      (fun hmd => decVexReg_sound hb hvh (by omega) (by omega))
  · refine sound_elif (fun h6 => ?_) sound_zero
    refine sound_if (fun _ => sound_zero) (fun h7 => ?_)
    refine sound_if (fun _ => sound_zero) (fun h8 => ?_)
    have hl0 : (b.getD (at_ + 2) 0 / 4) % 2 = 0 :=
      Decidable.byContradiction fun hne => h8 (Or.inl hne)
    have hmp1 : b.getD (at_ + 1) 0 % 32 ≥ 1 :=
      Decidable.byContradiction fun hlt => h8 (Or.inr (Or.inl (by omega)))
    have hmp3 : b.getD (at_ + 1) 0 % 32 < 4 :=
      Decidable.byContradiction fun hge => h8 (Or.inr (Or.inr (Or.inl (by omega))))
    have hnc : ¬(1 - (b.getD (at_ + 1) 0 / 64) % 2 = 0 ∧ 1 - (b.getD (at_ + 1) 0 / 32) % 2 = 0 ∧
                 b.getD (at_ + 2) 0 / 128 = 0 ∧ b.getD (at_ + 1) 0 % 32 = 1) :=
      fun hc => h8 (Or.inr (Or.inr (Or.inr hc)))
    clear h8
    have hvh := vex3_head_match hb (by omega) h6 hl0 hmp1 hmp3 hnc
    clear hnc
    have hmrm := byte_lt_of_all hb (i := at_ + 4) (by omega)
    refine sound_if (fun _ => decVexMem_sound hb hvh (by omega))
      (fun hmd => decVexReg_sound hb hvh (by omega) (by omega))

end X86Tab
