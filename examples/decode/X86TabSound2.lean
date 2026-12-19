import X86TabSound1

/-!
Soundness of all 113 Legacy ways (`decLegNomod`, `decLegW1Reg`, `decLegW1Mem`,
`decLegW0M0`, `decLegM1P0`, `decLegM1P66`, `decLegM23`, `decLegacy`) and top-level `decOne_sound`.
-/

namespace X86Tab

private theorem gpr16_ok {x : Nat} (h : x < 16) : regLimOk .gpr16 x = true := by
  unfold regLimOk; simp only [decide_eq_true_eq]; exact h

private theorem nonRsp_ok {x : Nat} (h1 : x < 16) (h2 : x ≠ 4) : regLimOk .nonRsp x = true := by
  unfold regLimOk; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]; exact ⟨h1, h2⟩

private theorem decLegNomod_sound {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ pos info : Nat}
    (hlh : LegHeadMatch b at_ pos info)
    (hpp0 : info / 32768 = 0) (hmp0 : (info / 256) % 4 = 0) :
    decLegNomod b at_ pos info ≠ 0 → MatchesWay specWays b at_ (decLegNomod b at_ pos info) := by
  have hpp : (if info / 32768 = 1 then 102 else 0) = 0 := by rw [hpp0]; rfl
  have hhr0 : (info / 16384) % 2 = 0 →
      (info / 8192) % 2 * 8 + (info / 4096) % 2 * 4 + (info / 2048) % 2 * 2 + (info / 1024) % 2 = 0 :=
    hlh.2.2.2.2.1
  unfold decLegNomod; dsimp only
  refine sound_elif (fun h1 => ?_) ?_
  · rcases h1 with ⟨hw1, hrr0, hrx0, hrb0, hrem4⟩
    have hhr1 : (info / 16384) % 2 = 1 := by
      have : (info / 16384) % 2 ≠ 0 := fun h0 => by have := hhr0 h0; omega
      omega
    have hmin : (info / 16384) % 2 = 1 ↔ (info / 8192) % 2 * 8 + (info / 1024) % 2 ≠ 0 := by omega
    refine sound_elif (fun ho _ => mk_leg_none hb (w := wayAt 3) (immLen := 4) (wayAt_mem 3 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 hrr0 hrx0 hmin ⟨ho, hrb0, rfl⟩ (immOk_imm4 hb (by omega))) ?_
    refine sound_elif (fun ho _ => mk_leg_none hb (w := wayAt 8) (immLen := 4) (wayAt_mem 8 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 hrr0 hrx0 hmin ⟨ho, hrb0, rfl⟩ (immOk_imm4 hb (by omega))) ?_
    refine sound_elif (fun ho _ => mk_leg_none hb (w := wayAt 14) (immLen := 4) (wayAt_mem 14 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 hrr0 hrx0 hmin ⟨ho, hrb0, rfl⟩ (immOk_imm4 hb (by omega))) ?_
    refine sound_elif (fun ho _ => mk_leg_none hb (w := wayAt 19) (immLen := 4) (wayAt_mem 19 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 hrr0 hrx0 hmin ⟨ho, hrb0, rfl⟩ (immOk_imm4 hb (by omega))) ?_
    refine sound_elif (fun ho _ => mk_leg_none hb (w := wayAt 25) (immLen := 4) (wayAt_mem 25 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 hrr0 hrx0 hmin ⟨ho, hrb0, rfl⟩ (immOk_imm4 hb (by omega))) ?_
    refine sound_elif (fun ho _ => mk_leg_none hb (w := wayAt 34) (immLen := 4) (wayAt_mem 34 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 hrr0 hrx0 hmin ⟨ho, hrb0, rfl⟩ (immOk_imm4 hb (by omega))) ?_
    refine sound_elif (fun ho _ => mk_leg_none hb (w := wayAt 39) (immLen := 8) (wayAt_mem 39 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 hrr0 hrx0 hmin (by change 184 ≤ info % 256 ∧ info % 256 < 184 + 8 ∧ regLimOk .gpr16 ((info % 256 - 184) + (info / 1024) % 2 * 8) = true; exact ⟨ho.1, by omega, gpr16_ok (by omega)⟩) (immOk_imm8 hb (by omega))) sound_zero
  · refine sound_elif (fun h2 _ => by
      rcases h2 with ⟨hw1, hrr0, hrx0, ho1, ho2, hrem8⟩
      have hhr1 : (info / 16384) % 2 = 1 := by
        have : (info / 16384) % 2 ≠ 0 := fun h0 => by have := hhr0 h0; omega
        omega
      have hmin : (info / 16384) % 2 = 1 ↔ (info / 8192) % 2 * 8 + (info / 1024) % 2 ≠ 0 := by omega
      exact mk_leg_none hb (w := wayAt 39) (immLen := 8) (wayAt_mem 39 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 hrr0 hrx0 hmin (by change 184 ≤ info % 256 ∧ info % 256 < 184 + 8 ∧ regLimOk .gpr16 ((info % 256 - 184) + (info / 1024) % 2 * 8) = true; exact ⟨ho1, by omega, gpr16_ok (by omega)⟩) (immOk_imm8 hb (by omega))) ?_
    refine sound_if (fun _ => sound_zero) (fun hmin1 => ?_)
    refine sound_if (fun _ => sound_zero) (fun hmin2 => ?_)
    refine sound_elif (fun h3 => ?_) sound_zero
    rcases h3 with ⟨hw0, hrr0, hrx0⟩
    have hmin : (info / 16384) % 2 = 1 ↔ (info / 8192) % 2 * 8 + (info / 1024) % 2 ≠ 0 := by omega
    have hpos_le : pos + 0 ≤ b.length := hlh.2.2.1
    clear hmin1 hmin2
    refine sound_elif (fun ho _ => mk_leg_none hb (w := wayAt 52) (immLen := 4) (wayAt_mem 52 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw0 hrr0 hrx0 hmin (by change 184 ≤ info % 256 ∧ info % 256 < 184 + 8 ∧ regLimOk .gpr16 ((info % 256 - 184) + (info / 1024) % 2 * 8) = true; exact ⟨ho.1, by omega, gpr16_ok (by omega)⟩) (immOk_imm4 hb (by omega))) ?_
    refine sound_elif (fun ho _ => by
      have h := mk_leg_none hb (w := wayAt 70) (immLen := 0) (wayAt_mem 70 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh hpos_le (by decide) hpp hmp0 hw0 hrr0 hrx0 hmin (by change 80 ≤ info % 256 ∧ info % 256 < 80 + 8 ∧ regLimOk .nonRsp ((info % 256 - 80) + (info / 1024) % 2 * 8) = true; exact ⟨ho.1, by omega, nonRsp_ok (by omega) (by omega)⟩) (immOk_none _ _)
      change MatchesWay specWays b at_ (packRes (wayAt 70).rowId (wayAt 70).wayId 0 (pos - at_))
      rwa [Nat.add_zero] at h) ?_
    refine sound_elif (fun ho _ => by
      have h := mk_leg_none hb (w := wayAt 71) (immLen := 0) (wayAt_mem 71 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh hpos_le (by decide) hpp hmp0 hw0 hrr0 hrx0 hmin (by change 88 ≤ info % 256 ∧ info % 256 < 88 + 8 ∧ regLimOk .nonRsp ((info % 256 - 88) + (info / 1024) % 2 * 8) = true; exact ⟨ho.1, by omega, nonRsp_ok (by omega) (by omega)⟩) (immOk_none _ _)
      change MatchesWay specWays b at_ (packRes (wayAt 71).rowId (wayAt 71).wayId 0 (pos - at_))
      rwa [Nat.add_zero] at h) ?_
    refine sound_if (fun _ => sound_zero) (fun hnr => ?_)
    have hrb0 : (info / 1024) % 2 = 0 := by omega
    refine sound_elif (fun ho _ => mk_leg_none hb (w := wayAt 58) (immLen := 4) (wayAt_mem 58 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw0 hrr0 hrx0 hmin ⟨ho.1, hrb0, rfl⟩ (immOk_imm4 hb (by omega))) ?_
    refine sound_elif (fun ho _ => mk_leg_none hb (w := wayAt 66) (immLen := 1) (wayAt_mem 66 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw0 hrr0 hrx0 hmin ⟨ho.1, hrb0, rfl⟩ (immOk_imm1 hb (by omega))) ?_
    refine sound_elif (fun ho _ => mk_leg_none hb (w := wayAt 72) (immLen := 4) (wayAt_mem 72 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw0 hrr0 hrx0 hmin ⟨ho.1, hrb0, rfl⟩ (immOk_imm4 hb (by omega))) ?_
    refine sound_elif (fun ho _ => mk_leg_none hb (w := wayAt 75) (immLen := 1) (wayAt_mem 75 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw0 hrr0 hrx0 hmin ⟨ho.1, hrb0, rfl⟩ (immOk_imm1 hb (by omega))) ?_
    refine sound_elif (fun ho _ => mk_leg_none hb (w := wayAt 76) (immLen := 4) (wayAt_mem 76 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw0 hrr0 hrx0 hmin ⟨ho.1, hrb0, rfl⟩ (immOk_imm4 hb (by omega))) ?_
    refine sound_elif (fun hrem1 => ?_) sound_zero
    refine sound_elif (fun ho _ => mk_leg_none hb (w := wayAt 77) (immLen := 1) (wayAt_mem 77 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw0 hrr0 hrx0 hmin ⟨ho, hrb0, rfl⟩ (immOk_imm1 hb (by omega))) ?_
    refine sound_elif (fun ho _ => mk_leg_none hb (w := wayAt 79) (immLen := 1) (wayAt_mem 79 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw0 hrr0 hrx0 hmin ⟨ho, hrb0, rfl⟩ (immOk_imm1 hb (by omega))) ?_
    refine sound_elif (fun ho _ => mk_leg_none hb (w := wayAt 81) (immLen := 1) (wayAt_mem 81 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw0 hrr0 hrx0 hmin ⟨ho, hrb0, rfl⟩ (immOk_imm1 hb (by omega))) ?_
    refine sound_elif (fun ho _ => mk_leg_none hb (w := wayAt 83) (immLen := 1) (wayAt_mem 83 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw0 hrr0 hrx0 hmin ⟨ho, hrb0, rfl⟩ (immOk_imm1 hb (by omega))) ?_
    refine sound_elif (fun ho _ => mk_leg_none hb (w := wayAt 85) (immLen := 1) (wayAt_mem 85 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw0 hrr0 hrx0 hmin ⟨ho, hrb0, rfl⟩ (immOk_imm1 hb (by omega))) ?_
    refine sound_elif (fun ho _ => mk_leg_none hb (w := wayAt 87) (immLen := 1) (wayAt_mem 87 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw0 hrr0 hrx0 hmin ⟨ho, hrb0, rfl⟩ (immOk_imm1 hb (by omega))) sound_zero

private theorem decLegW1Reg_sound {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ pos info : Nat}
    (hlh : LegHeadMatch b at_ pos info) (hpos : pos < b.length)
    (hpp0 : info / 32768 = 0) (hmp0 : (info / 256) % 4 = 0) (hw1 : (info / 8192) % 2 = 1)
    (hmd3 : b.getD pos 0 / 64 = 3) :
    decLegW1Reg b at_ pos info ≠ 0 → MatchesWay specWays b at_ (decLegW1Reg b at_ pos info) := by
  have hpp : (if info / 32768 = 1 then 102 else 0) = 0 := by rw [hpp0]; rfl
  have hhr1 : (info / 16384) % 2 = 1 := by
    have h0 := hlh.2.2.2.2.1
    have : (info / 16384) % 2 ≠ 0 := fun hz => by have := h0 hz; omega
    omega
  have hmin : (info / 16384) % 2 = 1 ↔
      ((info / 8192) % 2 * 8 + (info / 4096) % 2 * 4 + (info / 1024) % 2 ≠ 0 ∨
       (Byte8Kind.none == .rm && decide (4 ≤ b.getD pos 0 % 8 + (info / 1024) % 2 * 8) && decide (b.getD pos 0 % 8 + (info / 1024) % 2 * 8 ≤ 7)) = true) :=
    ⟨fun _ => Or.inl (by omega), fun _ => hhr1⟩
  have hrm16 : regLimOk .gpr16 (b.getD pos 0 % 8 + (info / 1024) % 2 * 8) = true := gpr16_ok (by omega)
  have hpos0 : pos + 1 + 0 ≤ b.length := by omega
  have hbn : Byte8Kind.none ≠ .reg := by decide
  unfold decLegW1Reg; dsimp only
  refine sound_if (fun _ => sound_zero) (fun hrx => ?_)
  have hrx0 : (info / 2048) % 2 = 0 := by omega
  clear hrx
  refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 0) (immLen := 0) (wayAt_mem 0 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp0 hw1 ho hrx0 hmd3 hmin hbn rfl hrm16 trivial (immOk_none _ _)) ?_
  refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 5) (immLen := 0) (wayAt_mem 5 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp0 hw1 ho hrx0 hmd3 hmin hbn rfl hrm16 trivial (immOk_none _ _)) ?_
  refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 11) (immLen := 0) (wayAt_mem 11 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp0 hw1 ho hrx0 hmd3 hmin hbn rfl hrm16 trivial (immOk_none _ _)) ?_
  refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 16) (immLen := 0) (wayAt_mem 16 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp0 hw1 ho hrx0 hmd3 hmin hbn rfl hrm16 trivial (immOk_none _ _)) ?_
  refine sound_elif (fun ho => sound_if (fun hs _ => mk_leg_reg hb (w := wayAt 21) (immLen := 0) (wayAt_mem 21 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp0 hw1 ho hrx0 hmd3 hmin hbn rfl hrm16 hs (immOk_none _ _))
    (fun hs _ => mk_leg_reg hb (w := wayAt 22) (immLen := 0) (wayAt_mem 22 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp0 hw1 ho hrx0 hmd3 hmin hbn rfl hrm16 hs (immOk_none _ _))) ?_
  refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 31) (immLen := 0) (wayAt_mem 31 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp0 hw1 ho hrx0 hmd3 hmin hbn rfl hrm16 trivial (immOk_none _ _)) ?_
  refine sound_elif (fun ho => sound_elif (fun hs _ => mk_leg_reg hb (w := wayAt 36) (immLen := 0) (wayAt_mem 36 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp0 hw1 ho hrx0 hmd3 hmin hbn rfl hrm16 hs (immOk_none _ _)) sound_zero) ?_
  refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 37) (immLen := 0) (wayAt_mem 37 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp0 hw1 ho hrx0 hmd3 hmin hbn rfl hrm16 trivial (immOk_none _ _)) ?_
  refine sound_if (fun _ => sound_zero) (fun hrr => ?_)
  have hrr0 : (info / 4096) % 2 = 0 := by omega
  clear hrr
  refine sound_elif (fun ho => ?_) ?_
  · refine sound_elif (fun hr _ => mk_leg_reg hb (w := wayAt 1) (immLen := 1) (wayAt_mem 1 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 ho.1 hrx0 hmd3 hmin hbn ⟨by decide, hr, hrr0⟩ hrm16 trivial (immOk_imm1 hb (by omega))) ?_
    refine sound_elif (fun hr _ => mk_leg_reg hb (w := wayAt 6) (immLen := 1) (wayAt_mem 6 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 ho.1 hrx0 hmd3 hmin hbn ⟨by decide, hr, hrr0⟩ hrm16 trivial (immOk_imm1 hb (by omega))) ?_
    refine sound_elif (fun hr _ => mk_leg_reg hb (w := wayAt 12) (immLen := 1) (wayAt_mem 12 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 ho.1 hrx0 hmd3 hmin hbn ⟨by decide, hr, hrr0⟩ hrm16 trivial (immOk_imm1 hb (by omega))) ?_
    refine sound_elif (fun hr _ => mk_leg_reg hb (w := wayAt 17) (immLen := 1) (wayAt_mem 17 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 ho.1 hrx0 hmd3 hmin hbn ⟨by decide, hr, hrr0⟩ hrm16 trivial (immOk_imm1 hb (by omega))) ?_
    refine sound_elif (fun hr _ => mk_leg_reg hb (w := wayAt 23) (immLen := 1) (wayAt_mem 23 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 ho.1 hrx0 hmd3 hmin hbn ⟨by decide, hr, hrr0⟩ hrm16 trivial (immOk_imm1 hb (by omega))) ?_
    refine sound_elif (fun hr _ => mk_leg_reg hb (w := wayAt 32) (immLen := 1) (wayAt_mem 32 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 ho.1 hrx0 hmd3 hmin hbn ⟨by decide, hr, hrr0⟩ hrm16 trivial (immOk_imm1 hb (by omega))) sound_zero
  · refine sound_elif (fun ho => ?_) ?_
    · refine sound_elif (fun hr _ => mk_leg_reg hb (w := wayAt 2) (immLen := 4) (wayAt_mem 2 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 ho.1 hrx0 hmd3 hmin hbn ⟨by decide, hr, hrr0⟩ hrm16 trivial (immOk_imm4 hb (by omega))) ?_
      refine sound_elif (fun hr _ => mk_leg_reg hb (w := wayAt 7) (immLen := 4) (wayAt_mem 7 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 ho.1 hrx0 hmd3 hmin hbn ⟨by decide, hr, hrr0⟩ hrm16 trivial (immOk_imm4 hb (by omega))) ?_
      refine sound_elif (fun hr _ => mk_leg_reg hb (w := wayAt 13) (immLen := 4) (wayAt_mem 13 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 ho.1 hrx0 hmd3 hmin hbn ⟨by decide, hr, hrr0⟩ hrm16 trivial (immOk_imm4 hb (by omega))) ?_
      refine sound_elif (fun hr _ => mk_leg_reg hb (w := wayAt 18) (immLen := 4) (wayAt_mem 18 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 ho.1 hrx0 hmd3 hmin hbn ⟨by decide, hr, hrr0⟩ hrm16 trivial (immOk_imm4 hb (by omega))) ?_
      refine sound_elif (fun hr _ => mk_leg_reg hb (w := wayAt 24) (immLen := 4) (wayAt_mem 24 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 ho.1 hrx0 hmd3 hmin hbn ⟨by decide, hr, hrr0⟩ hrm16 trivial (immOk_imm4 hb (by omega))) ?_
      refine sound_elif (fun hr _ => mk_leg_reg hb (w := wayAt 33) (immLen := 4) (wayAt_mem 33 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 ho.1 hrx0 hmd3 hmin hbn ⟨by decide, hr, hrr0⟩ hrm16 trivial (immOk_imm4 hb (by omega))) sound_zero
    · refine sound_elif (fun ho => sound_elif (fun hr _ => mk_leg_reg hb (w := wayAt 26) (immLen := 1) (wayAt_mem 26 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 ho.1 hrx0 hmd3 hmin hbn ⟨by decide, hr, hrr0⟩ hrm16 trivial (immOk_below64 hb (by omega) ho.2.2))
        (sound_elif (fun hr _ => mk_leg_reg hb (w := wayAt 28) (immLen := 1) (wayAt_mem 28 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 ho.1 hrx0 hmd3 hmin hbn ⟨by decide, hr, hrr0⟩ hrm16 trivial (immOk_below64 hb (by omega) ho.2.2)) sound_zero)) ?_
      refine sound_elif (fun ho => sound_elif (fun hr _ => mk_leg_reg hb (w := wayAt 27) (immLen := 0) (wayAt_mem 27 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp0 hw1 ho hrx0 hmd3 hmin hbn ⟨by decide, hr, hrr0⟩ hrm16 trivial (immOk_none _ _))
        (sound_elif (fun hr _ => mk_leg_reg hb (w := wayAt 29) (immLen := 0) (wayAt_mem 29 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp0 hw1 ho hrx0 hmd3 hmin hbn ⟨by decide, hr, hrr0⟩ hrm16 trivial (immOk_none _ _)) sound_zero)) ?_
      refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 30) (immLen := 0) (wayAt_mem 30 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp0 hw1 ho.1 hrx0 hmd3 hmin hbn ⟨by decide, ho.2, hrr0⟩ hrm16 trivial (immOk_none _ _)) ?_
      refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 38) (immLen := 4) (wayAt_mem 38 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw1 ho.1 hrx0 hmd3 hmin hbn ⟨by decide, ho.2.1, hrr0⟩ hrm16 trivial (immOk_imm4 hb (by omega))) sound_zero

private theorem decLegW1Mem_sound {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ pos info : Nat}
    (hlh : LegHeadMatch b at_ pos info) (hpos : pos < b.length)
    (hpp0 : info / 32768 = 0) (hmp0 : (info / 256) % 4 = 0) (hw1 : (info / 8192) % 2 = 1) :
    decLegW1Mem b at_ pos info ≠ 0 → MatchesWay specWays b at_ (decLegW1Mem b at_ pos info) := by
  have hpp : (if info / 32768 = 1 then 102 else 0) = 0 := by rw [hpp0]; rfl
  have hhr1 : (info / 16384) % 2 = 1 := by
    have h0 := hlh.2.2.2.2.1
    have : (info / 16384) % 2 ≠ 0 := fun hz => by have := h0 hz; omega
    omega
  have hmin : (info / 16384) % 2 = 1 ↔
      ((info / 8192) % 2 * 8 + (info / 4096) % 2 * 4 + (info / 2048) % 2 * 2 + (info / 1024) % 2 ≠ 0 ∨
       (Byte8Kind.none == .reg && decide (4 ≤ (b.getD pos 0 / 8) % 8 + (info / 4096) % 2 * 8) && decide ((b.getD pos 0 / 8) % 8 + (info / 4096) % 2 * 8 ≤ 7)) = true) :=
    ⟨fun _ => Or.inl (by omega), fun _ => hhr1⟩
  have hmin_rip : (info / 16384) % 2 = 1 ↔ (info / 8192) % 2 * 8 + (info / 4096) % 2 * 4 ≠ 0 := by omega
  unfold decLegW1Mem; dsimp only
  refine sound_elif (fun ho => ?_) ?_
  · refine sound_elif (fun hmd => sound_elif (fun hr _ => mk_leg_rip hb (w := wayAt 50) (wayAt_mem 50 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hlh (by omega) hpp hmp0 hw1 ho hr.1 hr.2.1 hmin_rip hmd.1 hmd.2) sound_zero) ?_
    refine sound_elif (fun htl _ => by
      have hlen := (parseMem_sound hb (pos := pos) (rx := (info / 2048) % 2) (rb := (info / 1024) % 2) (mode := 0) hpos (by omega) (by omega) (by decide) rfl htl).2.2.1
      exact mk_leg_mem hb (w := wayAt 48) (mode := 0) (immLen := 0) (wayAt_mem 48 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp0 hw1 ho hmin rfl rfl htl (immOk_none _ _)) ?_
    refine sound_elif (fun htl _ => by
      have hlen := (parseMem_sound hb (pos := pos) (rx := (info / 2048) % 2) (rb := (info / 1024) % 2) (mode := 1) hpos (by omega) (by omega) (by decide) rfl htl).2.2.1
      exact mk_leg_mem hb (w := wayAt 49) (mode := 1) (immLen := 0) (wayAt_mem 49 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp0 hw1 ho hmin rfl rfl htl (immOk_none _ _)) sound_zero
  · refine sound_if (fun _ => sound_zero) (fun htl => ?_)
    have hlen := (parseMem_sound hb (pos := pos) (rx := (info / 2048) % 2) (rb := (info / 1024) % 2) (mode := 0) hpos (by omega) (by omega) (by decide) rfl htl).2.2.1
    refine sound_elif (fun ho _ => mk_leg_mem hb (w := wayAt 4) (mode := 0) (immLen := 0) (wayAt_mem 4 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp0 hw1 ho hmin rfl rfl htl (immOk_none _ _)) ?_
    refine sound_elif (fun ho _ => mk_leg_mem hb (w := wayAt 9) (mode := 0) (immLen := 0) (wayAt_mem 9 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp0 hw1 ho hmin rfl rfl htl (immOk_none _ _)) ?_
    refine sound_elif (fun ho _ => mk_leg_mem hb (w := wayAt 15) (mode := 0) (immLen := 0) (wayAt_mem 15 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp0 hw1 ho hmin rfl rfl htl (immOk_none _ _)) ?_
    refine sound_elif (fun ho _ => mk_leg_mem hb (w := wayAt 20) (mode := 0) (immLen := 0) (wayAt_mem 20 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp0 hw1 ho hmin rfl rfl htl (immOk_none _ _)) ?_
    refine sound_elif (fun ho _ => mk_leg_mem hb (w := wayAt 35) (mode := 0) (immLen := 0) (wayAt_mem 35 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp0 hw1 ho hmin rfl rfl htl (immOk_none _ _)) ?_
    refine sound_elif (fun ho _ => mk_leg_mem hb (w := wayAt 40) (mode := 0) (immLen := 0) (wayAt_mem 40 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp0 hw1 ho hmin rfl rfl htl (immOk_none _ _)) ?_
    refine sound_elif (fun ho _ => mk_leg_mem hb (w := wayAt 41) (mode := 0) (immLen := 0) (wayAt_mem 41 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp0 hw1 ho hmin rfl rfl htl (immOk_none _ _)) sound_zero

private theorem decLegW0M0_sound {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ pos info : Nat}
    (hlh : LegHeadMatch b at_ pos info) (hpos : pos < b.length)
    (hpp0 : info / 32768 = 0) (hmp0 : (info / 256) % 4 = 0) (hw0 : (info / 8192) % 2 = 0) :
    decLegW0M0 b at_ pos info ≠ 0 → MatchesWay specWays b at_ (decLegW0M0 b at_ pos info) := by
  have hpp : (if info / 32768 = 1 then 102 else 0) = 0 := by rw [hpp0]; rfl
  have hrm16 : regLimOk .gpr16 (b.getD pos 0 % 8 + (info / 1024) % 2 * 8) = true := gpr16_ok (by omega)
  have hpos0 : pos + 1 + 0 ≤ b.length := by omega
  have hbn : Byte8Kind.none ≠ .reg := by decide
  unfold decLegW0M0; dsimp only
  refine sound_elif (fun ho => ?_) ?_
  · refine sound_if (fun hc => sound_if (fun _ => sound_zero) (fun hhr => sound_elif (fun htl _ => by
        have hlen := (parseMem_sound hb (pos := pos) (rx := (info / 2048) % 2) (rb := (info / 1024) % 2) (mode := 0) hpos (by omega) (by omega) (by decide) rfl htl).2.2.1
        have hhr1 : (info / 16384) % 2 = 1 := by omega
        have hmin : (info / 16384) % 2 = 1 ↔
            ((info / 8192) % 2 * 8 + (info / 4096) % 2 * 4 + (info / 2048) % 2 * 2 + (info / 1024) % 2 ≠ 0 ∨
             (Byte8Kind.reg == .reg && decide (4 ≤ (b.getD pos 0 / 8) % 8 + (info / 4096) % 2 * 8) && decide ((b.getD pos 0 / 8) % 8 + (info / 4096) % 2 * 8 ≤ 7)) = true) := by
          constructor
          · intro _; rcases hc with h1 | h2 | h3
            · left; omega
            · left; omega
            · by_cases hrr : (info / 4096) % 2 = 0
              · right; simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, hrr, Nat.zero_mul, Nat.add_zero]; omega
              · left; omega
          · intro _; exact hhr1
        exact mk_leg_mem hb (w := wayAt 67) (mode := 0) (immLen := 0) (wayAt_mem 67 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp0 hw0 ho hmin rfl rfl htl (immOk_none _ _)) sound_zero))
      (fun hc => sound_if (fun _ => sound_zero) (fun hhr => sound_elif (fun htl _ => by
        have hpm := parseMem_sound hb (pos := pos) (rx := (info / 2048) % 2) (rb := (info / 1024) % 2) (mode := 0) hpos (by omega) (by omega) (by decide) rfl htl
        have hlen := hpm.2.2.1
        have hrx0 : (info / 2048) % 2 = 0 := by
          have h0 := hlh.2.2.2.2.1 (by omega); omega
        have hmin : (info / 16384) % 2 = 1 ↔
            ((info / 8192) % 2 * 8 + (info / 4096) % 2 * 4 + (info / 2048) % 2 * 2 + (info / 1024) % 2 ≠ 0 ∨
             (Byte8Kind.reg == .reg && decide (4 ≤ (b.getD pos 0 / 8) % 8 + (info / 4096) % 2 * 8) && decide ((b.getD pos 0 / 8) % 8 + (info / 4096) % 2 * 8 ≤ 7)) = true) := by
          constructor
          · intro h1; omega
          · intro h2; rcases h2 with h2 | h2
            · omega
            · simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at h2; omega
        exact mk_leg_mem hb (w := wayAt 67) (mode := 0) (immLen := 0) (wayAt_mem 67 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp0 hw0 ho hmin rfl rfl htl (immOk_none _ _)) sound_zero))
  · refine sound_if (fun _ => sound_zero) (fun hmin1 => ?_)
    refine sound_if (fun _ => sound_zero) (fun hmin2 => ?_)
    refine sound_if (fun hmd3 => ?_) (fun _ => ?_)
    · refine sound_if (fun _ => sound_zero) (fun hrx => ?_)
      have hrx0 : (info / 2048) % 2 = 0 := by omega
      have hmr : (info / 16384) % 2 = 1 ↔
          ((info / 8192) % 2 * 8 + (info / 4096) % 2 * 4 + (info / 1024) % 2 ≠ 0 ∨
           (Byte8Kind.none == .rm && decide (4 ≤ b.getD pos 0 % 8 + (info / 1024) % 2 * 8) && decide (b.getD pos 0 % 8 + (info / 1024) % 2 * 8 ≤ 7)) = true) := by
        have h0 : (Byte8Kind.none == .rm) = false := rfl
        simp only [h0, Bool.false_and, Bool.false_eq_true, or_false]; omega
      clear hmin1 hmin2 hrx
      refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 51) (immLen := 0) (wayAt_mem 51 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp0 hw0 ho hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) ?_
      refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 55) (immLen := 0) (wayAt_mem 55 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp0 hw0 ho hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) ?_
      refine sound_elif (fun ho => sound_elif (fun hs _ => mk_leg_reg hb (w := wayAt 59) (immLen := 0) (wayAt_mem 59 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp0 hw0 ho hrx0 hmd3 hmr hbn rfl hrm16 hs (immOk_none _ _)) sound_zero) ?_
      refine sound_elif (fun ho => sound_elif (fun hs _ => mk_leg_reg hb (w := wayAt 63) (immLen := 0) (wayAt_mem 63 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp0 hw0 ho hrx0 hmd3 hmr hbn rfl hrm16 hs (immOk_none _ _)) sound_zero) ?_
      refine sound_if (fun _ => sound_zero) (fun hrr => ?_)
      have hrr0 : (info / 4096) % 2 = 0 := by omega
      clear hrr
      refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 56) (immLen := 1) (wayAt_mem 56 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw0 ho.1 hrx0 hmd3 hmr hbn ⟨by decide, ho.2.1, hrr0⟩ hrm16 trivial (immOk_imm1 hb (by omega))) ?_
      refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 57) (immLen := 4) (wayAt_mem 57 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw0 ho.1 hrx0 hmd3 hmr hbn ⟨by decide, ho.2.1, hrr0⟩ hrm16 trivial (immOk_imm4 hb (by omega))) ?_
      refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 60) (immLen := 1) (wayAt_mem 60 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp0 hw0 ho.1 hrx0 hmd3 hmr hbn ⟨by decide, ho.2.1, hrr0⟩ hrm16 trivial (immOk_below32 hb (by omega) ho.2.2.2)) ?_
      refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 61) (immLen := 0) (wayAt_mem 61 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp0 hw0 ho.1 hrx0 hmd3 hmr hbn ⟨by decide, ho.2, hrr0⟩ hrm16 trivial (immOk_none _ _)) ?_
      refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 62) (immLen := 0) (wayAt_mem 62 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp0 hw0 ho.1 hrx0 hmd3 hmr hbn ⟨by decide, ho.2, hrr0⟩ hrm16 trivial (immOk_none _ _)) ?_
      refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 69) (immLen := 0) (wayAt_mem 69 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp0 hw0 ho.1 hrx0 hmd3 hmr hbn ⟨by decide, ho.2.1, hrr0⟩ (by change regLimOk .fix0 _ = true; unfold regLimOk; simp only [beq_iff_eq]; omega) trivial (immOk_none _ _)) sound_zero
    · have hmm : (info / 16384) % 2 = 1 ↔
          ((info / 8192) % 2 * 8 + (info / 4096) % 2 * 4 + (info / 2048) % 2 * 2 + (info / 1024) % 2 ≠ 0 ∨
           (Byte8Kind.none == .reg && decide (4 ≤ (b.getD pos 0 / 8) % 8 + (info / 4096) % 2 * 8) && decide ((b.getD pos 0 / 8) % 8 + (info / 4096) % 2 * 8 ≤ 7)) = true) := by
        have h0 : (Byte8Kind.none == .reg) = false := rfl
        simp only [h0, Bool.false_and, Bool.false_eq_true, or_false]; omega
      clear hmin1 hmin2
      refine sound_if (fun _ => sound_zero) (fun htl => ?_)
      have hlen := (parseMem_sound hb (pos := pos) (rx := (info / 2048) % 2) (rb := (info / 1024) % 2) (mode := 0) hpos (by omega) (by omega) (by decide) rfl htl).2.2.1
      refine sound_elif (fun ho _ => mk_leg_mem hb (w := wayAt 53) (mode := 0) (immLen := 0) (wayAt_mem 53 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp0 hw0 ho hmm rfl rfl htl (immOk_none _ _)) ?_
      refine sound_elif (fun ho _ => mk_leg_mem hb (w := wayAt 54) (mode := 0) (immLen := 0) (wayAt_mem 54 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp0 hw0 ho hmm rfl rfl htl (immOk_none _ _)) ?_
      refine sound_elif (fun ho _ => mk_leg_mem hb (w := wayAt 68) (mode := 0) (immLen := 1) (wayAt_mem 68 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp0 hw0 ho.1 hmm ⟨by decide, ho.2.2.1, ho.2.1, rfl⟩ rfl htl (immOk_imm1 hb (by omega))) sound_zero

private theorem decLegM1P0_sound {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ pos info : Nat}
    (hlh : LegHeadMatch b at_ pos info)
    (hpp0 : info / 32768 = 0) (hmp1 : (info / 256) % 4 = 1) :
    decLegM1P0 b at_ pos info ≠ 0 → MatchesWay specWays b at_ (decLegM1P0 b at_ pos info) := by
  have hpp : (if info / 32768 = 1 then 102 else 0) = 0 := by rw [hpp0]; rfl
  have hbn : Byte8Kind.none ≠ .reg := by decide
  unfold decLegM1P0; dsimp only
  refine sound_elif (fun h1 => ?_) ?_
  · rcases h1 with ⟨hhr0, hrem4, ho_lo, ho_hi⟩
    have hz := hlh.2.2.2.2.1 hhr0
    have hw0 : (info / 8192) % 2 = 0 := by omega
    have hrr0 : (info / 4096) % 2 = 0 := by omega
    have hrx0 : (info / 2048) % 2 = 0 := by omega
    have hrb0 : (info / 1024) % 2 = 0 := by omega
    have hmin : (info / 16384) % 2 = 1 ↔ (info / 8192) % 2 * 8 + (info / 1024) % 2 ≠ 0 := by omega
    refine sound_if (fun ho _ => mk_leg_none hb (w := wayAt 78) (immLen := 4) (wayAt_mem 78 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp1 hw0 hrr0 hrx0 hmin ⟨ho, hrb0, rfl⟩ (immOk_imm4 hb (by omega))) (fun _ => ?_)
    refine sound_if (fun ho _ => mk_leg_none hb (w := wayAt 80) (immLen := 4) (wayAt_mem 80 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp1 hw0 hrr0 hrx0 hmin ⟨ho, hrb0, rfl⟩ (immOk_imm4 hb (by omega))) (fun _ => ?_)
    refine sound_if (fun ho _ => mk_leg_none hb (w := wayAt 82) (immLen := 4) (wayAt_mem 82 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp1 hw0 hrr0 hrx0 hmin ⟨ho, hrb0, rfl⟩ (immOk_imm4 hb (by omega))) (fun _ => ?_)
    refine sound_if (fun ho _ => mk_leg_none hb (w := wayAt 84) (immLen := 4) (wayAt_mem 84 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp1 hw0 hrr0 hrx0 hmin ⟨ho, hrb0, rfl⟩ (immOk_imm4 hb (by omega))) (fun _ => ?_)
    refine sound_if (fun ho _ => mk_leg_none hb (w := wayAt 86) (immLen := 4) (wayAt_mem 86 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp1 hw0 hrr0 hrx0 hmin ⟨ho, hrb0, rfl⟩ (immOk_imm4 hb (by omega))) (fun _ => ?_)
    intro _; exact mk_leg_none hb (w := wayAt 88) (immLen := 4) (wayAt_mem 88 (by decide)) rfl rfl rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp1 hw0 hrr0 hrx0 hmin ⟨by change info % 256 = 134; omega, hrb0, rfl⟩ (immOk_imm4 hb (by omega))
  · refine sound_if (fun _ => sound_zero) (fun hrem => ?_)
    have hpos : pos < b.length := by omega
    have hpos0 : pos + 1 + 0 ≤ b.length := by omega
    have hrm16 : regLimOk .gpr16 (b.getD pos 0 % 8 + (info / 1024) % 2 * 8) = true := gpr16_ok (by omega)
    refine sound_elif (fun ho => ?_) ?_
    · refine sound_if (fun _ => sound_zero) (fun hw => ?_)
      have hw0 : (info / 8192) % 2 = 0 := by omega
      clear hw
      refine sound_if (fun hmd3 => ?_) (fun _ => ?_)
      · refine sound_if (fun _ => sound_zero) (fun hrx => ?_)
        have hrx0 : (info / 2048) % 2 = 0 := by omega
        clear hrx
        refine sound_if (fun hc => sound_elif (fun hhr1 _ => by
            have hmin : (info / 16384) % 2 = 1 ↔
                ((info / 8192) % 2 * 8 + (info / 4096) % 2 * 4 + (info / 1024) % 2 ≠ 0 ∨
                 (Byte8Kind.rm == .rm && decide (4 ≤ b.getD pos 0 % 8 + (info / 1024) % 2 * 8) && decide (b.getD pos 0 % 8 + (info / 1024) % 2 * 8 ≤ 7)) = true) := by
              constructor
              · intro _; rcases hc with h1 | h2 | h3
                · left; omega
                · left; omega
                · by_cases hrb : (info / 1024) % 2 = 0
                  · right; simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, hrb, Nat.zero_mul, Nat.add_zero]; omega
                  · left; omega
              · intro _; exact hhr1
            exact mk_leg_reg hb (w := wayAt 65) (immLen := 0) (wayAt_mem 65 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp1 hw0 ho hrx0 hmd3 hmin (by decide) rfl hrm16 trivial (immOk_none _ _)) sound_zero)
          (fun hc => sound_elif (fun hhr0 _ => by
            have hmin : (info / 16384) % 2 = 1 ↔
                ((info / 8192) % 2 * 8 + (info / 4096) % 2 * 4 + (info / 1024) % 2 ≠ 0 ∨
                 (Byte8Kind.rm == .rm && decide (4 ≤ b.getD pos 0 % 8 + (info / 1024) % 2 * 8) && decide (b.getD pos 0 % 8 + (info / 1024) % 2 * 8 ≤ 7)) = true) := by
              constructor
              · intro h1; omega
              · intro h2; rcases h2 with h2 | h2
                · omega
                · simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at h2; omega
            exact mk_leg_reg hb (w := wayAt 65) (immLen := 0) (wayAt_mem 65 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp1 hw0 ho hrx0 hmd3 hmin (by decide) rfl hrm16 trivial (immOk_none _ _)) sound_zero)
      · refine sound_if (fun _ => sound_zero) (fun hmin1 => ?_)
        refine sound_if (fun _ => sound_zero) (fun hmin2 => ?_)
        have hmm : (info / 16384) % 2 = 1 ↔
            ((info / 8192) % 2 * 8 + (info / 4096) % 2 * 4 + (info / 2048) % 2 * 2 + (info / 1024) % 2 ≠ 0 ∨
             (Byte8Kind.none == .reg && decide (4 ≤ (b.getD pos 0 / 8) % 8 + (info / 4096) % 2 * 8) && decide ((b.getD pos 0 / 8) % 8 + (info / 4096) % 2 * 8 ≤ 7)) = true) := by
          have h0 : (Byte8Kind.none == .reg) = false := rfl
          simp only [h0, Bool.false_and, Bool.false_eq_true, or_false]; omega
        clear hmin1 hmin2
        refine sound_elif (fun htl _ => by
          have hlen := (parseMem_sound hb (pos := pos) (rx := (info / 2048) % 2) (rb := (info / 1024) % 2) (mode := 0) hpos (by omega) (by omega) (by decide) rfl htl).2.2.1
          exact mk_leg_mem hb (w := wayAt 64) (mode := 0) (immLen := 0) (wayAt_mem 64 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp1 hw0 ho hmm rfl rfl htl (immOk_none _ _)) sound_zero
    · refine sound_if (fun _ => sound_zero) (fun hmin1 => ?_)
      refine sound_if (fun _ => sound_zero) (fun hmin2 => ?_)
      have hmm : (info / 16384) % 2 = 1 ↔
          ((info / 8192) % 2 * 8 + (info / 4096) % 2 * 4 + (info / 2048) % 2 * 2 + (info / 1024) % 2 ≠ 0 ∨
           (Byte8Kind.none == .reg && decide (4 ≤ (b.getD pos 0 / 8) % 8 + (info / 4096) % 2 * 8) && decide ((b.getD pos 0 / 8) % 8 + (info / 4096) % 2 * 8 ≤ 7)) = true) := by
        have h0 : (Byte8Kind.none == .reg) = false := rfl
        simp only [h0, Bool.false_and, Bool.false_eq_true, or_false]; omega
      have hmr_of_rx0 : (info / 2048) % 2 = 0 →
          ((info / 16384) % 2 = 1 ↔
           ((info / 8192) % 2 * 8 + (info / 4096) % 2 * 4 + (info / 1024) % 2 ≠ 0 ∨
            (Byte8Kind.none == .rm && decide (4 ≤ b.getD pos 0 % 8 + (info / 1024) % 2 * 8) && decide (b.getD pos 0 % 8 + (info / 1024) % 2 * 8 ≤ 7)) = true)) := by
        intro hrx0; have h0 : (Byte8Kind.none == .rm) = false := rfl
        simp only [h0, Bool.false_and, Bool.false_eq_true, or_false]; omega
      have hmin_rip : (info / 2048) % 2 = 0 → (info / 1024) % 2 = 0 →
          ((info / 16384) % 2 = 1 ↔ (info / 8192) % 2 * 8 + (info / 4096) % 2 * 4 ≠ 0) := by
        intro hrx0 hrb0; omega
      clear hmin1 hmin2
      refine sound_if (fun hw1 => ?_) (fun hw => ?_)
      · refine sound_if (fun _ => sound_zero) (fun hmc => ?_)
        have hmd3 : b.getD pos 0 / 64 = 3 := by omega
        have hrx0 : (info / 2048) % 2 = 0 := by omega
        have hmr := hmr_of_rx0 hrx0
        clear hmc
        refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 10) (immLen := 0) (wayAt_mem 10 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp1 hw1 ho hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) ?_
        refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 42) (immLen := 0) (wayAt_mem 42 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp1 hw1 ho hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) ?_
        refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 43) (immLen := 0) (wayAt_mem 43 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp1 hw1 ho hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) ?_
        refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 44) (immLen := 0) (wayAt_mem 44 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp1 hw1 ho hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) ?_
        refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 45) (immLen := 0) (wayAt_mem 45 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp1 hw1 ho hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) ?_
        refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 46) (immLen := 0) (wayAt_mem 46 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp1 hw1 ho hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) ?_
        refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 47) (immLen := 0) (wayAt_mem 47 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp1 hw1 ho hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) sound_zero
      · have hw0 : (info / 8192) % 2 = 0 := by omega
        clear hw
        refine sound_elif (fun ho => ?_) ?_
        · refine sound_elif (fun hr => sound_elif (fun htl _ => by
              have hlen := (parseMem_sound hb (pos := pos) (rx := (info / 2048) % 2) (rb := (info / 1024) % 2) (mode := 0) hpos (by omega) (by omega) (by decide) rfl htl).2.2.1
              exact mk_leg_mem hb (w := wayAt 105) (mode := 0) (immLen := 0) (wayAt_mem 105 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp1 hw0 ho.1 hmm ⟨by decide, hr, ho.2, rfl⟩ rfl htl (immOk_none _ _))
            (sound_elif (fun htl _ => by
              have hlen := (parseMem_sound hb (pos := pos) (rx := (info / 2048) % 2) (rb := (info / 1024) % 2) (mode := 1) hpos (by omega) (by omega) (by decide) rfl htl).2.2.1
              exact mk_leg_mem hb (w := wayAt 106) (mode := 1) (immLen := 0) (wayAt_mem 106 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp1 hw0 ho.1 hmm ⟨by decide, hr, ho.2, rfl⟩ rfl htl (immOk_none _ _)) sound_zero)) ?_
          refine sound_elif (fun hr => sound_elif (fun htl _ => by
              have hlen := (parseMem_sound hb (pos := pos) (rx := (info / 2048) % 2) (rb := (info / 1024) % 2) (mode := 0) hpos (by omega) (by omega) (by decide) rfl htl).2.2.1
              exact mk_leg_mem hb (w := wayAt 107) (mode := 0) (immLen := 0) (wayAt_mem 107 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp1 hw0 ho.1 hmm ⟨by decide, hr, ho.2, rfl⟩ rfl htl (immOk_none _ _)) sound_zero) sound_zero
        · refine sound_elif (fun ho => sound_elif (fun hc _ => mk_leg_reg hb (w := wayAt 118) (immLen := 0) (wayAt_mem 118 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp1 hw0 ho hc.2 hc.1 (hmr_of_rx0 hc.2) hbn rfl hrm16 trivial (immOk_none _ _))
            (sound_elif (fun hc _ => mk_leg_rip hb (w := wayAt 116) (wayAt_mem 116 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hlh (by omega) hpp hmp1 hw0 ho hc.2.2.1 hc.2.2.2.1 (hmin_rip hc.2.2.1 hc.2.2.2.1) hc.1 hc.2.1) sound_zero)) ?_
          refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 143) (immLen := 1) (wayAt_mem 143 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp1 hw0 ho.1 ho.2.2.1 ho.2.1 (hmr_of_rx0 ho.2.2.1) hbn rfl hrm16 trivial (immOk_imm1 hb (by omega))) ?_
          refine sound_if (fun _ => sound_zero) (fun htl => ?_)
          have hlen := (parseMem_sound hb (pos := pos) (rx := (info / 2048) % 2) (rb := (info / 1024) % 2) (mode := 0) hpos (by omega) (by omega) (by decide) rfl htl).2.2.1
          refine sound_elif (fun ho _ => mk_leg_mem hb (w := wayAt 108) (mode := 0) (immLen := 0) (wayAt_mem 108 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp1 hw0 ho hmm rfl rfl htl (immOk_none _ _)) ?_
          refine sound_elif (fun ho _ => mk_leg_mem hb (w := wayAt 111) (mode := 0) (immLen := 0) (wayAt_mem 111 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp1 hw0 ho hmm rfl rfl htl (immOk_none _ _)) sound_zero

private theorem decLegM1P66_sound {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ pos info : Nat}
    (hlh : LegHeadMatch b at_ pos info)
    (hpp1 : info / 32768 = 1) (hmp1 : (info / 256) % 4 = 1) :
    decLegM1P66 b at_ pos info ≠ 0 → MatchesWay specWays b at_ (decLegM1P66 b at_ pos info) := by
  have hpp : (if info / 32768 = 1 then 102 else 0) = 102 := by rw [hpp1]; rfl
  have hbn : Byte8Kind.none ≠ .reg := by decide
  unfold decLegM1P66; dsimp only
  refine sound_if (fun _ => sound_zero) (fun hrem => ?_)
  have hpos : pos < b.length := by omega
  have hpos0 : pos + 1 + 0 ≤ b.length := by omega
  have hrm16 : regLimOk .gpr16 (b.getD pos 0 % 8 + (info / 1024) % 2 * 8) = true := gpr16_ok (by omega)
  refine sound_if (fun _ => sound_zero) (fun hmin1 => ?_)
  refine sound_if (fun _ => sound_zero) (fun hmin2 => ?_)
  have hmm : (info / 16384) % 2 = 1 ↔
      ((info / 8192) % 2 * 8 + (info / 4096) % 2 * 4 + (info / 2048) % 2 * 2 + (info / 1024) % 2 ≠ 0 ∨
       (Byte8Kind.none == .reg && decide (4 ≤ (b.getD pos 0 / 8) % 8 + (info / 4096) % 2 * 8) && decide ((b.getD pos 0 / 8) % 8 + (info / 4096) % 2 * 8 ≤ 7)) = true) := by
    have h0 : (Byte8Kind.none == .reg) = false := rfl
    simp only [h0, Bool.false_and, Bool.false_eq_true, or_false]; omega
  have hmr_of_rx0 : (info / 2048) % 2 = 0 →
      ((info / 16384) % 2 = 1 ↔
       ((info / 8192) % 2 * 8 + (info / 4096) % 2 * 4 + (info / 1024) % 2 ≠ 0 ∨
        (Byte8Kind.none == .rm && decide (4 ≤ b.getD pos 0 % 8 + (info / 1024) % 2 * 8) && decide (b.getD pos 0 % 8 + (info / 1024) % 2 * 8 ≤ 7)) = true)) := by
    intro hrx0; have h0 : (Byte8Kind.none == .rm) = false := rfl
    simp only [h0, Bool.false_and, Bool.false_eq_true, or_false]; omega
  clear hmin1 hmin2
  refine sound_if (fun hw1 => sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 123) (immLen := 0) (wayAt_mem 123 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp1 hw1 ho.1 ho.2.2 ho.2.1 (hmr_of_rx0 ho.2.2) hbn rfl hrm16 trivial (immOk_none _ _)) sound_zero) (fun hw => ?_)
  have hw0 : (info / 8192) % 2 = 0 := by omega
  clear hw
  refine sound_elif (fun ho => sound_elif (fun htl _ => by
      have hlen := (parseMem_sound hb (pos := pos) (rx := (info / 2048) % 2) (rb := (info / 1024) % 2) (mode := 0) hpos (by omega) (by omega) (by decide) rfl htl).2.2.1
      exact mk_leg_mem hb (w := wayAt 114) (mode := 0) (immLen := 0) (wayAt_mem 114 (by decide)) rfl rfl rfl rfl rfl rfl rfl (by decide) hlh hpos (by omega) (by decide) hpp hmp1 hw0 ho hmm rfl rfl htl (immOk_none _ _)) sound_zero) ?_
  refine sound_if (fun _ => sound_zero) (fun hmc => ?_)
  have hmd3 : b.getD pos 0 / 64 = 3 := by omega
  have hrx0 : (info / 2048) % 2 = 0 := by omega
  have hmr := hmr_of_rx0 hrx0
  clear hmc
  refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 119) (immLen := 0) (wayAt_mem 119 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp1 hw0 ho hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) ?_
  refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 125) (immLen := 0) (wayAt_mem 125 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp1 hw0 ho hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) ?_
  refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 127) (immLen := 0) (wayAt_mem 127 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp1 hw0 ho hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) ?_
  refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 135) (immLen := 0) (wayAt_mem 135 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp1 hw0 ho hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) ?_
  refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 137) (immLen := 0) (wayAt_mem 137 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp1 hw0 ho hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) ?_
  refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 141) (immLen := 1) (wayAt_mem 141 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp1 hw0 ho.1 hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_imm1 hb (by omega))) ?_
  refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 145) (immLen := 0) (wayAt_mem 145 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp1 hw0 ho hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) ?_
  refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 147) (immLen := 0) (wayAt_mem 147 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp1 hw0 ho hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) ?_
  refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 149) (immLen := 0) (wayAt_mem 149 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp1 hw0 ho hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) ?_
  refine sound_elif (fun ho => sound_elif (fun hr _ => mk_leg_reg hb (w := wayAt 131) (immLen := 1) (wayAt_mem 131 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp1 hw0 ho.1 hrx0 hmd3 hmr hbn ⟨by decide, hr, ho.2.1⟩ hrm16 trivial (immOk_imm1 hb (by omega)))
    (sound_elif (fun hr _ => mk_leg_reg hb (w := wayAt 133) (immLen := 1) (wayAt_mem 133 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) hpp hmp1 hw0 ho.1 hrx0 hmd3 hmr hbn ⟨by decide, hr, ho.2.1⟩ hrm16 trivial (immOk_imm1 hb (by omega))) sound_zero)) sound_zero

private theorem decLegM23_sound {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ pos info : Nat}
    (hlh : LegHeadMatch b at_ pos info) :
    decLegM23 b at_ pos info ≠ 0 → MatchesWay specWays b at_ (decLegM23 b at_ pos info) := by
  have hbn : Byte8Kind.none ≠ .reg := by decide
  unfold decLegM23; dsimp only
  refine sound_if (fun _ => sound_zero) (fun hmin1 => ?_)
  refine sound_if (fun _ => sound_zero) (fun hmin2 => ?_)
  refine sound_if (fun _ => sound_zero) (fun hc => ?_)
  have hw0 : (info / 8192) % 2 = 0 := by omega
  have hrx0 : (info / 2048) % 2 = 0 := by omega
  have hpos0 : pos + 1 + 0 ≤ b.length := by omega
  have hmd3 : b.getD pos 0 / 64 = 3 := by omega
  have hrm16 : regLimOk .gpr16 (b.getD pos 0 % 8 + (info / 1024) % 2 * 8) = true := gpr16_ok (by omega)
  have hmr : (info / 16384) % 2 = 1 ↔
      ((info / 8192) % 2 * 8 + (info / 4096) % 2 * 4 + (info / 1024) % 2 ≠ 0 ∨
       (Byte8Kind.none == .rm && decide (4 ≤ b.getD pos 0 % 8 + (info / 1024) % 2 * 8) && decide (b.getD pos 0 % 8 + (info / 1024) % 2 * 8 ≤ 7)) = true) := by
    have h0 : (Byte8Kind.none == .rm) = false := rfl
    simp only [h0, Bool.false_and, Bool.false_eq_true, or_false]; omega
  clear hmin1 hmin2 hc
  refine sound_elif (fun hmp2 => ?_) ?_
  · refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 139) (immLen := 0) (wayAt_mem 139 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) (by rw [ho.1]; rfl) hmp2 hw0 ho.2 hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) ?_
    refine sound_elif (fun hpp0 => ?_) sound_zero
    have hpp : (if info / 32768 = 1 then 102 else 0) = 0 := by rw [hpp0]; rfl
    refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 156) (immLen := 0) (wayAt_mem 156 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp2 hw0 ho hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) ?_
    refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 157) (immLen := 0) (wayAt_mem 157 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp2 hw0 ho hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) ?_
    refine sound_elif (fun ho _ => mk_leg_reg hb (w := wayAt 158) (immLen := 0) (wayAt_mem 158 (by decide)) rfl rfl rfl rfl rfl hlh hpos0 (by decide) hpp hmp2 hw0 ho hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_none _ _)) sound_zero
  · refine sound_elif (fun h3 _ => mk_leg_reg hb (w := wayAt 152) (immLen := 1) (wayAt_mem 152 (by decide)) rfl rfl rfl rfl rfl hlh (by omega) (by decide) (by rw [h3.2.1]; rfl) h3.1 hw0 h3.2.2.1 hrx0 hmd3 hmr hbn rfl hrm16 trivial (immOk_imm1 hb (by omega))) sound_zero

private theorem legInfo_unpack {op mp rb rx rr wbit hasRex pp66 : Nat}
    (hop : op < 256) (hmp : mp < 4) (hrb : rb < 2) (hrx : rx < 2)
    (hrr : rr < 2) (hw : wbit < 2) (hhr : hasRex < 2) (hpp : pp66 < 2) :
    let x := op + mp * 256 + (wbit * 8 + rr * 4 + rx * 2 + rb) * 1024 + hasRex * 16384 + pp66 * 32768
    x < 65536 ∧ x % 256 = op ∧ (x / 256) % 4 = mp ∧ (x / 1024) % 2 = rb ∧
    (x / 2048) % 2 = rx ∧ (x / 4096) % 2 = rr ∧ (x / 8192) % 2 = wbit ∧
    (x / 16384) % 2 = hasRex ∧ x / 32768 = pp66 := by
  intro x
  have hlt : x < 65536 := by dsimp only [x]; omega
  refine ⟨hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : x = op + 256 * (mp + 4 * (wbit * 8 + rr * 4 + rx * 2 + rb + 16 * (hasRex + 2 * pp66))) := by dsimp only [x]; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hop]
  · have h1 : x / 256 = mp + 4 * (wbit * 8 + rr * 4 + rx * 2 + rb + 16 * (hasRex + 2 * pp66)) := by
      have : x = op + 256 * (mp + 4 * (wbit * 8 + rr * 4 + rx * 2 + rb + 16 * (hasRex + 2 * pp66))) := by dsimp only [x]; omega
      rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hop, Nat.zero_add]
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmp]
  · have h1 : x / 1024 = rb + 2 * (rx + 2 * (rr + 2 * (wbit + 2 * (hasRex + 2 * pp66)))) := by
      have : x = (op + mp * 256) + 1024 * (rb + 2 * (rx + 2 * (rr + 2 * (wbit + 2 * (hasRex + 2 * pp66))))) := by dsimp only [x]; omega
      rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrb]
  · have h1 : x / 2048 = rx + 2 * (rr + 2 * (wbit + 2 * (hasRex + 2 * pp66))) := by
      have : x = (op + mp * 256 + rb * 1024) + 2048 * (rx + 2 * (rr + 2 * (wbit + 2 * (hasRex + 2 * pp66)))) := by dsimp only [x]; omega
      rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrx]
  · have h1 : x / 4096 = rr + 2 * (wbit + 2 * (hasRex + 2 * pp66)) := by
      have : x = (op + mp * 256 + rb * 1024 + rx * 2048) + 4096 * (rr + 2 * (wbit + 2 * (hasRex + 2 * pp66))) := by dsimp only [x]; omega
      rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrr]
  · have h1 : x / 8192 = wbit + 2 * (hasRex + 2 * pp66) := by
      have h4 : x / 4096 = rr + 2 * (wbit + 2 * (hasRex + 2 * pp66)) := by
        have : x = (op + mp * 256 + rb * 1024 + rx * 2048) + 4096 * (rr + 2 * (wbit + 2 * (hasRex + 2 * pp66))) := by dsimp only [x]; omega
        rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [show (8192 : Nat) = 4096 * 2 by rfl, ← Nat.div_div_eq_div_mul, h4]; omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw]
  · have h1 : x / 16384 = hasRex + 2 * pp66 := by
      have h8 : x / 8192 = wbit + 2 * (hasRex + 2 * pp66) := by
        have h4 : x / 4096 = rr + 2 * (wbit + 2 * (hasRex + 2 * pp66)) := by
          have : x = (op + mp * 256 + rb * 1024 + rx * 2048) + 4096 * (rr + 2 * (wbit + 2 * (hasRex + 2 * pp66))) := by dsimp only [x]; omega
          rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
        rw [show (8192 : Nat) = 4096 * 2 by rfl, ← Nat.div_div_eq_div_mul, h4]; omega
      rw [show (16384 : Nat) = 8192 * 2 by rfl, ← Nat.div_div_eq_div_mul, h8]; omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hhr]
  · have h16 : x / 16384 = hasRex + 2 * pp66 := by
      have h8 : x / 8192 = wbit + 2 * (hasRex + 2 * pp66) := by
        have h4 : x / 4096 = rr + 2 * (wbit + 2 * (hasRex + 2 * pp66)) := by
          have : x = (op + mp * 256 + rb * 1024 + rx * 2048) + 4096 * (rr + 2 * (wbit + 2 * (hasRex + 2 * pp66))) := by dsimp only [x]; omega
          rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
        rw [show (8192 : Nat) = 4096 * 2 by rfl, ← Nat.div_div_eq_div_mul, h4]; omega
      rw [show (16384 : Nat) = 8192 * 2 by rfl, ← Nat.div_div_eq_div_mul, h8]; omega
    rw [show (32768 : Nat) = 16384 * 2 by rfl, ← Nat.div_div_eq_div_mul, h16]; omega

private theorem mk_leg_head {b : List Nat} (hb : ∀ x ∈ b, x < 256)
    {at_ p2 pp66 hasRex rexVal mp opLen : Nat}
    (hpp : pp66 < 2) (hhr : hasRex < 2) (hrex : rexVal < 16) (hmp : mp < 4)
    (h0 : hasRex = 0 → rexVal = 0)
    (hpre : at_ ≤ p2 ∧ p2 ≤ at_ + 2 ∧
      (b.drop at_).take (p2 - at_) = (if pp66 = 1 then [102] else []) ++ (if hasRex = 1 then [64 + rexVal] else []))
    (hop : opLen = (if mp = 0 then 1 else if mp = 1 then 2 else 3) ∧ p2 + opLen ≤ b.length ∧
      (b.drop p2).take opLen = (if mp = 0 then [] else if mp = 1 then [15] else if mp = 2 then [15, 56] else [15, 58]) ++ [b.getD (p2 + opLen - 1) 0]) :
    let info := b.getD (p2 + opLen - 1) 0 + mp * 256 + rexVal * 1024 + hasRex * 16384 + pp66 * 32768
    LegHeadMatch b at_ (p2 + opLen) info ∧
    info / 32768 = pp66 ∧ (info / 256) % 4 = mp ∧ (info / 8192) % 2 = rexVal / 8 := by
  have hop_bounds : 1 ≤ opLen ∧ opLen ≤ 3 := by
    have := hop.1; by_cases hm0 : mp = 0
    · simp [hm0] at this; omega
    · by_cases hm1 : mp = 1 <;> simp [hm0, hm1] at this <;> omega
  have hop_le : p2 + opLen ≤ b.length := hop.2.1
  have hop_lt := byte_lt_of_all hb (i := p2 + opLen - 1) (by omega)
  have hrex_eq : rexVal = (rexVal / 8) * 8 + ((rexVal / 4) % 2) * 4 + ((rexVal / 2) % 2) * 2 + rexVal % 2 := by omega
  have hu := legInfo_unpack (op := b.getD (p2 + opLen - 1) 0) (mp := mp)
    (rb := rexVal % 2) (rx := (rexVal / 2) % 2) (rr := (rexVal / 4) % 2) (wbit := rexVal / 8)
    (hasRex := hasRex) (pp66 := pp66) hop_lt hmp (by omega) (by omega) (by omega) (by omega) hhr hpp
  rw [← hrex_eq] at hu
  rcases hu with ⟨u_lt, u_op, u_mp, u_rb, u_rx, u_rr, u_w, u_hr, u_pp⟩
  have hslice : (b.drop at_).take (p2 + opLen - at_) = (b.drop at_).take (p2 - at_) ++ (b.drop p2).take opLen := by
    have h1 : p2 + opLen - at_ = (p2 - at_) + opLen := by omega
    have h2 : at_ + (p2 - at_) = p2 := by omega
    rw [h1, take_drop_add, h2]
  refine ⟨⟨by omega, by omega, hop.2.1, u_lt, ?_, ?_⟩, u_pp, u_mp, u_w⟩
  · rw [u_hr, u_w, u_rr, u_rx, u_rb, ← hrex_eq]; exact h0
  · rw [u_op, u_mp, u_rb, u_rx, u_rr, u_w, u_hr, u_pp, ← hrex_eq, hslice, hpre.2.2, hop.2.2]
    simp [List.append_assoc]

private theorem decLegacyAfterRex_sound {b : List Nat} (hb : ∀ x ∈ b, x < 256)
    {at_ p2 pp66 hasRex rexVal : Nat}
    (hpp : pp66 < 2) (hhr : hasRex < 2) (hrex : rexVal < 16) (h0 : hasRex = 0 → rexVal = 0)
    (hpre : at_ ≤ p2 ∧ p2 ≤ at_ + 2 ∧
      (b.drop at_).take (p2 - at_) = (if pp66 = 1 then [102] else []) ++ (if hasRex = 1 then [64 + rexVal] else [])) :
    let pfx := rexVal * 1024 + hasRex * 16384 + pp66 * 32768
    decLegacyAfterRex b at_ p2 pfx ≠ 0 → MatchesWay specWays b at_ (decLegacyAfterRex b at_ p2 pfx) := by
  intro pfx
  have hpfx_pp : pfx / 32768 = pp66 := by
    have : pfx = (rexVal * 1024 + hasRex * 16384) + 32768 * pp66 := by dsimp only [pfx]; omega
    rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hpfx_w : (pfx / 8192) % 2 = rexVal / 8 := by
    have : pfx = (rexVal % 8 * 1024) + 8192 * (rexVal / 8 + 2 * (hasRex + 2 * pp66)) := by dsimp only [pfx]; omega
    rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  unfold decLegacyAfterRex; dsimp only
  refine sound_if (fun _ => sound_zero) (fun hp2 => ?_)
  refine sound_if (fun hne15 => ?_) (fun h15 => ?_)
  · refine sound_if (fun _ => sound_zero) (fun hpp0_ => ?_)
    have hpp0 : pp66 = 0 := by rw [hpfx_pp] at hpp0_; omega
    have hmh := mk_leg_head hb (at_ := at_) (p2 := p2) (pp66 := pp66) (hasRex := hasRex) (rexVal := rexVal) (mp := 0) (opLen := 1)
      hpp hhr hrex (by decide) h0 hpre ⟨rfl, by omega, by rw [take_drop_one (by omega)]; simp⟩
    have hinfo_eq : b.getD p2 0 + pfx = b.getD (p2 + 1 - 1) 0 + 0 * 256 + rexVal * 1024 + hasRex * 16384 + pp66 * 32768 := by
      dsimp only [pfx]; simp; omega
    rw [← hinfo_eq] at hmh
    refine sound_if (fun hr0 _ => decLegNomod_sound hb hmh.1 (by rw [hmh.2.1, hpp0]) hmh.2.2.1 hr0) (fun _ => ?_)
    refine sound_if (fun _ => sound_zero) (fun hpos => ?_)
    refine sound_if (fun hw1 => ?_) (fun hw0 => ?_)
    · have hw1' : ((b.getD p2 0 + pfx) / 8192) % 2 = 1 := by rw [hmh.2.2.2, ← hpfx_w]; exact hw1
      refine sound_if (fun hmd3 => decLegW1Reg_sound hb hmh.1 (by omega) (by rw [hmh.2.1, hpp0]) hmh.2.2.1 hw1' hmd3)
        (fun _ => decLegW1Mem_sound hb hmh.1 (by omega) (by rw [hmh.2.1, hpp0]) hmh.2.2.1 hw1')
    · have hw0' : ((b.getD p2 0 + pfx) / 8192) % 2 = 0 := by rw [hmh.2.2.2, ← hpfx_w]; omega
      exact decLegW0M0_sound hb hmh.1 (by omega) (by rw [hmh.2.1, hpp0]) hmh.2.2.1 hw0'
  · have hb15 : b.getD p2 0 = 15 := by omega
    refine sound_if (fun _ => sound_zero) (fun hp21 => ?_)
    refine sound_if (fun h56 => ?_) (fun _ => ?_)
    · refine sound_if (fun _ => sound_zero) (fun hp22 => ?_)
      have hmh := mk_leg_head hb (at_ := at_) (p2 := p2) (pp66 := pp66) (hasRex := hasRex) (rexVal := rexVal) (mp := 2) (opLen := 3)
        hpp hhr hrex (by decide) h0 hpre ⟨rfl, by omega, by rw [take_drop_three (by omega), hb15, h56]; simp⟩
      have hinfo_eq : b.getD (p2 + 2) 0 + 512 + pfx = b.getD (p2 + 3 - 1) 0 + 2 * 256 + rexVal * 1024 + hasRex * 16384 + pp66 * 32768 := by
        dsimp only [pfx]; simp; omega
      rw [← hinfo_eq] at hmh
      exact decLegM23_sound hb hmh.1
    · refine sound_if (fun h58 => ?_) (fun _ => ?_)
      · refine sound_if (fun _ => sound_zero) (fun hp22 => ?_)
        have hmh := mk_leg_head hb (at_ := at_) (p2 := p2) (pp66 := pp66) (hasRex := hasRex) (rexVal := rexVal) (mp := 3) (opLen := 3)
          hpp hhr hrex (by decide) h0 hpre ⟨rfl, by omega, by rw [take_drop_three (by omega), hb15, h58]; simp⟩
        have hinfo_eq : b.getD (p2 + 2) 0 + 768 + pfx = b.getD (p2 + 3 - 1) 0 + 3 * 256 + rexVal * 1024 + hasRex * 16384 + pp66 * 32768 := by
          dsimp only [pfx]; simp; omega
        rw [← hinfo_eq] at hmh
        exact decLegM23_sound hb hmh.1
      · have hmh := mk_leg_head hb (at_ := at_) (p2 := p2) (pp66 := pp66) (hasRex := hasRex) (rexVal := rexVal) (mp := 1) (opLen := 2)
          hpp hhr hrex (by decide) h0 hpre ⟨rfl, by omega, by rw [take_drop_two (by omega), hb15]; simp⟩
        have hinfo_eq : b.getD (p2 + 1) 0 + 256 + pfx = b.getD (p2 + 2 - 1) 0 + 1 * 256 + rexVal * 1024 + hasRex * 16384 + pp66 * 32768 := by
          dsimp only [pfx]; simp; omega
        rw [← hinfo_eq] at hmh
        refine sound_if (fun hpp0 => decLegM1P0_sound hb hmh.1 (by rw [hmh.2.1, ← hpfx_pp]; exact hpp0) hmh.2.2.1)
          (fun hpp0 => decLegM1P66_sound hb hmh.1 (by rw [hmh.2.1, ← hpfx_pp]; rw [hpfx_pp] at hpp0 ⊢; omega) hmh.2.2.1)

private theorem decLegacyAfterPp_sound {b : List Nat} (hb : ∀ x ∈ b, x < 256)
    {at_ p1 pp66 : Nat} (hpp : pp66 < 2)
    (hpre : at_ ≤ p1 ∧ p1 ≤ at_ + 1 ∧ (b.drop at_).take (p1 - at_) = if pp66 = 1 then [102] else []) :
    decLegacyAfterPp b at_ p1 pp66 ≠ 0 → MatchesWay specWays b at_ (decLegacyAfterPp b at_ p1 pp66) := by
  unfold decLegacyAfterPp; dsimp only
  refine sound_if (fun _ => sound_zero) (fun hp1 => ?_)
  refine sound_if (fun hrex => ?_) (fun _ => ?_)
  · have hslice : (b.drop at_).take (p1 + 1 - at_) = (if pp66 = 1 then [102] else []) ++ [64 + b.getD p1 0 % 16] := by
      have h1 : p1 + 1 - at_ = (p1 - at_) + 1 := by omega
      have h2 : at_ + (p1 - at_) = p1 := by omega
      have hb1 : b.getD p1 0 = 64 + b.getD p1 0 % 16 := by omega
      rw [h1, take_drop_add, h2, hpre.2.2, take_drop_one (by omega)]
      exact congrArg _ (congrArg (· :: []) hb1)
    have hres := decLegacyAfterRex_sound hb (at_ := at_) (p2 := p1 + 1) (pp66 := pp66) (hasRex := 1) (rexVal := b.getD p1 0 % 16)
      hpp (by decide) (by omega) (by intro h; cases h) ⟨by omega, by omega, by rw [ite_eq_left rfl]; exact hslice⟩
    simpa only [Nat.one_mul] using hres
  · have h0 := decLegacyAfterRex_sound hb (at_ := at_) (p2 := p1) (pp66 := pp66) (hasRex := 0) (rexVal := 0)
      hpp (by decide) (by decide) (fun _ => rfl) ⟨hpre.1, by omega, by simpa using hpre.2.2⟩
    simpa using h0

theorem decLegacy_sound {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ : Nat} :
    decLegacy b at_ ≠ 0 → MatchesWay specWays b at_ (decLegacy b at_) := by
  unfold decLegacy
  refine sound_if (fun _ => sound_zero) (fun hat => ?_)
  refine sound_if (fun h66 => ?_) (fun _ => ?_)
  · exact decLegacyAfterPp_sound hb (at_ := at_) (p1 := at_ + 1) (pp66 := 1) (by decide)
      ⟨by omega, by omega, by rw [show at_ + 1 - at_ = 1 by omega, take_drop_one (by omega), h66]; rfl⟩
  · exact decLegacyAfterPp_sound hb (at_ := at_) (p1 := at_) (pp66 := 0) (by decide)
      ⟨Nat.le_refl _, by omega, by rw [Nat.sub_self, take_drop_zero]; rfl⟩

/-! ## Top-level universal soundness of `decOne` across all 184 ways -/

theorem decOne_sound {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ : Nat}
    (hne : decOne b at_ ≠ 0) : MatchesWay specWays b at_ (decOne b at_) := by
  unfold decOne at hne ⊢
  refine sound_if (fun hl _ => decLit_sound hl) (fun _ => ?_) hne
  refine sound_if (fun _ => sound_zero) (fun _ => ?_)
  refine sound_if (fun _ => decEvex_sound hb) (fun _ => ?_)
  refine sound_if (fun _ => decVex_sound hb) (fun _ => decLegacy_sound hb)

end X86Tab
