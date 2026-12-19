import X86TabSound2

/-!
Generic prefix-reduction & completeness engines for `X86Tab.decOne`:
- `evex_decode_reduce`: unfolds `encodeWay` for any `.evex` way and reduces `decOne` directly to
  `decEvex` (with exact `p0, p1, p2, op, mrm, imm` values).
- `vex_decode_reduce`: unfolds `encodeWay` for any `.vex` way and reduces `decOne` directly to
  `decVexMem` / `decVexReg` with the exact decoded `vinfo` (handling BOTH 2-byte `C5` and 3-byte `C4`).
- `leg_decode_reduce`: unfolds `encodeWay` for any `.leg` way and reduces `decOne` directly to
  the exact legacy sub-handler with the exact decoded `info`.
-/

namespace X86Tab

/-! ## Generic `decLit = 0` & `getD` helpers -/

theorem decLit_zero_of_first {b : List Nat} {at_ : Nat}
    (h1 : b.getD at_ 0 ≠ 195) (h2 : b.getD at_ 0 ≠ 144) (h3 : b.getD at_ 0 ≠ 15)
    (h4 : b.getD at_ 0 ≠ 243) (h5 : b.getD at_ 0 ≠ 102) :
    decLit b at_ = 0 := by
  unfold decLit; dsimp only
  by_cases hr : b.length - at_ = 0
  · simp only [hr, ↓reduceIte]
  · simp only [hr, h1, h2, h3, h4, h5, ↓reduceIte]

theorem decLit_zero_of_15 {b : List Nat} {at_ : Nat}
    (h0 : b.getD at_ 0 = 15) (h1 : b.getD (at_ + 1) 0 ≠ 5) (h2 : b.getD (at_ + 1) 0 ≠ 31) :
    decLit b at_ = 0 := by
  unfold decLit; dsimp only
  by_cases hr : b.length - at_ = 0
  · simp only [hr, ↓reduceIte]
  · simp only [hr, h0, ↓reduceIte, show (15 : Nat) ≠ 195 by decide, show (15 : Nat) ≠ 144 by decide]
    rw [ite_eq_right (fun h => h1 h.2), ite_eq_right (fun h => h2 h.2)]

theorem decLit66_zero_of_snd {b : List Nat} {at_ : Nat}
    (h1 : b.getD (at_ + 1) 0 ≠ 144) (h2 : b.getD (at_ + 1) 0 ≠ 46) (h3 : b.getD (at_ + 1) 0 ≠ 102)
    (h4 : b.getD (at_ + 1) 0 = 15 → b.getD (at_ + 2) 0 ≠ 31) :
    decLit66 b at_ = 0 := by
  unfold decLit66; dsimp only
  by_cases hr : b.length - at_ < 2 ∨ b.getD at_ 0 ≠ 102
  · simp only [hr, ↓reduceIte]
  · simp only [hr, h1, ↓reduceIte]
    have hnt : isNopTail9 b (at_ + 1) ≠ 1 := by
      unfold isNopTail9; intro hc
      split at hc
      · rename_i h; exact h2 h.2.1
      · contradiction
    rw [ite_eq_right (fun h => h4 h.2.1 h.2.2), ite_eq_right hnt,
        ite_eq_right (fun h => h3 h.2.1), ite_eq_right (fun h => h3 h.2.1),
        ite_eq_right (fun h => h3 h.2.1), ite_eq_right (fun h => h3 h.2.1),
        ite_eq_right (fun h => h3 h.2.1)]

theorem decLit_zero_of_102 {b : List Nat} {at_ : Nat}
    (h0 : b.getD at_ 0 = 102)
    (h1 : b.getD (at_ + 1) 0 ≠ 144) (h2 : b.getD (at_ + 1) 0 ≠ 46) (h3 : b.getD (at_ + 1) 0 ≠ 102)
    (h4 : b.getD (at_ + 1) 0 = 15 → b.getD (at_ + 2) 0 ≠ 31) :
    decLit b at_ = 0 := by
  unfold decLit; dsimp only
  by_cases hr : b.length - at_ = 0
  · simp only [hr, ↓reduceIte]
  · simp only [hr, h0, ↓reduceIte, show (102 : Nat) ≠ 195 by decide, show (102 : Nat) ≠ 144 by decide,
      show (102 : Nat) ≠ 15 by decide, show (102 : Nat) ≠ 243 by decide]
    exact decLit66_zero_of_snd h1 h2 h3 h4

/-! ## Arithmetic unpacking helpers for EVEX, VEX, and Legacy prefixes -/

theorem evex_p0_unpack {rr rx rb r2 mp : Nat}
    (hrr : rr < 2) (hrx : rx < 2) (hrb : rb < 2) (hr2 : r2 < 2) (hmp : mp < 8) :
    let p0 := (1 - rr) * 128 + (1 - rx) * 64 + (1 - rb) * 32 + (1 - r2) * 16 + mp
    (p0 / 8) % 2 = 0 ∧ p0 % 8 = mp ∧ 1 - p0 / 128 = rr ∧
    1 - (p0 / 64) % 2 = rx ∧ 1 - (p0 / 32) % 2 = rb ∧ 1 - (p0 / 16) % 2 = r2 := by
  dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem evex_p1_unpack {wbit v pp : Nat}
    (hw : wbit < 2) (hv : v < 32) (hpp : pp < 4) :
    let p1 := wbit * 128 + (15 - v % 16) * 8 + 4 + pp
    (p1 / 4) % 2 = 1 ∧ p1 / 128 = wbit ∧ 15 - (p1 / 8) % 16 = v % 16 ∧ p1 % 4 = pp := by
  dsimp only; exact ⟨by omega, by omega, by omega, by omega⟩

theorem evex_p2_unpack {lbit v k : Nat}
    (hl : lbit < 4) (hv : v < 32) (hk : k < 8) :
    let p2 := lbit * 32 + (1 - v / 16) * 8 + k
    p2 / 128 = 0 ∧ (p2 / 16) % 2 = 0 ∧ (p2 / 32) % 4 = lbit ∧
    1 - (p2 / 8) % 2 = v / 16 ∧ p2 % 8 = k := by
  dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem vex2_p1_unpack {rr v pp : Nat} (hrr : rr < 2) (hv : v < 16) (hpp : pp < 4) :
    let p1 := (1 - rr) * 128 + ((15 - v) * 8 + pp)
    (p1 / 4) % 2 = 0 ∧ 1 - p1 / 128 = rr ∧ 15 - (p1 / 8) % 16 = v ∧ p1 % 4 = pp := by
  dsimp only; exact ⟨by omega, by omega, by omega, by omega⟩

theorem vex3_p1_unpack {rr rx rb mp : Nat}
    (hrr : rr < 2) (hrx : rx < 2) (hrb : rb < 2) (hmp : mp < 4) :
    let p1 := (1 - rr) * 128 + (1 - rx) * 64 + (1 - rb) * 32 + mp
    p1 % 32 = mp ∧ 1 - p1 / 128 = rr ∧ 1 - (p1 / 64) % 2 = rx ∧ 1 - (p1 / 32) % 2 = rb := by
  dsimp only; exact ⟨by omega, by omega, by omega, by omega⟩

theorem vex3_p2_unpack {wbit v pp : Nat} (hw : wbit < 2) (hv : v < 16) (hpp : pp < 4) :
    let p2 := wbit * 128 + ((15 - v) * 8 + pp)
    (p2 / 4) % 2 = 0 ∧ p2 / 128 = wbit ∧ 15 - (p2 / 8) % 16 = v ∧ p2 % 4 = pp := by
  dsimp only; exact ⟨by omega, by omega, by omega, by omega⟩

theorem mrm_rm_unpack {reg3 rm3 : Nat} (hr : reg3 < 8) (hrm : rm3 < 8) :
    let mrm := 192 + reg3 * 8 + rm3
    mrm / 64 = 3 ∧ (mrm / 8) % 8 = reg3 ∧ mrm % 8 = rm3 := by
  dsimp only; exact ⟨by omega, by omega, by omega⟩

theorem mrm_rip_unpack {reg3 : Nat} (hr : reg3 < 8) :
    let mrm := reg3 * 8 + 5
    mrm / 64 = 0 ∧ (mrm / 8) % 8 = reg3 ∧ mrm % 8 = 5 := by
  dsimp only; exact ⟨by omega, by omega, by omega⟩

theorem encodeMemTail_md_lt {reg3 base disp idx : Nat} {hasIdx : Bool} {scale8 rx rb : Nat} {ts : List Nat}
    (hreg : reg3 < 8)
    (h : encodeMemTail reg3 base disp idx hasIdx scale8 = some (rx, rb, ts)) :
    rx < 2 ∧ rb < 2 ∧ 1 ≤ ts.length ∧ ts.getD 0 0 / 64 < 3 ∧
    ¬(ts.getD 0 0 / 64 = 0 ∧ ts.getD 0 0 % 8 = 5) := by
  unfold encodeMemTail at h
  by_cases h1 : (decide (base ≥ 16) || decide (disp ≥ 4294967296)) = true
  · simp only [h1, ↓reduceIte] at h; cases h
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : (hasIdx && (decide (idx ≥ 16) || idx == 4)) = true
  · simp only [h2, ↓reduceIte] at h; cases h
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3 : (!hasIdx && idx != 0) = true
  · simp only [h3, ↓reduceIte] at h; cases h
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
  have hbase : base < 16 := by simp only [Bool.or_eq_true, decide_eq_true_eq] at h1; omega
  have hrx : (if hasIdx = true then idx / 8 else 0) < 2 := by
    cases hasIdx with
    | false => simp
    | true => simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h2; simp; omega
  have hrb : base / 8 < 2 := by omega
  injection h with h; injection h with hrx_e h2_; injection h2_ with hrb_e hts_e
  subst hrx_e hrb_e hts_e
  have hlow_lt : (if hasIdx = true then (4, [idx % 8 * 8 + base % 8]) else if (base % 8 == 4) = true then (4, [36]) else (base % 8, [])).1 < 8 := by
    cases hasIdx with
    | true => simp
    | false => by_cases hb4 : base % 8 = 4 <;> simp [hb4] <;> omega
  have hlow_ne5 : base % 8 ≠ 5 → (if hasIdx = true then (4, [idx % 8 * 8 + base % 8]) else if (base % 8 == 4) = true then (4, [36]) else (base % 8, [])).1 ≠ 5 := by
    intro hne5; cases hasIdx with
    | true => simp
    | false => by_cases hb4 : base % 8 = 4 <;> simp [hb4, hne5]
  refine ⟨hrx, hrb, by simp, ?_, ?_⟩
  · by_cases h0 : (disp == 0 && base % 8 != 5) = true
    · simp only [h0, ↓reduceIte, List.getD, List.getElem?_cons_zero, Option.getD_some]; omega
    · by_cases hf : dispFits8 disp scale8 = true
      · simp only [h0, hf, Bool.false_eq_true, ↓reduceIte, List.getD, List.getElem?_cons_zero, Option.getD_some]; omega
      · simp only [h0, hf, Bool.false_eq_true, ↓reduceIte, List.getD, List.getElem?_cons_zero, Option.getD_some]; omega
  · by_cases h0 : (disp == 0 && base % 8 != 5) = true
    · have hne5 : base % 8 ≠ 5 := by simp only [Bool.and_eq_true, bne_iff_ne] at h0; exact h0.2
      have hln := hlow_ne5 hne5
      simp only [h0, ↓reduceIte, List.getD, List.getElem?_cons_zero, Option.getD_some]; omega
    · by_cases hf : dispFits8 disp scale8 = true
      · simp only [h0, hf, Bool.false_eq_true, ↓reduceIte, List.getD, List.getElem?_cons_zero, Option.getD_some]; omega
      · simp only [h0, hf, Bool.false_eq_true, ↓reduceIte, List.getD, List.getElem?_cons_zero, Option.getD_some]; omega

/-! ## Generic `encodeWay` structural inversion -/

theorem immOk_len {ik : ImmKind} {bs : List Nat} (h : immOk ik bs = true) :
    match ik with
    | .none => bs = []
    | .imm1 => bs.length = 1
    | .imm4 => bs.length = 4
    | .imm8 => bs.length = 8
    | .below32 => ∃ x, bs = [x] ∧ x < 32
    | .below64 => ∃ x, bs = [x] ∧ x < 64
    | .fix k => bs = [k] := by
  unfold immOk at h
  by_cases hv : bytesValid bs = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases ik with
    | none => simpa using h
    | imm1 => simpa using h
    | imm4 => simpa using h
    | imm8 => simpa using h
    | below32 =>
      match bs with
      | [x] => simp only [decide_eq_true_eq] at h; exact ⟨x, rfl, h⟩
      | [] | _ :: _ :: _ => cases h
    | below64 =>
      match bs with
      | [x] => simp only [decide_eq_true_eq] at h; exact ⟨x, rfl, h⟩
      | [] | _ :: _ :: _ => cases h
    | fix k =>
      match bs with
      | [x] => simp only [beq_iff_eq] at h; exact congrArg (· :: []) h
      | [] | _ :: _ :: _ => cases h
  · simp only [hv, Bool.not_false, ↓reduceIte] at h; cases h

theorem regLimOk_bounds {rl : RegLim} {r : Nat} (h : regLimOk rl r = true) :
    match rl with
    | .none => r = 0
    | .gpr16 => r < 16
    | .vec32 => r < 32
    | .mask8 => r < 8
    | .fix0 => r = 0
    | .nonRsp => r < 16 ∧ r ≠ 4 := by
  cases rl <;> simp [regLimOk] at h <;> exact h

/-! ## Generic `decOne` dispatch reductions for EVEX, VEX, and Legacy -/

theorem decOne_evex_eq {b : List Nat} {at_ : Nat} (h0 : b.getD at_ 0 = 98) (hlt : at_ < b.length) :
    decOne b at_ = decEvex b at_ := by
  unfold decOne
  rw [decLit_zero_of_first (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, show ¬(at_ ≥ b.length) by omega, h0]

theorem decOne_vex_eq {b : List Nat} {at_ : Nat}
    (h0 : b.getD at_ 0 = 196 ∨ b.getD at_ 0 = 197) (hlt : at_ < b.length) :
    decOne b at_ = decVex b at_ := by
  unfold decOne
  rw [decLit_zero_of_first (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, show ¬(at_ ≥ b.length) by omega,
    show b.getD at_ 0 ≠ 98 by omega, h0]

theorem decOne_leg_eq {b : List Nat} {at_ : Nat}
    (hlit : decLit b at_ = 0) (hlt : at_ < b.length)
    (h98 : b.getD at_ 0 ≠ 98) (h196 : b.getD at_ 0 ≠ 196) (h197 : b.getD at_ 0 ≠ 197) :
    decOne b at_ = decLegacy b at_ := by
  unfold decOne
  rw [hlit]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, show ¬(at_ ≥ b.length) by omega, h98,
    show ¬(b.getD at_ 0 = 196 ∨ b.getD at_ 0 = 197) by omega]

theorem getD_mid_split (a c d : List Nat) (x : Nat) :
    (a ++ c ++ (x :: d)).getD (a.length + c.length) 0 = x := by
  have h := getD_append_zero (pre := a ++ c) (enc := x :: d) (suf := []) (by simp)
  simpa [List.length_append] using h

theorem decLegacy_step {pre suf ppB rexB mpB tail immB : List Nat}
    {pp66 hasRex rexVal mp opByte : Nat}
    (hpp_lt : pp66 < 2) (hhr_lt : hasRex < 2) (hrex_lt : rexVal < 16) (hmp_lt : mp < 4)
    (h0 : hasRex = 0 → rexVal = 0)
    (hppB : ppB = if pp66 = 1 then [102] else [])
    (hrexB : rexB = if hasRex = 1 then [64 + rexVal] else [])
    (hmpB : mpB = if mp = 0 then [] else if mp = 1 then [15] else if mp = 2 then [15, 56] else [15, 58])
    (_hop_lt : opByte < 256)
    (hno66 : pp66 = 0 → hasRex = 0 → mp = 0 → opByte ≠ 102)
    (hnorex : hasRex = 0 → mp = 0 → ¬(64 ≤ opByte ∧ opByte ≤ 79))
    (hno15 : mp = 0 → opByte ≠ 15)
    (hno5658 : mp = 1 → opByte ≠ 56 ∧ opByte ≠ 58) :
    let enc := ppB ++ rexB ++ mpB ++ [opByte] ++ tail ++ immB
    let b := pre ++ enc ++ suf
    let pos := pre.length + (ppB.length + rexB.length + mpB.length + 1)
    let info := opByte + mp * 256 + rexVal * 1024 + hasRex * 16384 + pp66 * 32768
    decLegacy b pre.length =
      if mp = 0 then
        if pp66 ≠ 0 then 0
        else
          let r0 := decLegNomod b pre.length pos info
          if r0 ≠ 0 then r0
          else if pos ≥ b.length then 0
          else if rexVal / 8 = 1 then
            if b.getD pos 0 / 64 = 3 then decLegW1Reg b pre.length pos info
            else decLegW1Mem b pre.length pos info
          else decLegW0M0 b pre.length pos info
      else if mp = 2 ∨ mp = 3 then decLegM23 b pre.length pos info
      else if pp66 = 0 then decLegM1P0 b pre.length pos info
      else decLegM1P66 b pre.length pos info := by
  intro enc b pos info
  have hget : ∀ c d x, b = pre ++ c ++ (x :: d) → b.getD (pre.length + c.length) 0 = x := by
    intro c d x hb; rw [hb]; exact getD_mid_split pre c d x
  have hlen_lt : pre.length < b.length := by simp [b, enc]; omega
  have hp1_eq : pre.length + ppB.length < b.length := by simp [b, enc]; omega
  have hp2_eq : pre.length + (ppB.length + rexB.length) < b.length := by simp [b, enc]; omega
  have hstep_pp : decLegacy b pre.length = decLegacyAfterPp b pre.length (pre.length + ppB.length) pp66 := by
    unfold decLegacy
    rw [ite_eq_right (show ¬(pre.length ≥ b.length) by omega)]
    by_cases hp : pp66 = 1
    · subst hp; subst hppB
      have g0 : b.getD pre.length 0 = 102 := by
        simpa using hget [] (rexB ++ mpB ++ [opByte] ++ tail ++ immB ++ suf) 102 (by simp [b, enc, List.append_assoc])
      rw [g0, ite_eq_left rfl]; simp
    · have hp0 : pp66 = 0 := by omega
      subst hp0; subst hppB
      have g0 : b.getD pre.length 0 ≠ 102 := by
        by_cases hhr : hasRex = 1
        · subst hhr; subst hrexB
          have g := hget [] (mpB ++ [opByte] ++ tail ++ immB ++ suf) (64 + rexVal) (by simp [b, enc, List.append_assoc])
          simp only [List.length_nil, Nat.add_zero] at g; rw [g]; omega
        · have hhr0 : hasRex = 0 := by omega
          subst hhr0; subst hrexB
          by_cases hm0 : mp = 0
          · subst hm0; subst hmpB
            have g := hget [] (tail ++ immB ++ suf) opByte (by simp [b, enc, List.append_assoc])
            simp only [List.length_nil, Nat.add_zero] at g; rw [g]; exact hno66 rfl rfl rfl
          · have g := hget [] ((if mp = 1 then [] else if mp = 2 then [56] else [58]) ++ [opByte] ++ tail ++ immB ++ suf) 15 (by
              subst hmpB; by_cases hm1 : mp = 1
              · simp [b, enc, hm0, hm1, List.append_assoc]
              · by_cases hm2 : mp = 2 <;> simp [b, enc, hm0, hm1, hm2, List.append_assoc])
            simp only [List.length_nil, Nat.add_zero] at g; rw [g]; decide
      rw [ite_eq_right g0]; simp
  have hstep_rex : decLegacyAfterPp b pre.length (pre.length + ppB.length) pp66 =
      decLegacyAfterRex b pre.length (pre.length + (ppB.length + rexB.length)) (rexVal * 1024 + hasRex * 16384 + pp66 * 32768) := by
    unfold decLegacyAfterPp; dsimp only
    rw [ite_eq_right (show ¬(pre.length + ppB.length ≥ b.length) by omega)]
    by_cases hhr : hasRex = 1
    · subst hhr; subst hrexB
      have g : b.getD (pre.length + ppB.length) 0 = 64 + rexVal :=
        hget ppB (mpB ++ [opByte] ++ tail ++ immB ++ suf) (64 + rexVal) (by simp [b, enc, List.append_assoc])
      rw [g, ite_eq_left (by omega), show (64 + rexVal) % 16 = rexVal by omega]
      simp [Nat.add_assoc]
    · have hhr0 : hasRex = 0 := by omega
      have hrv0 : rexVal = 0 := h0 hhr0
      subst hhr0; subst hrv0; subst hrexB
      have g : ¬(b.getD (pre.length + ppB.length) 0 ≥ 64 ∧ b.getD (pre.length + ppB.length) 0 ≤ 79) := by
        by_cases hm0 : mp = 0
        · subst hm0; subst hmpB
          have g' := hget ppB (tail ++ immB ++ suf) opByte (by simp [b, enc, List.append_assoc])
          rw [g']; exact hnorex rfl rfl
        · have g' := hget ppB ((if mp = 1 then [] else if mp = 2 then [56] else [58]) ++ [opByte] ++ tail ++ immB ++ suf) 15 (by
            subst hmpB; by_cases hm1 : mp = 1
            · simp [b, enc, hm0, hm1, List.append_assoc]
            · by_cases hm2 : mp = 2 <;> simp [b, enc, hm0, hm1, hm2, List.append_assoc])
          rw [g']; omega
      rw [ite_eq_right g]; simp
  rw [hstep_pp, hstep_rex]
  unfold decLegacyAfterRex; dsimp only
  let pfx := rexVal * 1024 + hasRex * 16384 + pp66 * 32768
  have hpfx_pp : pfx / 32768 = pp66 := by
    have : pfx = (rexVal * 1024 + hasRex * 16384) + 32768 * pp66 := by dsimp only [pfx]; omega
    rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hpfx_w : (pfx / 8192) % 2 = rexVal / 8 := by
    have : pfx = (rexVal % 8 * 1024) + 8192 * (rexVal / 8 + 2 * (hasRex + 2 * pp66)) := by dsimp only [pfx]; omega
    rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [ite_eq_right (show ¬(pre.length + (ppB.length + rexB.length) ≥ b.length) by omega)]
  by_cases hm0 : mp = 0
  · subst hm0; subst hmpB
    have gop : b.getD (pre.length + (ppB.length + rexB.length)) 0 = opByte := by
      have g := hget (ppB ++ rexB) (tail ++ immB ++ suf) opByte (by simp [b, enc, List.append_assoc])
      simpa [List.length_append] using g
    rw [gop, ite_eq_left (hno15 rfl), ite_eq_left rfl, hpfx_pp, hpfx_w]
    have hpos_e : pre.length + (ppB.length + rexB.length) + 1 = pos := by dsimp only [pos]; simp; omega
    have hinf_e : opByte + pfx = info := by dsimp only [pfx, info]; omega
    rw [hpos_e, hinf_e]
  · rw [ite_eq_right hm0]
    have g15 : b.getD (pre.length + (ppB.length + rexB.length)) 0 = 15 := by
      have g := hget (ppB ++ rexB) ((if mp = 1 then [] else if mp = 2 then [56] else [58]) ++ [opByte] ++ tail ++ immB ++ suf) 15 (by
        subst hmpB; by_cases hm1 : mp = 1
        · simp [b, enc, hm0, hm1, List.append_assoc]
        · by_cases hm2 : mp = 2 <;> simp [b, enc, hm0, hm1, hm2, List.append_assoc])
      simpa [List.length_append] using g
    rw [g15, ite_eq_right (by omega)]
    have hlt1 : ¬(pre.length + (ppB.length + rexB.length) + 1 ≥ b.length) := by
      have : ppB.length + rexB.length + 1 < enc.length := by
        subst hmpB; by_cases hm1 : mp = 1
        · simp [enc, hm0, hm1]; omega
        · by_cases hm2 : mp = 2 <;> simp [enc, hm0, hm1, hm2] <;> omega
      simp [b]; omega
    rw [ite_eq_right hlt1]
    by_cases hm1 : mp = 1
    · subst hm1; subst hmpB
      have gop : b.getD (pre.length + (ppB.length + rexB.length) + 1) 0 = opByte := by
        have g := hget (ppB ++ rexB ++ [15]) (tail ++ immB ++ suf) opByte (by simp [b, enc, List.append_assoc])
        simpa [List.length_append, Nat.add_assoc] using g
      have hne := hno5658 rfl
      rw [gop, ite_eq_right hne.1, ite_eq_right hne.2, ite_eq_right (show ¬(1 = 2 ∨ 1 = 3) by decide), hpfx_pp]
      have hpos_e : pre.length + (ppB.length + rexB.length) + 2 = pos := by dsimp only [pos]; simp; omega
      have hinf_e : opByte + 256 + pfx = info := by dsimp only [pfx, info]; omega
      rw [hpos_e, hinf_e]
    · by_cases hm2 : mp = 2
      · subst hm2; subst hmpB
        have g56 : b.getD (pre.length + (ppB.length + rexB.length) + 1) 0 = 56 := by
          have g := hget (ppB ++ rexB ++ [15]) (opByte :: (tail ++ immB ++ suf)) 56 (by simp [b, enc, List.append_assoc])
          simpa [List.length_append, Nat.add_assoc] using g
        have gop : b.getD (pre.length + (ppB.length + rexB.length) + 2) 0 = opByte := by
          have g := hget (ppB ++ rexB ++ [15, 56]) (tail ++ immB ++ suf) opByte (by simp [b, enc, List.append_assoc])
          simpa [List.length_append, Nat.add_assoc] using g
        have hlt2 : ¬(pre.length + (ppB.length + rexB.length) + 2 ≥ b.length) := by simp [b, enc]; omega
        rw [g56, ite_eq_left rfl, ite_eq_right hlt2, gop, ite_eq_left (Or.inl rfl)]
        have hpos_e : pre.length + (ppB.length + rexB.length) + 3 = pos := by dsimp only [pos]; simp; omega
        have hinf_e : opByte + 512 + pfx = info := by dsimp only [pfx, info]; omega
        rw [hpos_e, hinf_e]
      · have hm3 : mp = 3 := by omega
        subst hm3; subst hmpB
        have g58 : b.getD (pre.length + (ppB.length + rexB.length) + 1) 0 = 58 := by
          have g := hget (ppB ++ rexB ++ [15]) (opByte :: (tail ++ immB ++ suf)) 58 (by simp [b, enc, List.append_assoc])
          simpa [List.length_append, Nat.add_assoc] using g
        have gop : b.getD (pre.length + (ppB.length + rexB.length) + 2) 0 = opByte := by
          have g := hget (ppB ++ rexB ++ [15, 58]) (tail ++ immB ++ suf) opByte (by simp [b, enc, List.append_assoc])
          simpa [List.length_append, Nat.add_assoc] using g
        have hlt2 : ¬(pre.length + (ppB.length + rexB.length) + 2 ≥ b.length) := by simp [b, enc]; omega
        rw [g58, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right hlt2, gop, ite_eq_left (Or.inr rfl)]
        have hpos_e : pre.length + (ppB.length + rexB.length) + 3 = pos := by dsimp only [pos]; simp; omega
        have hinf_e : opByte + 768 + pfx = info := by dsimp only [pfx, info]; omega
        rw [hpos_e, hinf_e]

/-! ## Generic `decEvex_step` and `decVex_step` prefix reductions -/

theorem decEvex_step {pre suf tail immB : List Nat}
    {rr rx rb r2 mp wbit v pp lbit k op : Nat}
    (hrr : rr < 2) (hrx : rx < 2) (hrb : rb < 2) (hr2 : r2 < 2) (hmp : mp < 8)
    (hw : wbit < 2) (hv : v < 32) (hpp : pp < 4) (hl : lbit < 4) (hk : k < 8)
    (htail : 1 ≤ tail.length) :
    let p0 := (1 - rr) * 128 + (1 - rx) * 64 + (1 - rb) * 32 + (1 - r2) * 16 + mp
    let p1 := wbit * 128 + (15 - v % 16) * 8 + 4 + pp
    let p2 := lbit * 32 + (1 - v / 16) * 8 + k
    let enc := [98, p0, p1, p2, op] ++ tail ++ immB
    let b := pre ++ enc ++ suf
    decOne b pre.length =
      (if lbit = 0 then
        if wbit ≠ 0 ∨ pp ≠ 1 ∨ mp ≠ 1 ∨ k ≠ 0 ∨ tail.getD 0 0 / 64 ≠ 3 then 0
        else if op = 239 then packRes 76 130 4 6
        else if op = 114 ∧ (tail.getD 0 0 / 8) % 8 = 0 ∧ rr = 0 ∧ r2 = 0 ∧ b.length - pre.length ≥ 7 then packRes 77 131 4 7
        else 0
      else if lbit ≠ 2 then 0
      else if tail.getD 0 0 / 64 < 3 then decEvexMem b pre.length
      else decEvexReg b pre.length) ∧
    b.getD (pre.length + 1) 0 = p0 ∧ b.getD (pre.length + 2) 0 = p1 ∧
    b.getD (pre.length + 3) 0 = p2 ∧ b.getD (pre.length + 4) 0 = op ∧
    b.getD (pre.length + 5) 0 = tail.getD 0 0 ∧
    (∀ i, i < immB.length → b.getD (pre.length + 5 + tail.length + i) 0 = immB.getD i 0) ∧
    b.length - pre.length ≥ 5 + tail.length + immB.length := by
  intro p0 p1 p2 enc b
  have hget : ∀ c d x, b = pre ++ c ++ (x :: d) → b.getD (pre.length + c.length) 0 = x := by
    intro c d x hb; rw [hb]; exact getD_mid_split pre c d x
  have g0 : b.getD pre.length 0 = 98 := by
    simpa using hget [] (p0 :: p1 :: p2 :: op :: (tail ++ immB ++ suf)) 98 (by simp [b, enc, List.append_assoc])
  have g1 : b.getD (pre.length + 1) 0 = p0 := by
    simpa using hget [98] (p1 :: p2 :: op :: (tail ++ immB ++ suf)) p0 (by simp [b, enc, List.append_assoc])
  have g2 : b.getD (pre.length + 2) 0 = p1 := by
    simpa using hget [98, p0] (p2 :: op :: (tail ++ immB ++ suf)) p1 (by simp [b, enc, List.append_assoc])
  have g3 : b.getD (pre.length + 3) 0 = p2 := by
    simpa using hget [98, p0, p1] (op :: (tail ++ immB ++ suf)) p2 (by simp [b, enc, List.append_assoc])
  have g4 : b.getD (pre.length + 4) 0 = op := by
    simpa using hget [98, p0, p1, p2] (tail ++ immB ++ suf) op (by simp [b, enc, List.append_assoc])
  have g5 : b.getD (pre.length + 5) 0 = tail.getD 0 0 := by
    cases tail with
    | nil => simp at htail
    | cons t0 ts =>
      simpa using hget [98, p0, p1, p2, op] (ts ++ immB ++ suf) t0 (by simp [b, enc, List.append_assoc])
  have g_imm : ∀ i, i < immB.length → b.getD (pre.length + 5 + tail.length + i) 0 = immB.getD i 0 := by
    intro i hi
    have hsp : b = (pre ++ [98, p0, p1, p2, op] ++ tail) ++ immB ++ suf := by simp [b, enc, List.append_assoc]
    have hidx : pre.length + 5 + tail.length + i = (pre ++ [98, p0, p1, p2, op] ++ tail).length + i := by simp; omega
    rw [hsp, hidx, getD_append_mid (pre := pre ++ [98, p0, p1, p2, op] ++ tail) (enc := immB) (suf := suf) hi,
        getD_eq_getElem hi]
  have hrem : b.length - pre.length ≥ 5 + tail.length + immB.length := by
    simp only [b, enc, List.length_append, List.length_cons, List.length_nil]; omega
  refine ⟨?_, g1, g2, g3, g4, g5, g_imm, hrem⟩
  rw [decOne_evex_eq g0 (by simp [b, enc])]
  unfold decEvex; dsimp only
  have up0 := evex_p0_unpack hrr hrx hrb hr2 hmp
  have up1 := evex_p1_unpack hw hv hpp
  have up2 := evex_p2_unpack hl hv hk
  rw [g0, g1, g2, g3, g4, g5,
      ite_eq_right (show ¬(b.length - pre.length < 6 ∨ (98 : Nat) ≠ 98) by omega),
      up0.1, up1.1, up2.1, up2.2.1,
      ite_eq_right (show ¬((0 : Nat) ≠ 0 ∨ (1 : Nat) ≠ 1 ∨ (0 : Nat) ≠ 0 ∨ (0 : Nat) ≠ 0) by decide),
      up2.2.2.1, up0.2.2.1, up0.2.2.2.2.2, up1.2.1, up1.2.2.2, up0.2.1, up2.2.2.2.2]

theorem decVex_step {pre suf tail immB : List Nat}
    {rr rx rb mp wbit v pp op : Nat}
    (hrr : rr < 2) (hrx : rx < 2) (hrb : rb < 2) (hmp1 : 1 ≤ mp) (hmp3 : mp ≤ 3)
    (hw : wbit < 2) (hv : v < 16) (hpp : pp < 4) (hop : op < 256)
    (hnot_vzu : op ≠ 119) (htail : 1 ≤ tail.length) :
    let last := (15 - v) * 8 + pp
    let head := if rx == 0 && rb == 0 && wbit == 0 && mp == 1 then [197, (1 - rr) * 128 + last]
                else [196, (1 - rr) * 128 + (1 - rx) * 64 + (1 - rb) * 32 + mp, wbit * 128 + last]
    let enc := head ++ [op] ++ tail ++ immB
    let b := pre ++ enc ++ suf
    let pos := pre.length + head.length + 1
    let vinfo := op + mp * 256 + pp * 1024 + wbit * 4096 + rr * 8192 + rx * 16384 + rb * 32768 + v * 65536
    decOne b pre.length =
      (if tail.getD 0 0 / 64 < 3 then decVexMem b pre.length pos vinfo
       else decVexReg b pre.length pos vinfo) ∧
    pos - pre.length = head.length + 1 ∧
    b.getD pos 0 = tail.getD 0 0 ∧
    (∀ i, i < immB.length → b.getD (pos + tail.length + i) 0 = immB.getD i 0) ∧
    b.length - pos ≥ tail.length + immB.length := by
  intro last head enc b pos vinfo
  have hget : ∀ c d x, b = pre ++ c ++ (x :: d) → b.getD (pre.length + c.length) 0 = x := by
    intro c d x hb; rw [hb]; exact getD_mid_split pre c d x
  have gpos : b.getD pos 0 = tail.getD 0 0 := by
    cases tail with
    | nil => simp at htail
    | cons t0 ts =>
      have h := hget (head ++ [op]) (ts ++ immB ++ suf) t0 (by simp [b, enc, List.append_assoc])
      simpa [pos, List.length_append, Nat.add_assoc] using h
  have g_imm : ∀ i, i < immB.length → b.getD (pos + tail.length + i) 0 = immB.getD i 0 := by
    intro i hi
    have hsp : b = (pre ++ head ++ [op] ++ tail) ++ immB ++ suf := by simp [b, enc, List.append_assoc]
    have hidx : pos + tail.length + i = (pre ++ head ++ [op] ++ tail).length + i := by simp [pos]; omega
    rw [hsp, hidx, getD_append_mid (pre := pre ++ head ++ [op] ++ tail) (enc := immB) (suf := suf) hi,
        getD_eq_getElem hi]
  have hrem : b.length - pos ≥ tail.length + immB.length := by simp [b, enc, pos]; omega
  refine ⟨?_, by dsimp only [pos]; omega, gpos, g_imm, hrem⟩
  by_cases h2 : (rx == 0 && rb == 0 && wbit == 0 && mp == 1) = true
  · have hh : head = [197, (1 - rr) * 128 + last] := by dsimp only [head]; simp [h2]
    have h2' : rx = 0 ∧ rb = 0 ∧ wbit = 0 ∧ mp = 1 := by
      simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩
    rcases h2' with ⟨hrx0, hrb0, hw0, hmp_1⟩
    have g0 : b.getD pre.length 0 = 197 := by
      simpa using hget [] (((1 - rr) * 128 + last) :: op :: (tail ++ immB ++ suf)) 197 (by simp [b, enc, hh, List.append_assoc])
    have g1 : b.getD (pre.length + 1) 0 = (1 - rr) * 128 + last := by
      simpa using hget [197] (op :: (tail ++ immB ++ suf)) ((1 - rr) * 128 + last) (by simp [b, enc, hh, List.append_assoc])
    have g2 : b.getD (pre.length + 2) 0 = op := by
      simpa using hget [197, (1 - rr) * 128 + last] (tail ++ immB ++ suf) op (by simp [b, enc, hh, List.append_assoc])
    have hpos3 : pos = pre.length + 3 := by dsimp only [pos]; rw [hh]; simp
    have hvi : op + 256 + pp * 1024 + rr * 8192 + v * 65536 = vinfo := by
      dsimp only [vinfo]; rw [hrx0, hrb0, hw0, hmp_1]; omega
    rw [decOne_vex_eq (Or.inr g0) (by simp [b, enc, hh])]
    unfold decVex; dsimp only
    have up := vex2_p1_unpack hrr hv hpp
    rw [g0, g1, g2, ite_eq_right (show ¬(b.length - pre.length < 3) by simp [b, enc, hh]),
        ite_eq_left rfl, up.1, ite_eq_right (show ¬((0 : Nat) ≠ 0) by decide),
        ite_eq_right hnot_vzu, ite_eq_right (show ¬(b.length - pre.length < 4) by simp [b, enc, hh]; omega),
        up.2.1, up.2.2.1, up.2.2.2, hvi, ← hpos3, gpos]
  · have hh : head = [196, (1 - rr) * 128 + (1 - rx) * 64 + (1 - rb) * 32 + mp, wbit * 128 + last] := by
      dsimp only [head]; simp [h2]
    have hnc : ¬(rx = 0 ∧ rb = 0 ∧ wbit = 0 ∧ mp = 1) := by
      intro hc; apply h2; simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
    have g0 : b.getD pre.length 0 = 196 := by
      simpa using hget [] (((1 - rr) * 128 + (1 - rx) * 64 + (1 - rb) * 32 + mp) :: (wbit * 128 + last) :: op :: (tail ++ immB ++ suf)) 196 (by simp [b, enc, hh, List.append_assoc])
    have g1 : b.getD (pre.length + 1) 0 = (1 - rr) * 128 + (1 - rx) * 64 + (1 - rb) * 32 + mp := by
      simpa using hget [196] ((wbit * 128 + last) :: op :: (tail ++ immB ++ suf)) ((1 - rr) * 128 + (1 - rx) * 64 + (1 - rb) * 32 + mp) (by simp [b, enc, hh, List.append_assoc])
    have g2 : b.getD (pre.length + 2) 0 = wbit * 128 + last := by
      simpa using hget [196, (1 - rr) * 128 + (1 - rx) * 64 + (1 - rb) * 32 + mp] (op :: (tail ++ immB ++ suf)) (wbit * 128 + last) (by simp [b, enc, hh, List.append_assoc])
    have g3 : b.getD (pre.length + 3) 0 = op := by
      simpa using hget [196, (1 - rr) * 128 + (1 - rx) * 64 + (1 - rb) * 32 + mp, wbit * 128 + last] (tail ++ immB ++ suf) op (by simp [b, enc, hh, List.append_assoc])
    have hpos4 : pos = pre.length + 4 := by dsimp only [pos]; rw [hh]; simp
    rw [decOne_vex_eq (Or.inl g0) (by simp [b, enc, hh])]
    unfold decVex; dsimp only
    have up1 := vex3_p1_unpack (mp := mp) hrr hrx hrb (by omega)
    have up2 := vex3_p2_unpack hw hv hpp
    rw [g0, g1, g2, g3, ite_eq_right (show ¬(b.length - pre.length < 3) by simp [b, enc, hh]),
        ite_eq_right (show (196 : Nat) ≠ 197 by decide), ite_eq_left rfl,
        ite_eq_right (show ¬(b.length - pre.length < 5) by simp [b, enc, hh]; omega),
        up1.1, up1.2.1, up1.2.2.1, up1.2.2.2, up2.1, up2.2.1, up2.2.2.1, up2.2.2.2,
        ite_eq_right (show ¬((0 : Nat) ≠ 0 ∨ mp = 0 ∨ mp ≥ 4 ∨ rx = 0 ∧ rb = 0 ∧ wbit = 0 ∧ mp = 1) by omega)]
    rw [← hpos4, gpos]

end X86Tab
