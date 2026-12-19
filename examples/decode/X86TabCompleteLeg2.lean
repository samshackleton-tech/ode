import X86TabCompleteLeg1

/-!
Completeness of `decOne` across the remaining 55 Legacy ways (`decLegW0M0` 14, `decLegM1P0` 23,
`decLegM1P66` 13, `decLegM23` 5) and the top-level universal `decOne_complete` theorem across
all 184 ways in `specWays`.
-/

namespace X86Tab

theorem ite_eq_right_eq {P : Prop} [Decidable P] {α : Type} {a b c : α} (h : ¬P) (hbc : b = c) :
    (if P then a else b) = c := by
  rw [ite_eq_right h, hbc]

theorem ite_eq_left_eq {P : Prop} [Decidable P] {α : Type} {a b c : α} (h : P) (hac : a = c) :
    (if P then a else b) = c := by
  rw [ite_eq_left h, hac]

theorem ite_hasRex_norm_eq {w rr rx rb a b c : Nat} (hw : w < 2) (hrr : rr < 2) (hrx : rx < 2) (hrb : rb < 2)
    (hbc : b = c) :
    (if (if w * 8 + rr * 4 + rx * 2 + rb ≠ 0 ∨ false = true then 1 else 0) = 0 ∧ w + rr + rx + rb ≠ 0 then a
     else if (if w * 8 + rr * 4 + rx * 2 + rb ≠ 0 ∨ false = true then 1 else 0) ≠ 0 ∧ w + rr + rx + rb = 0 then a
     else b) = c := by
  by_cases h : w * 8 + rr * 4 + rx * 2 + rb = 0
  · have hsum : w + rr + rx + rb = 0 := by omega
    have hhr : (if w * 8 + rr * 4 + rx * 2 + rb ≠ 0 ∨ false = true then 1 else 0) = 0 := by
      apply iteF; rintro (h1 | h1)
      · exact h1 h
      · cases h1
    rw [hhr, iteF (by omega), iteF (by omega), hbc]
  · have hsum : w + rr + rx + rb ≠ 0 := by omega
    have hhr : (if w * 8 + rr * 4 + rx * 2 + rb ≠ 0 ∨ false = true then 1 else 0) = 1 :=
      iteT (Or.inl h)
    rw [hhr, iteF (by omega), iteF (by omega), hbc]

theorem ite_hasRex_norm0_eq {rr rx rb a b c : Nat} (hrr : rr < 2) (hrx : rx < 2) (hrb : rb < 2)
    (hbc : b = c) :
    (if (if 0 * 8 + rr * 4 + rx * 2 + rb ≠ 0 ∨ false = true then 1 else 0) = 0 ∧ rr + rx + rb ≠ 0 then a
     else if (if 0 * 8 + rr * 4 + rx * 2 + rb ≠ 0 ∨ false = true then 1 else 0) ≠ 0 ∧ rr + rx + rb = 0 then a
     else b) = c := by
  by_cases h : 0 * 8 + rr * 4 + rx * 2 + rb = 0
  · have hsum : rr + rx + rb = 0 := by omega
    have hhr : (if 0 * 8 + rr * 4 + rx * 2 + rb ≠ 0 ∨ false = true then 1 else 0) = 0 := by
      apply iteF; rintro (h1 | h1)
      · exact h1 h
      · cases h1
    rw [hhr, iteF (by omega), iteF (by omega), hbc]
  · have hsum : rr + rx + rb ≠ 0 := by omega
    have hhr : (if 0 * 8 + rr * 4 + rx * 2 + rb ≠ 0 ∨ false = true then 1 else 0) = 1 :=
      iteT (Or.inl h)
    rw [hhr, iteF (by omega), iteF (by omega), hbc]

theorem encodeMemTail_reg3 {reg3 base disp idx scale8 rx rb : Nat} {hasIdx : Bool} {tail : List Nat}
    (hreg : reg3 < 8) (h : encodeMemTail reg3 base disp idx hasIdx scale8 = some (rx, rb, tail)) :
    tail.getD 0 0 / 8 % 8 = reg3 := by
  unfold encodeMemTail at h
  by_cases h1 : (base ≥ 16 || disp ≥ 4294967296) = true
  · simp only [h1, ↓reduceIte] at h; cases h
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : (hasIdx && (idx ≥ 16 || idx == 4)) = true
  · simp only [h2, ↓reduceIte] at h; cases h
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3 : (!hasIdx && idx != 0) = true
  · simp only [h3, ↓reduceIte] at h; cases h
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
  have hbase : base < 16 := by simp only [Bool.or_eq_true, decide_eq_true_eq] at h1; omega
  injection h with h; injection h with hrx_e h2_; injection h2_ with hrb_e hts_e
  subst hrx_e hrb_e hts_e
  have hlow_lt : (if hasIdx = true then (4, [idx % 8 * 8 + base % 8]) else if (base % 8 == 4) = true then (4, [36]) else (base % 8, [])).1 < 8 := by
    cases hasIdx with
    | true => simp
    | false => by_cases hb4 : base % 8 = 4 <;> simp [hb4] <;> omega
  by_cases h0 : (disp == 0 && base % 8 != 5) = true
  · simp only [h0, ↓reduceIte, List.getD, List.getElem?_cons_zero, Option.getD_some]; omega
  · by_cases hf : dispFits8 disp scale8 = true
    · simp only [h0, hf, Bool.false_eq_true, ↓reduceIte, List.getD, List.getElem?_cons_zero, Option.getD_some]; omega
    · simp only [h0, hf, Bool.false_eq_true, ↓reduceIte, List.getD, List.getElem?_cons_zero, Option.getD_some]; omega

local macro "drop_hasRex_norm" : tactic => `(tactic| (
  apply ite_hasRex_norm_eq
  case hw => omega
  case hrr => omega
  case hrx => omega
  case hrb => omega))

local macro "drop_hasRex_norm0" : tactic => `(tactic| (
  apply ite_hasRex_norm0_eq
  case hrr => omega
  case hrx => omega
  case hrb => omega))

local macro "skip_if_f" : tactic => `(tactic| (
  apply ite_eq_right_eq
  case h => omega))

private theorem hasRex_byte8_reg {r rb : Nat} (hr : r < 16) (hrb : rb < 2) :
    let lowByte := decide (4 ≤ r) && decide (r ≤ 7)
    let rv := 0 * 8 + r / 8 % 2 * 4 + 0 * 2 + rb
    let hr_v := if rv ≠ 0 ∨ lowByte = true then 1 else 0
    ((r / 8 % 2 ≠ 0 ∨ rb ≠ 0 ∨ r % 8 ≥ 4) → hr_v = 1) ∧
    (¬(r / 8 % 2 ≠ 0 ∨ rb ≠ 0 ∨ r % 8 ≥ 4) → hr_v = 0) := by
  dsimp only; constructor <;> intro h
  · have ht : 0 * 8 + r / 8 % 2 * 4 + 0 * 2 + rb ≠ 0 ∨ (decide (4 ≤ r) && decide (r ≤ 7)) = true := by
      by_cases h1 : r / 8 % 2 ≠ 0 ∨ rb ≠ 0
      · left; omega
      · right; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    exact iteT ht
  · have hf : ¬(0 * 8 + r / 8 % 2 * 4 + 0 * 2 + rb ≠ 0 ∨ (decide (4 ≤ r) && decide (r ≤ 7)) = true) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    exact iteF hf

private theorem hasRex_byte8_rm {rr rm : Nat} (hrr : rr < 2) (hrm : rm < 16) :
    let lowByte := decide (4 ≤ rm) && decide (rm ≤ 7)
    let rv := 0 * 8 + rr * 4 + 0 * 2 + rm / 8 % 2
    let hr_v := if rv ≠ 0 ∨ lowByte = true then 1 else 0
    ((rr ≠ 0 ∨ rm / 8 % 2 ≠ 0 ∨ rm % 8 ≥ 4) → hr_v = 1) ∧
    (¬(rr ≠ 0 ∨ rm / 8 % 2 ≠ 0 ∨ rm % 8 ≥ 4) → hr_v = 0) := by
  dsimp only; constructor <;> intro h
  · have ht : 0 * 8 + rr * 4 + 0 * 2 + rm / 8 % 2 ≠ 0 ∨ (decide (4 ≤ rm) && decide (rm ≤ 7)) = true := by
      by_cases h1 : rr ≠ 0 ∨ rm / 8 % 2 ≠ 0
      · left; omega
      · right; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    exact iteT ht
  · have hf : ¬(0 * 8 + rr * 4 + 0 * 2 + rm / 8 % 2 ≠ 0 ∨ (decide (4 ≤ rm) && decide (rm ≤ 7)) = true) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    exact iteF hf

/-! ## All 14 `decLegW0M0` ways complete -/

local macro "finish_leg_w0m0_rm" bnd:ident enc:ident pre:ident suf:ident he:ident : tactic => `(tactic| (
  dsimp only [wayAt, sw4, sw5] at *
  simp only [Nat.reduceDiv, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte] at *
  rcases leg_one_complete $bnd $enc $pre $suf rfl (by decide) (by unfold digitOkLeg; decide) (by unfold opOkLeg; decide) $he with
    ⟨rx, rb, lowByte, tail, hi, hreg_ok, hrv_lt, hrx_lt, hrb_lt, hmk_ok, henc,
     ⟨hu_op, hu_mp, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, hu_pp⟩, hdec, hblen, gpos, g_imm, hrem⟩
  dsimp only at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, show ¬((0 : Nat) = 102) by decide, show ¬((0 : Nat) ≠ 0) by decide] at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  subst henc
  have himm_len := immOk_len hi; dsimp only at himm_len
  (try (have hreg_b := regLimOk_bounds hreg_ok; dsimp only at hreg_b))
  rcases hmk_ok with ⟨hrm_ok, hrm16, hsm_ok, hrx_eq, hrb_eq, hlb_eq, htl⟩
  subst hrx_eq; subst hrb_eq
  (try simp only [show (Byte8Kind.none == Byte8Kind.rm) = false from rfl, show (Byte8Kind.none == Byte8Kind.reg) = false from rfl, Bool.false_and, Bool.or_false, Bool.false_or] at hlb_eq)
  subst hlb_eq
  (try (have hrm_b := regLimOk_bounds hrm_ok; dsimp only at hrm_b))
  have hmrm := mrm_rm_eq htl (by omega) (by omega)
  subst htl
  have gp0 := gpos (by simp)
  simp only [List.length_cons, List.length_nil] at hrem g_imm
  (try (have himm_ex := get_imm0_ex g_imm himm_len; simp only [Nat.zero_add] at himm_ex))
  rw [hdec, decLegNomod_zero (by rw [hu_op]; decide), iteF (by decide), iteF (by omega), iteF (by decide)]
  unfold decLegW0M0; dsimp only
  simp only [hblen, gp0, hu_op, hu_rb, hu_rx, hu_rr, hu_hr, hmrm.1, hmrm.2.1, hmrm.2.2]
  rw [iteF (by decide)]
  drop_hasRex_norm0
  clear hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hi gpos g_imm gp0 hmrm
  step_ite
  (try simp only [List.length_append, List.length_cons, List.length_nil])
  solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega))))

local macro "finish_leg_w0m0_mem" bnd:ident enc:ident pre:ident suf:ident he:ident : tactic => `(tactic| (
  dsimp only [wayAt, sw4, sw5] at *
  simp only [Nat.reduceDiv, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte] at *
  rcases leg_one_complete $bnd $enc $pre $suf rfl (by decide) (by unfold digitOkLeg; decide) (by unfold opOkLeg; decide) $he with
    ⟨rx, rb, lowByte, tail, hi, hreg_ok, hrv_lt, hrx_lt, hrb_lt, hmk_ok, henc,
     ⟨hu_op, hu_mp, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, hu_pp⟩, hdec, hblen, gpos, g_imm, hrem⟩
  dsimp only at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, show ¬((0 : Nat) = 102) by decide, show ¬((0 : Nat) ≠ 0) by decide] at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  subst henc
  have himm_len := immOk_len hi; dsimp only at himm_len
  (try (have hreg_b := regLimOk_bounds hreg_ok; dsimp only at hreg_b))
  rcases hmk_ok with ⟨hmt, hrx_eq, htl_len, hlb_eq⟩
  subst hrx_eq
  (try simp only [show (Byte8Kind.none == Byte8Kind.reg) = false from rfl, Bool.false_and, Bool.or_false, Bool.false_or] at hlb_eq)
  subst hlb_eq
  have hmd := encodeMemTail_md_lt (by omega) hmt
  have hreg3 := encodeMemTail_reg3 (by omega) hmt
  have gp0 := gpos htl_len
  rw [hdec, decLegNomod_zero (by rw [hu_op]; decide), iteF (by decide), iteF (by omega), iteF (by decide)]
  unfold decLegW0M0; dsimp only
  simp only [hblen, gp0, hu_op, hu_rb, hu_rx, hu_rr, hu_hr, hreg3]
  rw [iteF (by decide)]
  drop_hasRex_norm0
  rw [iteF (by omega), leg_mem_parse_0 hmt (by omega)]
  have hmd_lt := hmd.2.2.2.1
  clear hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hi gpos g_imm gp0 hmd hmt hreg3
  (try rw [himm_len] at hrem)
  step_ite
  (try simp only [List.length_append, List.length_cons, List.length_nil])
  solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega))))

private theorem leg_w0m0_67 {bnd : InstBind} {enc pre suf : List Nat}
    (he : encodeWay (wayAt 67) bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes (wayAt 67).rowId (wayAt 67).wayId (wayAt 67).need enc.length := by
  dsimp only [wayAt, sw5] at *
  simp only [Nat.reduceDiv, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte] at *
  rcases leg_one_complete bnd enc pre suf rfl (by decide) (by unfold digitOkLeg; decide) (by unfold opOkLeg; decide) he with
    ⟨rx, rb, lowByte, tail, hi, hreg_ok, hrv_lt, hrx_lt, hrb_lt, hmk_ok, henc,
     ⟨hu_op, hu_mp, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, hu_pp⟩, hdec, hblen, gpos, g_imm, hrem⟩
  dsimp only at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, show ¬((0 : Nat) = 102) by decide, show ¬((0 : Nat) ≠ 0) by decide] at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  subst henc
  have himm_len := immOk_len hi; dsimp only at himm_len
  rcases hmk_ok with ⟨hmt, hrx_eq, htl_len, hlb_eq⟩
  subst hrx_eq
  simp only [show (Byte8Kind.reg == Byte8Kind.reg) = true from rfl, Bool.true_and, Bool.or_false] at hlb_eq
  subst hlb_eq
  have hmd := encodeMemTail_md_lt (by omega) hmt
  have hreg3 := encodeMemTail_reg3 (by omega) hmt
  have gp0 := gpos htl_len
  rw [hdec, decLegNomod_zero (by rw [hu_op]; decide), iteF (by decide), iteF (by omega), iteF (by decide)]
  unfold decLegW0M0; dsimp only
  simp only [hblen, gp0, hu_op, hu_rb, hu_rx, hu_rr, hu_hr, hreg3, ↓reduceIte]
  have hhr := hasRex_byte8_reg (r := bnd.reg) (rb := rb) (by omega) (by omega)
  dsimp only at hhr
  by_cases hcond : bnd.reg / 8 % 2 ≠ 0 ∨ rb ≠ 0 ∨ bnd.reg % 8 ≥ 4
  · rw [iteT hcond, hhr.1 hcond, iteF (by decide), leg_mem_parse_0 hmt (by omega), iteT (by omega)]
    congr 1; rw [himm_len]; simp; omega
  · rw [iteF hcond, hhr.2 hcond, iteF (by decide), leg_mem_parse_0 hmt (by omega), iteT (by omega)]
    congr 1; rw [himm_len]; simp; omega

private theorem leg_w0m0_rm1 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 51, wayAt 55, wayAt 56, wayAt 57])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> finish_leg_w0m0_rm bnd enc pre suf he

private theorem leg_w0m0_rm2 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 59, wayAt 60, wayAt 61])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> finish_leg_w0m0_rm bnd enc pre suf he

private theorem leg_w0m0_rm3 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 62, wayAt 63, wayAt 69])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> finish_leg_w0m0_rm bnd enc pre suf he

private theorem leg_w0m0_mem {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 53, wayAt 54, wayAt 68])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> finish_leg_w0m0_mem bnd enc pre suf he

theorem leg_w0m0_complete {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 51, wayAt 53, wayAt 54, wayAt 55, wayAt 56, wayAt 57, wayAt 59,
               wayAt 60, wayAt 61, wayAt 62, wayAt 63, wayAt 67, wayAt 68, wayAt 69])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals solve
    | (subst h; exact leg_w0m0_67 he)
    | (apply leg_w0m0_rm1 _ he; simp [h])
    | (apply leg_w0m0_rm2 _ he; simp [h])
    | (apply leg_w0m0_rm3 _ he; simp [h])
    | (apply leg_w0m0_mem _ he; simp [h])

/-! ## All 23 `decLegM1P0` ways complete -/

local macro "finish_leg_m1p0_nomod" bnd:ident enc:ident pre:ident suf:ident he:ident : tactic => `(tactic| (
  dsimp only [wayAt, sw6, sw7] at *
  simp only [Nat.reduceDiv, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte] at *
  rcases leg_one_complete $bnd $enc $pre $suf rfl (by decide) (by unfold digitOkLeg; decide) (by unfold opOkLeg; decide) $he with
    ⟨rx, rb, lowByte, tail, hi, hreg_ok, hrv_lt, hrx_lt, hrb_lt, hmk_ok, henc,
     ⟨hu_op, hu_mp, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, hu_pp⟩, hdec, hblen, gpos, g_imm, hrem⟩
  dsimp only at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, show ¬((0 : Nat) = 102) by decide, show ¬((0 : Nat) ≠ 0) by decide] at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  subst henc
  have himm_len := immOk_len hi; dsimp only at himm_len
  have hreg_b := regLimOk_bounds hreg_ok; dsimp only at hreg_b
  rcases hmk_ok with ⟨hrx_eq, hrb_eq, hlb_eq, htl⟩
  subst hrx_eq; subst hrb_eq; subst htl
  simp only [show (Byte8Kind.none == Byte8Kind.reg) = false from rfl, Bool.false_and] at hlb_eq
  subst hlb_eq
  simp only [List.length_nil, Nat.zero_add] at hrem
  rw [hdec]
  unfold decLegM1P0; dsimp only
  simp only [hblen, hu_op, hu_rb, hu_rx, hu_rr, hu_w, hu_hr]
  clear hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hi gpos g_imm
  rw [hreg_b] at hrem ⊢
  simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, Bool.false_eq_true, or_false,
             ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hrem ⊢
  step_ite
  (try simp only [List.length_append, List.length_cons, List.length_nil])
  solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega))))

local macro "finish_leg_m1p0_rm" bnd:ident enc:ident pre:ident suf:ident he:ident : tactic => `(tactic| (
  dsimp only [wayAt, sw0, sw3, sw9, sw11] at *
  simp only [Nat.reduceDiv, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte] at *
  rcases leg_one_complete $bnd $enc $pre $suf rfl (by decide) (by unfold digitOkLeg; decide) (by unfold opOkLeg; decide) $he with
    ⟨rx, rb, lowByte, tail, hi, hreg_ok, hrv_lt, hrx_lt, hrb_lt, hmk_ok, henc,
     ⟨hu_op, hu_mp, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, hu_pp⟩, hdec, hblen, gpos, g_imm, hrem⟩
  dsimp only at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, show ¬((0 : Nat) = 102) by decide, show ¬((0 : Nat) ≠ 0) by decide,
             show ¬((1 : Nat) = 0) by decide, show ¬((1 : Nat) = 2 ∨ (1 : Nat) = 3) by decide] at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  subst henc
  have himm_len := immOk_len hi; dsimp only at himm_len
  (try (have hreg_b := regLimOk_bounds hreg_ok; dsimp only at hreg_b))
  rcases hmk_ok with ⟨hrm_ok, hrm16, hsm_ok, hrx_eq, hrb_eq, hlb_eq, htl⟩
  subst hrx_eq; subst hrb_eq
  (try simp only [show (Byte8Kind.none == Byte8Kind.rm) = false from rfl, show (Byte8Kind.none == Byte8Kind.reg) = false from rfl, Bool.false_and, Bool.or_false, Bool.false_or] at hlb_eq)
  subst hlb_eq
  have hmrm := mrm_rm_eq htl (by omega) (by omega)
  subst htl
  have gp0 := gpos (by simp)
  simp only [List.length_cons, List.length_nil] at hrem
  rw [hdec]
  unfold decLegM1P0; dsimp only
  simp only [hblen, gp0, hu_op, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, hmrm.1, hmrm.2.1, hmrm.2.2]
  skip_if_f; skip_if_f; skip_if_f
  drop_hasRex_norm
  clear hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hi gpos g_imm gp0 hmrm
  step_ite
  (try simp only [List.length_append, List.length_cons, List.length_nil])
  solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega))))

local macro "finish_leg_m1p0_mem" bnd:ident enc:ident pre:ident suf:ident he:ident : tactic => `(tactic| (
  dsimp only [wayAt, sw5, sw8, sw9] at *
  simp only [Nat.reduceDiv, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte] at *
  rcases leg_one_complete $bnd $enc $pre $suf rfl (by decide) (by unfold digitOkLeg; decide) (by unfold opOkLeg; decide) $he with
    ⟨rx, rb, lowByte, tail, hi, hreg_ok, hrv_lt, hrx_lt, hrb_lt, hmk_ok, henc,
     ⟨hu_op, hu_mp, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, hu_pp⟩, hdec, hblen, gpos, g_imm, hrem⟩
  dsimp only at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, show ¬((0 : Nat) = 102) by decide, show ¬((0 : Nat) ≠ 0) by decide,
             show ¬((1 : Nat) = 0) by decide, show ¬((1 : Nat) = 2 ∨ (1 : Nat) = 3) by decide] at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  subst henc
  have himm_len := immOk_len hi; dsimp only at himm_len
  (try (have hreg_b := regLimOk_bounds hreg_ok; dsimp only at hreg_b))
  first
  | (rcases hmk_ok with ⟨hrip4, hrx_eq, hrb_eq, hlb_eq, htl⟩
     subst hrx_eq; subst hrb_eq
     (try simp only [show (Byte8Kind.none == Byte8Kind.reg) = false from rfl, Bool.false_and, Bool.or_false, Bool.false_or] at hlb_eq)
     subst hlb_eq
     have hmrm := mrm_rip_eq htl (by omega)
     subst htl
     have gp0 := gpos (by simp)
     simp only [List.length_cons, List.length_nil, hrip4] at hrem
     rw [hdec]
     unfold decLegM1P0; dsimp only
     simp only [hblen, gp0, hu_op, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, hmrm.1, hmrm.2.2]
     skip_if_f; skip_if_f; skip_if_f
     drop_hasRex_norm
     clear hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hi gpos g_imm gp0 hmrm
     step_ite
     (try simp only [List.length_append, List.length_cons, List.length_nil, hrip4])
     solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega)))
  | (rcases hmk_ok with ⟨hmt, hrx_eq, htl_len, hlb_eq⟩
     subst hrx_eq
     (try simp only [show (Byte8Kind.none == Byte8Kind.reg) = false from rfl, Bool.false_and, Bool.or_false, Bool.false_or] at hlb_eq)
     subst hlb_eq
     have hmd := encodeMemTail_md_lt (by omega) hmt
     have hmd_lt := hmd.2.2.2.1
     have hmd_nrip := hmd.2.2.2.2
     have hreg3 := encodeMemTail_reg3 (by omega) hmt
     have gp0 := gpos htl_len
     rw [hdec]
     unfold decLegM1P0; dsimp only
     simp only [hblen, gp0, hu_op, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, hreg3]
     skip_if_f; skip_if_f
     first
     | (apply ite_eq_left_eq rfl
        skip_if_f; skip_if_f
        drop_hasRex_norm
        rw [leg_mem_parse_0 hmt (by omega)]
        apply ite_eq_left_eq
        case h => omega
        congr 1; rw [himm_len]; simp; (try omega))
     | (skip_if_f
        drop_hasRex_norm
        rw [leg_mem_parse_0 hmt (by omega)]
        clear hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hi gpos g_imm gp0 hmd hmt hreg3
        step_ite
        (try simp only [List.length_append, List.length_cons, List.length_nil])
        solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega))))
  | (rcases hmk_ok with ⟨hmt, htl_len, hlb_eq⟩
     (try simp only [show (Byte8Kind.none == Byte8Kind.reg) = false from rfl, Bool.false_and, Bool.or_false, Bool.false_or] at hlb_eq)
     subst hlb_eq
     have hmd := encodeMemTail_md_lt (by omega) hmt
     have hreg3 := encodeMemTail_reg3 (by omega) hmt
     have gp0 := gpos htl_len
     rw [hdec]
     unfold decLegM1P0; dsimp only
     simp only [hblen, gp0, hu_op, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, hreg3]
     skip_if_f; skip_if_f; skip_if_f
     drop_hasRex_norm
     rw [(leg_mem_parse_1 hmt (by omega)).1, (leg_mem_parse_1 hmt (by omega)).2]
     have hmd_lt := hmd.2.2.2.1; have hmd_nrip := hmd.2.2.2.2
     clear hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hi gpos g_imm gp0 hmd hmt hreg3
     step_ite
     (try simp only [List.length_append, List.length_cons, List.length_nil])
     solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega)))))

private theorem leg_m1p0_65 {bnd : InstBind} {enc pre suf : List Nat}
    (he : encodeWay (wayAt 65) bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes (wayAt 65).rowId (wayAt 65).wayId (wayAt 65).need enc.length := by
  dsimp only [wayAt, sw5] at *
  simp only [Nat.reduceDiv, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte] at *
  rcases leg_one_complete bnd enc pre suf rfl (by decide) (by unfold digitOkLeg; decide) (by unfold opOkLeg; decide) he with
    ⟨rx, rb, lowByte, tail, hi, hreg_ok, hrv_lt, hrx_lt, hrb_lt, hmk_ok, henc,
     ⟨hu_op, hu_mp, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, hu_pp⟩, hdec, hblen, gpos, g_imm, hrem⟩
  dsimp only at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, show ¬((0 : Nat) = 102) by decide, show ¬((0 : Nat) ≠ 0) by decide,
             show ¬((1 : Nat) = 0) by decide, show ¬((1 : Nat) = 2 ∨ (1 : Nat) = 3) by decide] at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  subst henc
  have himm_len := immOk_len hi; dsimp only at himm_len
  rcases hmk_ok with ⟨hrm_ok, hrm16, hsm_ok, hrx_eq, hrb_eq, hlb_eq, htl⟩
  subst hrx_eq; subst hrb_eq
  simp only [show (Byte8Kind.rm == Byte8Kind.reg) = false from rfl, show (Byte8Kind.rm == Byte8Kind.rm) = true from rfl,
             Bool.false_and, Bool.true_and, Bool.false_or] at hlb_eq
  subst hlb_eq
  have hmrm := mrm_rm_eq htl (by omega) (by omega)
  subst htl
  have gp0 := gpos (by simp)
  simp only [List.length_cons, List.length_nil] at hrem
  rw [hdec]
  unfold decLegM1P0; dsimp only
  simp only [hblen, gp0, hu_op, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, hmrm.1, hmrm.2.2, ↓reduceIte]
  have hhr := hasRex_byte8_rm (rr := bnd.reg / 8 % 2) (rm := bnd.rm) (by omega) (by omega)
  dsimp only at hhr
  skip_if_f; skip_if_f
  by_cases hcond : bnd.reg / 8 % 2 ≠ 0 ∨ bnd.rm / 8 % 2 ≠ 0 ∨ bnd.rm % 8 ≥ 4
  · rw [iteT hcond, hhr.1 hcond, iteT rfl]; congr 1; rw [himm_len]; simp
  · rw [iteF hcond, hhr.2 hcond, iteT rfl]; congr 1; rw [himm_len]; simp

private theorem leg_m1p0_nomod1 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 78, wayAt 80, wayAt 82])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> finish_leg_m1p0_nomod bnd enc pre suf he

private theorem leg_m1p0_nomod2 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 84, wayAt 86, wayAt 88])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> finish_leg_m1p0_nomod bnd enc pre suf he

private theorem leg_m1p0_rm1 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 10, wayAt 42, wayAt 43, wayAt 44])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> finish_leg_m1p0_rm bnd enc pre suf he

private theorem leg_m1p0_rm2 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 45, wayAt 46, wayAt 47, wayAt 118, wayAt 143])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> finish_leg_m1p0_rm bnd enc pre suf he

private theorem leg_m1p0_64 {bnd : InstBind} {enc pre suf : List Nat}
    (he : encodeWay (wayAt 64) bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes (wayAt 64).rowId (wayAt 64).wayId (wayAt 64).need enc.length := by
  dsimp only [wayAt, sw5] at *
  simp only [Nat.reduceDiv, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte] at *
  rcases leg_one_complete bnd enc pre suf rfl (by decide) (by unfold digitOkLeg; decide) (by unfold opOkLeg; decide) he with
    ⟨rx, rb, lowByte, tail, hi, hreg_ok, hrv_lt, hrx_lt, hrb_lt, hmk_ok, henc,
     ⟨hu_op, hu_mp, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, hu_pp⟩, hdec, hblen, gpos, g_imm, hrem⟩
  dsimp only at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, show ¬((0 : Nat) = 102) by decide, show ¬((0 : Nat) ≠ 0) by decide,
             show ¬((1 : Nat) = 0) by decide, show ¬((1 : Nat) = 2 ∨ (1 : Nat) = 3) by decide] at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  subst henc
  have himm_len := immOk_len hi; dsimp only at himm_len
  rcases hmk_ok with ⟨hmt, hrx_eq, htl_len, hlb_eq⟩
  subst hrx_eq
  simp only [show (Byte8Kind.none == Byte8Kind.reg) = false from rfl, Bool.false_and] at hlb_eq
  subst hlb_eq
  have hmd := encodeMemTail_md_lt (by omega) hmt
  have hmd_lt := hmd.2.2.2.1
  have gp0 := gpos htl_len
  rw [hdec]
  unfold decLegM1P0; dsimp only
  simp only [hblen, gp0, hu_op, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, ↓reduceIte]
  skip_if_f; skip_if_f; skip_if_f; skip_if_f
  drop_hasRex_norm
  rw [leg_mem_parse_0 hmt (by omega)]
  apply ite_eq_left_eq
  case h => omega
  congr 1; rw [himm_len]; simp; omega

private theorem leg_m1p0_mem1 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 105, wayAt 106, wayAt 107])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> finish_leg_m1p0_mem bnd enc pre suf he

private theorem leg_m1p0_mem2 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 108, wayAt 111, wayAt 116])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> finish_leg_m1p0_mem bnd enc pre suf he

theorem leg_m1p0_complete {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 10, wayAt 42, wayAt 43, wayAt 44, wayAt 45, wayAt 46, wayAt 47,
               wayAt 64, wayAt 65, wayAt 78, wayAt 80, wayAt 82, wayAt 84, wayAt 86,
               wayAt 88, wayAt 105, wayAt 106, wayAt 107, wayAt 108, wayAt 111,
               wayAt 116, wayAt 118, wayAt 143])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact leg_m1p0_rm1 (by simp [h]) he
  · exact leg_m1p0_rm1 (by simp [h]) he
  · exact leg_m1p0_rm1 (by simp [h]) he
  · exact leg_m1p0_rm1 (by simp [h]) he
  · exact leg_m1p0_rm2 (by simp [h]) he
  · exact leg_m1p0_rm2 (by simp [h]) he
  · exact leg_m1p0_rm2 (by simp [h]) he
  · subst h; exact leg_m1p0_64 he
  · subst h; exact leg_m1p0_65 he
  · exact leg_m1p0_nomod1 (by simp [h]) he
  · exact leg_m1p0_nomod1 (by simp [h]) he
  · exact leg_m1p0_nomod1 (by simp [h]) he
  · exact leg_m1p0_nomod2 (by simp [h]) he
  · exact leg_m1p0_nomod2 (by simp [h]) he
  · exact leg_m1p0_nomod2 (by simp [h]) he
  · exact leg_m1p0_mem1 (by simp [h]) he
  · exact leg_m1p0_mem1 (by simp [h]) he
  · exact leg_m1p0_mem1 (by simp [h]) he
  · exact leg_m1p0_mem2 (by simp [h]) he
  · exact leg_m1p0_mem2 (by simp [h]) he
  · exact leg_m1p0_mem2 (by simp [h]) he
  · exact leg_m1p0_rm2 (by simp [h]) he
  · exact leg_m1p0_rm2 (by simp [h]) he

/-! ## All 13 `decLegM1P66` ways complete -/

local macro "finish_leg_m1p66" bnd:ident enc:ident pre:ident suf:ident he:ident : tactic => `(tactic| (
  dsimp only [wayAt, sw9, sw10, sw11, sw12] at *
  simp only [Nat.reduceDiv, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte] at *
  rcases leg_one_complete $bnd $enc $pre $suf rfl (by decide) (by unfold digitOkLeg; decide) (by unfold opOkLeg; decide) $he with
    ⟨rx, rb, lowByte, tail, hi, hreg_ok, hrv_lt, hrx_lt, hrb_lt, hmk_ok, henc,
     ⟨hu_op, hu_mp, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, hu_pp⟩, hdec, hblen, gpos, g_imm, hrem⟩
  dsimp only at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, show ((102 : Nat) = 102) from rfl, show ¬((0 : Nat) ≠ 0) by decide,
             show ¬((1 : Nat) = 0) by decide, show ¬((1 : Nat) = 2 ∨ (1 : Nat) = 3) by decide, show ¬((1 : Nat) = 0) by decide] at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  subst henc
  have himm_len := immOk_len hi; dsimp only at himm_len
  (try (have hreg_b := regLimOk_bounds hreg_ok; dsimp only at hreg_b))
  first
  | (rcases hmk_ok with ⟨hrm_ok, hrm16, hsm_ok, hrx_eq, hrb_eq, hlb_eq, htl⟩
     subst hrx_eq; subst hrb_eq
     (try simp only [show (Byte8Kind.none == Byte8Kind.rm) = false from rfl, show (Byte8Kind.none == Byte8Kind.reg) = false from rfl, Bool.false_and, Bool.or_false, Bool.false_or] at hlb_eq)
     subst hlb_eq
     have hmrm := mrm_rm_eq htl (by omega) (by omega)
     subst htl
     have gp0 := gpos (by simp)
     simp only [List.length_cons, List.length_nil] at hrem
     rw [hdec]
     unfold decLegM1P66; dsimp only
     simp only [hblen, gp0, hu_op, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, hmrm.1, hmrm.2.1]
     skip_if_f
     drop_hasRex_norm
     clear hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hi gpos g_imm gp0 hmrm
     step_ite
     (try simp only [List.length_append, List.length_cons, List.length_nil])
     solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega)))
  | (rcases hmk_ok with ⟨hmt, hrx_eq, htl_len, hlb_eq⟩
     subst hrx_eq
     (try simp only [show (Byte8Kind.none == Byte8Kind.reg) = false from rfl, Bool.false_and, Bool.or_false, Bool.false_or] at hlb_eq)
     subst hlb_eq
     have hmd := encodeMemTail_md_lt (by omega) hmt
     have gp0 := gpos htl_len
     rw [hdec]
     unfold decLegM1P66; dsimp only
     simp only [hblen, gp0, hu_op, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, ↓reduceIte]
     skip_if_f
     drop_hasRex_norm
     rw [iteF (by decide), leg_mem_parse_0 hmt (by omega), iteT (by omega)]
     congr 1; rw [himm_len]; simp; omega)))

private theorem leg_m1p66_1 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 114, wayAt 119, wayAt 123, wayAt 125])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> finish_leg_m1p66 bnd enc pre suf he

private theorem leg_m1p66_2 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 127, wayAt 131, wayAt 133, wayAt 135])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> finish_leg_m1p66 bnd enc pre suf he

private theorem leg_m1p66_3a {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 137, wayAt 141, wayAt 145])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> finish_leg_m1p66 bnd enc pre suf he

private theorem leg_m1p66_3b {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 147, wayAt 149])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> finish_leg_m1p66 bnd enc pre suf he

theorem leg_m1p66_complete {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 114, wayAt 119, wayAt 123, wayAt 125, wayAt 127, wayAt 131, wayAt 133,
               wayAt 135, wayAt 137, wayAt 141, wayAt 145, wayAt 147, wayAt 149])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals solve
    | (apply leg_m1p66_1 _ he; simp [h])
    | (apply leg_m1p66_2 _ he; simp [h])
    | (apply leg_m1p66_3a _ he; simp [h])
    | (apply leg_m1p66_3b _ he; simp [h])

/-! ## All 5 `decLegM23` ways complete -/

local macro "finish_leg_m23" bnd:ident enc:ident pre:ident suf:ident he:ident : tactic => `(tactic| (
  dsimp only [wayAt, sw11, sw12, sw13] at *
  simp only [Nat.reduceDiv, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte] at *
  rcases leg_one_complete $bnd $enc $pre $suf rfl (by decide) (by unfold digitOkLeg; decide) (by unfold opOkLeg; decide) $he with
    ⟨rx, rb, lowByte, tail, hi, hreg_ok, hrv_lt, hrx_lt, hrb_lt, hmk_ok, henc,
     ⟨hu_op, hu_mp, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, hu_pp⟩, hdec, hblen, gpos, g_imm, hrem⟩
  dsimp only at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, show ¬((0 : Nat) = 102) by decide, show ((102 : Nat) = 102) from rfl] at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  subst henc
  have himm_len := immOk_len hi; dsimp only at himm_len
  rcases hmk_ok with ⟨hrm_ok, hrm16, hsm_ok, hrx_eq, hrb_eq, hlb_eq, htl⟩
  subst hrx_eq; subst hrb_eq
  (try simp only [show (Byte8Kind.none == Byte8Kind.rm) = false from rfl, show (Byte8Kind.none == Byte8Kind.reg) = false from rfl, Bool.false_and, Bool.or_false, Bool.false_or] at hlb_eq)
  subst hlb_eq
  have hmrm := mrm_rm_eq htl (by omega) (by omega)
  subst htl
  have gp0 := gpos (by simp)
  simp only [List.length_cons, List.length_nil] at hrem
  rw [hdec]
  (try (apply ite_eq_right_eq (by decide)))
  (try (apply ite_eq_right_eq (by decide)))
  (try (apply ite_eq_left_eq (by decide)))
  unfold decLegM23; dsimp only
  simp only [hblen, gp0, hu_op, hu_mp, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, hu_pp, hmrm.1]
  drop_hasRex_norm
  clear hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hi gpos g_imm gp0 hmrm
  step_ite
  (try simp only [List.length_append, List.length_cons, List.length_nil])
  solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega))))

theorem leg_m23_complete {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 139, wayAt 152, wayAt 156, wayAt 157, wayAt 158])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> finish_leg_m23 bnd enc pre suf he

/-! ## Top-level universal completeness across ALL 184 ways in `specWays` -/

private theorem wayAt_complete (k : Nat) (hk : k < 184) {bnd : InstBind} {enc pre suf : List Nat}
    (he : encodeWay (wayAt k) bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes (wayAt k).rowId (wayAt k).wayId (wayAt k).need enc.length := by
  by_cases h1 : k ∈ [73, 74, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104]
  · exact lit_complete_way (by simpa using List.mem_map_of_mem (f := wayAt) h1) he
  by_cases h2 : k ∈ [129, 130, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183]
  · exact evex_complete_way (by simpa using List.mem_map_of_mem (f := wayAt) h2) he
  by_cases h3 : k ∈ [109, 110, 112, 113, 115, 117, 120, 121, 122, 124, 126, 128, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150, 151, 153, 154, 155, 159]
  · exact vex_complete_way (by simpa using List.mem_map_of_mem (f := wayAt) h3) he
  by_cases h4 : k ∈ [3, 8, 14, 19, 25, 34, 39, 52, 58, 66, 70, 71, 72, 75, 76, 77, 79, 81, 83, 85, 87]
  · exact leg_nomod_complete (by simpa using List.mem_map_of_mem (f := wayAt) h4) he
  by_cases h5 : k ∈ [0, 1, 2, 5, 6, 7, 11, 12, 13, 16, 17, 18, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 36, 37, 38]
  · exact leg_w1reg_complete (by simpa using List.mem_map_of_mem (f := wayAt) h5) he
  by_cases h6 : k ∈ [4, 9, 15, 20, 35, 40, 41, 48, 49, 50]
  · exact leg_w1mem_complete (by simpa using List.mem_map_of_mem (f := wayAt) h6) he
  by_cases h7 : k ∈ [51, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 67, 68, 69]
  · exact leg_w0m0_complete (by simpa using List.mem_map_of_mem (f := wayAt) h7) he
  by_cases h8 : k ∈ [10, 42, 43, 44, 45, 46, 47, 64, 65, 78, 80, 82, 84, 86, 88, 105, 106, 107, 108, 111, 116, 118, 143]
  · exact leg_m1p0_complete (by simpa using List.mem_map_of_mem (f := wayAt) h8) he
  by_cases h9 : k ∈ [114, 119, 123, 125, 127, 131, 133, 135, 137, 141, 145, 147, 149]
  · exact leg_m1p66_complete (by simpa using List.mem_map_of_mem (f := wayAt) h9) he
  by_cases h10 : k ∈ [139, 152, 156, 157, 158]
  · exact leg_m23_complete (by simpa using List.mem_map_of_mem (f := wayAt) h10) he
  exfalso
  have hcov : (List.range 184).all (fun j =>
      [73, 74, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104].contains j ||
      [129, 130, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183].contains j ||
      [109, 110, 112, 113, 115, 117, 120, 121, 122, 124, 126, 128, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150, 151, 153, 154, 155, 159].contains j ||
      [3, 8, 14, 19, 25, 34, 39, 52, 58, 66, 70, 71, 72, 75, 76, 77, 79, 81, 83, 85, 87].contains j ||
      [0, 1, 2, 5, 6, 7, 11, 12, 13, 16, 17, 18, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 36, 37, 38].contains j ||
      [4, 9, 15, 20, 35, 40, 41, 48, 49, 50].contains j ||
      [51, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 67, 68, 69].contains j ||
      [10, 42, 43, 44, 45, 46, 47, 64, 65, 78, 80, 82, 84, 86, 88, 105, 106, 107, 108, 111, 116, 118, 143].contains j ||
      [114, 119, 123, 125, 127, 131, 133, 135, 137, 141, 145, 147, 149].contains j ||
      [139, 152, 156, 157, 158].contains j) = true := by decide
  have hk_cov := List.all_eq_true.mp hcov k (List.mem_range.mpr hk)
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hk_cov
  rcases hk_cov with (((((((((a | a) | a) | a) | a) | a) | a) | a) | a) | a) <;> contradiction

private theorem mem_specWays_exists_wayAt {w : TabWay} (hw : w ∈ specWays) :
    ∃ k < 184, w = wayAt k := by
  unfold specWays at hw
  simp only [List.mem_append, or_assoc] at hw
  have hget_chunk : ∀ (l : List TabWay) (c : Nat),
      l = [wayAt (c * 12), wayAt (c * 12 + 1), wayAt (c * 12 + 2), wayAt (c * 12 + 3),
           wayAt (c * 12 + 4), wayAt (c * 12 + 5), wayAt (c * 12 + 6), wayAt (c * 12 + 7),
           wayAt (c * 12 + 8), wayAt (c * 12 + 9), wayAt (c * 12 + 10), wayAt (c * 12 + 11)] →
      c ≤ 14 → w ∈ l → ∃ k < 184, w = wayAt k := by
    intro l c hl hc hwl
    rw [hl] at hwl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwl
    rcases hwl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨c * 12, by omega, rfl⟩ | exact ⟨c * 12 + 1, by omega, rfl⟩
      | exact ⟨c * 12 + 2, by omega, rfl⟩ | exact ⟨c * 12 + 3, by omega, rfl⟩
      | exact ⟨c * 12 + 4, by omega, rfl⟩ | exact ⟨c * 12 + 5, by omega, rfl⟩
      | exact ⟨c * 12 + 6, by omega, rfl⟩ | exact ⟨c * 12 + 7, by omega, rfl⟩
      | exact ⟨c * 12 + 8, by omega, rfl⟩ | exact ⟨c * 12 + 9, by omega, rfl⟩
      | exact ⟨c * 12 + 10, by omega, rfl⟩ | exact ⟨c * 12 + 11, by omega, rfl⟩
  rcases hw with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact hget_chunk sw0 0 rfl (by decide) h
  · exact hget_chunk sw1 1 rfl (by decide) h
  · exact hget_chunk sw2 2 rfl (by decide) h
  · exact hget_chunk sw3 3 rfl (by decide) h
  · exact hget_chunk sw4 4 rfl (by decide) h
  · exact hget_chunk sw5 5 rfl (by decide) h
  · exact hget_chunk sw6 6 rfl (by decide) h
  · exact hget_chunk sw7 7 rfl (by decide) h
  · exact hget_chunk sw8 8 rfl (by decide) h
  · exact hget_chunk sw9 9 rfl (by decide) h
  · exact hget_chunk sw10 10 rfl (by decide) h
  · exact hget_chunk sw11 11 rfl (by decide) h
  · exact hget_chunk sw12 12 rfl (by decide) h
  · exact hget_chunk sw13 13 rfl (by decide) h
  · exact hget_chunk sw14 14 rfl (by decide) h
  · have h15 : sw15 = [wayAt 180, wayAt 181, wayAt 182, wayAt 183] := rfl
    rw [h15] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨180, by decide, rfl⟩
    · exact ⟨181, by decide, rfl⟩
    · exact ⟨182, by decide, rfl⟩
    · exact ⟨183, by decide, rfl⟩

/-- Universal completeness of `decOne` across ALL 184 ways of `specWays`! -/
theorem decOne_complete {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ specWays) (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  rcases mem_specWays_exists_wayAt hw with ⟨k, hk, rfl⟩
  exact wayAt_complete k hk he

end X86Tab
