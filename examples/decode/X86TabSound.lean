import X86TabCore

/-!
Universal soundness of `X86Tab.decOne`:
For EVERY byte list `b` (`∀ x ∈ b, x < 256`) and EVERY `at_ ≤ b.length`,
if `decOne b at_ = r` with `r ≠ 0`, then there exist `w ∈ specWays`, `bnd`, `enc` such that
`r = packRes w.rowId w.wayId w.need enc.length`, `1 ≤ enc.length ≤ 15`,
`at_ + enc.length ≤ b.length`, `encodeWay w bnd = some enc`, and `(b.drop at_).take enc.length = enc`.
-/

namespace X86Tab

def MatchesWay (ways : List TabWay) (b : List Nat) (at_ r : Nat) : Prop :=
  ∃ w ∈ ways, ∃ bnd enc,
    r = packRes w.rowId w.wayId w.need enc.length ∧
    1 ≤ enc.length ∧ enc.length ≤ 15 ∧ at_ + enc.length ≤ b.length ∧
    encodeWay w bnd = some enc ∧
    (b.drop at_).take enc.length = enc

theorem wayMem (k : Nat) (h : k < specWays.length) : specWays[k] ∈ specWays :=
  List.getElem_mem h

theorem immOk_none (b : List Nat) (p : Nat) : immOk .none ((b.drop p).take 0) = true := rfl

theorem immOk_imm1 {b : List Nat} (hb : ∀ x ∈ b, x < 256) {p : Nat} (hp : p + 1 ≤ b.length) :
    immOk .imm1 ((b.drop p).take 1) = true := by
  have hv := bytesValid_take_drop hb p 1
  have hl : ((b.drop p).take 1).length = 1 := length_take_drop hp
  simp [immOk, hv, hl]

theorem immOk_imm4 {b : List Nat} (hb : ∀ x ∈ b, x < 256) {p : Nat} (hp : p + 4 ≤ b.length) :
    immOk .imm4 ((b.drop p).take 4) = true := by
  have hv := bytesValid_take_drop hb p 4
  have hl : ((b.drop p).take 4).length = 4 := length_take_drop hp
  simp [immOk, hv, hl]

theorem immOk_imm8 {b : List Nat} (hb : ∀ x ∈ b, x < 256) {p : Nat} (hp : p + 8 ≤ b.length) :
    immOk .imm8 ((b.drop p).take 8) = true := by
  have hv := bytesValid_take_drop hb p 8
  have hl : ((b.drop p).take 8).length = 8 := length_take_drop hp
  simp [immOk, hv, hl]

theorem immOk_below32 {b : List Nat} (hb : ∀ x ∈ b, x < 256) {p : Nat} (hp : p + 1 ≤ b.length)
    (hlt : b.getD p 0 < 32) : immOk .below32 ((b.drop p).take 1) = true := by
  have hv := bytesValid_take_drop hb p 1
  rw [take_drop_one (by omega)] at hv ⊢
  unfold immOk; rw [hv]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  exact hlt

theorem immOk_below64 {b : List Nat} (hb : ∀ x ∈ b, x < 256) {p : Nat} (hp : p + 1 ≤ b.length)
    (hlt : b.getD p 0 < 64) : immOk .below64 ((b.drop p).take 1) = true := by
  have hv := bytesValid_take_drop hb p 1
  rw [take_drop_one (by omega)] at hv ⊢
  unfold immOk; rw [hv]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  exact hlt

theorem immOk_fix {b : List Nat} (hb : ∀ x ∈ b, x < 256) {p k : Nat} (hp : p + 1 ≤ b.length)
    (heq : b.getD p 0 = k) : immOk (.fix k) ((b.drop p).take 1) = true := by
  have hv := bytesValid_take_drop hb p 1
  rw [take_drop_one (by omega)] at hv ⊢
  unfold immOk; rw [hv]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
  exact heq

/-! ## Generic witness constructors (one per encoding family) -/

theorem mk_lit {b : List Nat} {at_ : Nat} {w : TabWay}
    (hw : w ∈ specWays) (hk : w.kind = .lit) (hnd : w.need = 0)
    (hlen1 : 1 ≤ w.lit.length) (hlen15 : w.lit.length ≤ 15) (hbnd : at_ + w.lit.length ≤ b.length)
    (heq : (b.drop at_).take w.lit.length = w.lit) :
    MatchesWay specWays b at_ (packRes w.rowId w.wayId 0 w.lit.length) := by
  refine ⟨w, hw, {}, w.lit, by rw [hnd], hlen1, hlen15, hbnd, ?_, heq⟩
  unfold encodeWay; rw [hk]; simp

private theorem evex_head_eq {p0 p1 p2 wbit lbit pp mp : Nat}
    (hp0 : p0 < 256) (_hp1 : p1 < 256) (_hp2 : p2 < 256)
    (h0_3 : (p0 / 8) % 2 = 0) (h1_2 : (p1 / 4) % 2 = 1) (h2_7 : p2 / 128 = 0) (h2_4 : (p2 / 16) % 2 = 0)
    (hmp : p0 % 8 = mp) (hw : p1 / 128 = wbit) (hpp : p1 % 4 = pp) (hl : (p2 / 32) % 4 = lbit) :
    let rr := 1 - p0 / 128
    let rx := 1 - (p0 / 64) % 2
    let rb := 1 - (p0 / 32) % 2
    let r2 := 1 - (p0 / 16) % 2
    let v := (15 - (p1 / 8) % 16) + (1 - (p2 / 8) % 2) * 16
    let k := p2 % 8
    (1 - rr) * 128 + (1 - rx) * 64 + (1 - rb) * 32 + (1 - r2) * 16 + mp = p0 ∧
    wbit * 128 + (15 - v % 16) * 8 + 4 + pp = p1 ∧
    lbit * 32 + (1 - v / 16) * 8 + k = p2 := by
  dsimp only
  exact ⟨by omega, by omega, by omega⟩

theorem mk_evex_mem {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ mode tl : Nat} {w : TabWay}
    (hw : w ∈ specWays) (hk : w.kind = .evex) (hnd : w.need = 4) (hplus : w.plus = false)
    (hdig : w.digit = none) (hrl : w.regLim = .vec32) (hhk : w.hasK = false)
    (himm : w.imm = .none) (hb8 : w.byte8 = .none) (hmk : w.modKind = if modeHasIdx mode then .memIdx else .mem)
    (hsc : w.scale8 = modeScale mode) (hm : mode < 5)
    (hrem : at_ + 6 ≤ b.length) (hb0 : b.getD at_ 0 = 98)
    (h0_3 : (b.getD (at_ + 1) 0 / 8) % 2 = 0) (h1_2 : (b.getD (at_ + 2) 0 / 4) % 2 = 1)
    (h2_7 : b.getD (at_ + 3) 0 / 128 = 0) (h2_4 : (b.getD (at_ + 3) 0 / 16) % 2 = 0)
    (hmp : b.getD (at_ + 1) 0 % 8 = w.map) (hwbit : b.getD (at_ + 2) 0 / 128 = w.wbit)
    (hpp : b.getD (at_ + 2) 0 % 4 = w.pp) (hl : (b.getD (at_ + 3) 0 / 32) % 4 = w.lbit)
    (hk0 : b.getD (at_ + 3) 0 % 8 = 0)
    (hv0 : w.hasV = false → (15 - (b.getD (at_ + 2) 0 / 8) % 16) + (1 - (b.getD (at_ + 3) 0 / 8) % 2) * 16 = 0)
    (hop : b.getD (at_ + 4) 0 = w.op)
    (hpm : parseMem b (at_ + 5) (b.getD (at_ + 5) 0) (1 - (b.getD (at_ + 1) 0 / 64) % 2) mode = tl)
    (hne : tl ≠ 0) :
    MatchesWay specWays b at_ (packRes w.rowId w.wayId 4 (5 + tl)) := by
  have hp0 := byte_lt_of_all hb (i := at_ + 1) (by omega)
  have hp1 := byte_lt_of_all hb (i := at_ + 2) (by omega)
  have hp2 := byte_lt_of_all hb (i := at_ + 3) (by omega)
  have hmrm := byte_lt_of_all hb (i := at_ + 5) (by omega)
  let rr := 1 - b.getD (at_ + 1) 0 / 128
  let rx := 1 - (b.getD (at_ + 1) 0 / 64) % 2
  let rb := 1 - (b.getD (at_ + 1) 0 / 32) % 2
  let r2 := 1 - (b.getD (at_ + 1) 0 / 16) % 2
  let v := (15 - (b.getD (at_ + 2) 0 / 8) % 16) + (1 - (b.getD (at_ + 3) 0 / 8) % 2) * 16
  obtain ⟨htl1, htl6, hlen, base, disp, idx, hemt⟩ :=
    parseMem_sound hb (pos := at_ + 5) (rx := rx) (rb := rb) (mode := mode) (by omega) (by omega) (by omega) hm hpm hne
  let regVal := (b.getD (at_ + 5) 0 / 8) % 8 + rr * 8 + r2 * 16
  let bnd : InstBind := { reg := regVal, base := base, idx := idx, disp := disp, v := v }
  let enc := (b.drop at_).take (5 + tl)
  have henc_len : enc.length = 5 + tl := length_take_drop (by omega)
  refine ⟨w, hw, bnd, enc, by rw [hnd, henc_len], by omega, by omega, by omega, ?_, by rw [henc_len]⟩
  have hhd := evex_head_eq hp0 hp1 hp2 h0_3 h1_2 h2_7 h2_4 hmp hwbit hpp hl
  have h5 : (b.drop at_).take (5 + tl) = [98, b.getD (at_ + 1) 0, b.getD (at_ + 2) 0, b.getD (at_ + 3) 0, w.op] ++ (b.drop (at_ + 5)).take tl := by
    rw [take_drop_add, take_drop_five (by omega), hb0, hop]
  have hv_ok : (w.hasV && decide (v ≥ 32)) = false ∧ (!w.hasV && v != 0) = false := by
    cases hv : w.hasV with
    | true => exact ⟨by simp [v]; omega, rfl⟩
    | false => have := hv0 hv; exact ⟨rfl, by simp [v, this]⟩
  have hp2_eq := hhd.2.2; rw [hk0] at hp2_eq
  unfold encodeWay
  rw [hk, hplus, hdig, hrl, hhk, himm, hb8, hmk, hsc]
  dsimp only [bnd]
  simp only [immOk, bytesValid, List.all_nil, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    List.isEmpty_nil, beq_self_eq_true, hv_ok.1, hv_ok.2, Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.or_self, Bool.false_or, Bool.or_false, decide_true, bne_self_eq_false, regLimOk, decide_eq_true_eq,
    show (PrefixKind.evex == PrefixKind.evex) = true from rfl,
    show (Byte8Kind.none == Byte8Kind.reg) = false from rfl,
    show regVal < 32 by omega, show (regVal / 8) % 2 = rr by omega,
    show regVal / 16 = r2 by omega, show regVal % 8 = (b.getD (at_ + 5) 0 / 8) % 8 by omega]
  cases hhi : modeHasIdx mode <;> simp only [hhi, Bool.false_eq_true, ↓reduceIte] at hemt ⊢
  · rw [hemt]; dsimp only [rr, rx, rb, r2, v]; rw [hhd.1, hhd.2.1, hp2_eq]; simp [enc, h5]
  · rw [hemt]; dsimp only [rr, rx, rb, r2, v]; rw [hhd.1, hhd.2.1, hp2_eq]; simp [enc, h5]

theorem mk_evex_rip {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ : Nat} {w : TabWay}
    (hw : w ∈ specWays) (hk : w.kind = .evex) (hnd : w.need = 4) (hplus : w.plus = false)
    (hdig : w.digit = none) (hrl : w.regLim = .vec32) (hhk : w.hasK = false)
    (himm : w.imm = .none) (hb8 : w.byte8 = .none) (hmk : w.modKind = .rip)
    (hrem : at_ + 10 ≤ b.length) (hb0 : b.getD at_ 0 = 98)
    (h0_3 : (b.getD (at_ + 1) 0 / 8) % 2 = 0) (h1_2 : (b.getD (at_ + 2) 0 / 4) % 2 = 1)
    (h2_7 : b.getD (at_ + 3) 0 / 128 = 0) (h2_4 : (b.getD (at_ + 3) 0 / 16) % 2 = 0)
    (hmp : b.getD (at_ + 1) 0 % 8 = w.map) (hwbit : b.getD (at_ + 2) 0 / 128 = w.wbit)
    (hpp : b.getD (at_ + 2) 0 % 4 = w.pp) (hl : (b.getD (at_ + 3) 0 / 32) % 4 = w.lbit)
    (hk0 : b.getD (at_ + 3) 0 % 8 = 0)
    (hrx0 : 1 - (b.getD (at_ + 1) 0 / 64) % 2 = 0) (hrb0 : 1 - (b.getD (at_ + 1) 0 / 32) % 2 = 0)
    (hv0 : w.hasV = false → (15 - (b.getD (at_ + 2) 0 / 8) % 16) + (1 - (b.getD (at_ + 3) 0 / 8) % 2) * 16 = 0)
    (hop : b.getD (at_ + 4) 0 = w.op)
    (hmd0 : b.getD (at_ + 5) 0 / 64 = 0) (hlow5 : b.getD (at_ + 5) 0 % 8 = 5) :
    MatchesWay specWays b at_ (packRes w.rowId w.wayId 4 10) := by
  have hp0 := byte_lt_of_all hb (i := at_ + 1) (by omega)
  have hp1 := byte_lt_of_all hb (i := at_ + 2) (by omega)
  have hp2 := byte_lt_of_all hb (i := at_ + 3) (by omega)
  have hmrm := byte_lt_of_all hb (i := at_ + 5) (by omega)
  let rr := 1 - b.getD (at_ + 1) 0 / 128
  let r2 := 1 - (b.getD (at_ + 1) 0 / 16) % 2
  let v := (15 - (b.getD (at_ + 2) 0 / 8) % 16) + (1 - (b.getD (at_ + 3) 0 / 8) % 2) * 16
  let regVal := (b.getD (at_ + 5) 0 / 8) % 8 + rr * 8 + r2 * 16
  let ripB := (b.drop (at_ + 6)).take 4
  let bnd : InstBind := { reg := regVal, v := v, ripBytes := ripB }
  let enc := (b.drop at_).take 10
  have henc_len : enc.length = 10 := length_take_drop (by omega)
  refine ⟨w, hw, bnd, enc, by rw [hnd, henc_len], by omega, by omega, by omega, ?_, by rw [henc_len]⟩
  have hhd := evex_head_eq hp0 hp1 hp2 h0_3 h1_2 h2_7 h2_4 hmp hwbit hpp hl
  have hriplen : ripB.length = 4 := length_take_drop (by omega)
  have hripv : bytesValid ripB = true := bytesValid_take_drop hb _ _
  have hv_ok : (w.hasV && decide (v ≥ 32)) = false ∧ (!w.hasV && v != 0) = false := by
    cases hv : w.hasV with
    | true => exact ⟨by simp [v]; omega, rfl⟩
    | false => have := hv0 hv; exact ⟨rfl, by simp [v, this]⟩
  have hmrm_eq : (b.getD (at_ + 5) 0 / 8) % 8 * 8 + 5 = b.getD (at_ + 5) 0 := by omega
  have h10 : enc = [98, b.getD (at_ + 1) 0, b.getD (at_ + 2) 0, b.getD (at_ + 3) 0, w.op, b.getD (at_ + 5) 0] ++ ripB := by
    change (b.drop at_).take (6 + 4) = _
    rw [take_drop_add, take_drop_six (by omega), hb0, hop]
  have hp2_eq := hhd.2.2; rw [hk0] at hp2_eq
  have hp0_eq := hhd.1; rw [hrx0, hrb0] at hp0_eq
  unfold encodeWay
  rw [hk, hplus, hdig, hrl, hhk, himm, hb8, hmk]
  dsimp only [bnd]
  simp only [immOk, show bytesValid [] = true from rfl, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    List.isEmpty_nil, beq_self_eq_true, hv_ok.1, hv_ok.2, Bool.false_and, Bool.and_false, Bool.true_and,
    Bool.or_self, Bool.false_or, Bool.or_false, decide_true, bne_self_eq_false, regLimOk, hriplen, hripv,
    show (PrefixKind.evex == PrefixKind.evex) = true from rfl,
    show (Byte8Kind.none == Byte8Kind.reg) = false from rfl,
    show regVal < 32 by omega, show (regVal / 8) % 2 = rr by omega,
    show regVal / 16 = r2 by omega, show regVal % 8 = (b.getD (at_ + 5) 0 / 8) % 8 by omega]
  dsimp only [rr, r2, v]
  rw [hp0_eq, hhd.2.1, hp2_eq, hmrm_eq]
  simp [h10]

theorem mk_evex_reg {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ immLen : Nat} {w : TabWay}
    (hw : w ∈ specWays) (hk : w.kind = .evex) (hnd : w.need = 4) (hplus : w.plus = false)
    (hb8 : w.byte8 = .none) (hmk : w.modKind = .rm)
    (hrem : at_ + 6 + immLen ≤ b.length) (himl : immLen ≤ 1) (hb0 : b.getD at_ 0 = 98)
    (h0_3 : (b.getD (at_ + 1) 0 / 8) % 2 = 0) (h1_2 : (b.getD (at_ + 2) 0 / 4) % 2 = 1)
    (h2_7 : b.getD (at_ + 3) 0 / 128 = 0) (h2_4 : (b.getD (at_ + 3) 0 / 16) % 2 = 0)
    (hmp : b.getD (at_ + 1) 0 % 8 = w.map) (hwbit : b.getD (at_ + 2) 0 / 128 = w.wbit)
    (hpp : b.getD (at_ + 2) 0 % 4 = w.pp) (hl : (b.getD (at_ + 3) 0 / 32) % 4 = w.lbit)
    (hop : b.getD (at_ + 4) 0 = w.op) (hmd3 : b.getD (at_ + 5) 0 / 64 = 3)
    (hkok : if w.hasK then b.getD (at_ + 3) 0 % 8 ≠ 0 else b.getD (at_ + 3) 0 % 8 = 0)
    (hvok : w.hasV = false → (15 - (b.getD (at_ + 2) 0 / 8) % 16) + (1 - (b.getD (at_ + 3) 0 / 8) % 2) * 16 = 0)
    (hregok : match w.digit with
      | some d => d < 8 ∧ (b.getD (at_ + 5) 0 / 8) % 8 = d ∧ 1 - b.getD (at_ + 1) 0 / 128 = 0 ∧ 1 - (b.getD (at_ + 1) 0 / 16) % 2 = 0
      | none => regLimOk w.regLim ((b.getD (at_ + 5) 0 / 8) % 8 + (1 - b.getD (at_ + 1) 0 / 128) * 8 + (1 - (b.getD (at_ + 1) 0 / 16) % 2) * 16) = true)
    (hrmok : regLimOk w.rmLim (b.getD (at_ + 5) 0 % 8 + (1 - (b.getD (at_ + 1) 0 / 32) % 2) * 8 + (1 - (b.getD (at_ + 1) 0 / 64) % 2) * 16) = true)
    (hsame : match w.same with
      | .none => True
      | .eqV => b.getD (at_ + 5) 0 % 8 + (1 - (b.getD (at_ + 1) 0 / 32) % 2) * 8 + (1 - (b.getD (at_ + 1) 0 / 64) % 2) * 16
                = (15 - (b.getD (at_ + 2) 0 / 8) % 16) + (1 - (b.getD (at_ + 3) 0 / 8) % 2) * 16
      | .neV => b.getD (at_ + 5) 0 % 8 + (1 - (b.getD (at_ + 1) 0 / 32) % 2) * 8 + (1 - (b.getD (at_ + 1) 0 / 64) % 2) * 16
                ≠ (15 - (b.getD (at_ + 2) 0 / 8) % 16) + (1 - (b.getD (at_ + 3) 0 / 8) % 2) * 16
      | _ => False)
    (himmok : immOk w.imm ((b.drop (at_ + 6)).take immLen) = true) :
    MatchesWay specWays b at_ (packRes w.rowId w.wayId 4 (6 + immLen)) := by
  have hp0 := byte_lt_of_all hb (i := at_ + 1) (by omega)
  have hp1 := byte_lt_of_all hb (i := at_ + 2) (by omega)
  have hp2 := byte_lt_of_all hb (i := at_ + 3) (by omega)
  have hmrm := byte_lt_of_all hb (i := at_ + 5) (by omega)
  let rr := 1 - b.getD (at_ + 1) 0 / 128
  let rx := 1 - (b.getD (at_ + 1) 0 / 64) % 2
  let rb := 1 - (b.getD (at_ + 1) 0 / 32) % 2
  let r2 := 1 - (b.getD (at_ + 1) 0 / 16) % 2
  let v := (15 - (b.getD (at_ + 2) 0 / 8) % 16) + (1 - (b.getD (at_ + 3) 0 / 8) % 2) * 16
  let kv := b.getD (at_ + 3) 0 % 8
  let rmVal := b.getD (at_ + 5) 0 % 8 + rb * 8 + rx * 16
  let regBind := match w.digit with | some _ => 0 | none => (b.getD (at_ + 5) 0 / 8) % 8 + rr * 8 + r2 * 16
  let immB := (b.drop (at_ + 6)).take immLen
  let bnd : InstBind := { reg := regBind, rm := rmVal, v := v, k := kv, immBytes := immB }
  let enc := (b.drop at_).take (6 + immLen)
  have henc_len : enc.length = 6 + immLen := length_take_drop (by omega)
  refine ⟨w, hw, bnd, enc, by rw [hnd, henc_len], by omega, by omega, by omega, ?_, by rw [henc_len]⟩
  have hhd := evex_head_eq hp0 hp1 hp2 h0_3 h1_2 h2_7 h2_4 hmp hwbit hpp hl
  have hk_cond : (w.hasK && (kv == 0 || decide (kv ≥ 8))) = false ∧ (!w.hasK && kv != 0) = false := by
    have hkvlt : kv < 8 := Nat.mod_lt _ (by decide)
    cases hhk : w.hasK <;> simp only [hhk, Bool.false_eq_true, ↓reduceIte] at hkok
    · exact ⟨rfl, by simp [kv, hkok]⟩
    · have hne : (kv == 0) = false := beq_false_of_ne hkok
      have hge : decide (kv ≥ 8) = false := decide_eq_false (Nat.not_le.mpr hkvlt)
      exact ⟨by simp [hne, hge], rfl⟩
  have hv_cond : (w.hasV && decide (v ≥ 32)) = false ∧ (!w.hasV && v != 0) = false := by
    cases hv : w.hasV with
    | true => exact ⟨by simp [v]; omega, rfl⟩
    | false => have := hvok hv; exact ⟨rfl, by simp [v, this]⟩
  have hmrm_eq : 192 + (b.getD (at_ + 5) 0 / 8) % 8 * 8 + b.getD (at_ + 5) 0 % 8 = b.getD (at_ + 5) 0 := by omega
  have h6 : enc = [98, b.getD (at_ + 1) 0, b.getD (at_ + 2) 0, b.getD (at_ + 3) 0, w.op, b.getD (at_ + 5) 0] ++ immB := by
    change (b.drop at_).take (6 + immLen) = _
    rw [take_drop_add, take_drop_six (by omega), hb0, hop]
  have himmok' : immOk w.imm immB = true := himmok
  have hrmok' : regLimOk w.rmLim rmVal = true := hrmok
  unfold encodeWay
  rw [hk, hplus, hb8, hmk]
  dsimp only [bnd]
  cases hd : w.digit with
  | none =>
    simp only [hd] at hregok ⊢
    have hrb_eq : regBind = (b.getD (at_ + 5) 0 / 8) % 8 + rr * 8 + r2 * 16 := by simp [regBind, hd, rr, r2]
    have hr1 : regLimOk w.regLim regBind = true := by rw [hrb_eq]; exact hregok
    have hr2 : (regBind / 8) % 2 = rr := by rw [hrb_eq]; dsimp only [rr, r2]; omega
    have hr3 : regBind / 16 = r2 := by rw [hrb_eq]; dsimp only [rr, r2]; omega
    have hr4 : regBind % 8 = (b.getD (at_ + 5) 0 / 8) % 8 := by rw [hrb_eq]; dsimp only [rr, r2]; omega
    cases hs : w.same with
    | none =>
      simp only [hs, himmok', Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hk_cond.1, hk_cond.2, hv_cond.1, hv_cond.2,
        hr1, hr2, hr3, hr4, hrmok', show (PrefixKind.evex == PrefixKind.evex) = true from rfl,
        show (Byte8Kind.none == Byte8Kind.reg) = false from rfl, show (Byte8Kind.none == Byte8Kind.rm) = false from rfl,
        List.isEmpty_nil, beq_self_eq_true, Bool.false_and, Bool.and_false, Bool.or_self, Bool.false_or, Bool.or_false,
        decide_true, bne_self_eq_false, show rmVal / 16 = rx by omega, show (rmVal / 8) % 2 = rb by omega, show rmVal % 8 = b.getD (at_ + 5) 0 % 8 by omega]
      dsimp only [rr, rx, rb, r2, v, kv]; rw [hhd.1, hhd.2.1, hhd.2.2, hmrm_eq]; simp [h6]
    | eqReg => exfalso; simpa [hs] using hsame
    | neReg => exfalso; simpa [hs] using hsame
    | eqV =>
      simp only [hs] at hsame ⊢
      have hsm : (rmVal == v) = true := beq_iff_eq.mpr hsame
      simp only [himmok', Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hk_cond.1, hk_cond.2, hv_cond.1, hv_cond.2,
        hr1, hr2, hr3, hr4, hrmok', hsm, show (PrefixKind.evex == PrefixKind.evex) = true from rfl,
        show (Byte8Kind.none == Byte8Kind.reg) = false from rfl, show (Byte8Kind.none == Byte8Kind.rm) = false from rfl,
        List.isEmpty_nil, beq_self_eq_true, Bool.false_and, Bool.and_false, Bool.or_self, Bool.false_or, Bool.or_false,
        decide_true, bne_self_eq_false, show rmVal / 16 = rx by omega, show (rmVal / 8) % 2 = rb by omega, show rmVal % 8 = b.getD (at_ + 5) 0 % 8 by omega]
      dsimp only [rr, rx, rb, r2, v, kv]; rw [hhd.1, hhd.2.1, hhd.2.2, hmrm_eq]; simp [h6]
    | neV =>
      simp only [hs] at hsame ⊢
      have hsm : (rmVal != v) = true := bne_iff_ne.mpr hsame
      simp only [himmok', Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hk_cond.1, hk_cond.2, hv_cond.1, hv_cond.2,
        hr1, hr2, hr3, hr4, hrmok', hsm, show (PrefixKind.evex == PrefixKind.evex) = true from rfl,
        show (Byte8Kind.none == Byte8Kind.reg) = false from rfl, show (Byte8Kind.none == Byte8Kind.rm) = false from rfl,
        List.isEmpty_nil, beq_self_eq_true, Bool.false_and, Bool.and_false, Bool.or_self, Bool.false_or, Bool.or_false,
        decide_true, bne_self_eq_false, show rmVal / 16 = rx by omega, show (rmVal / 8) % 2 = rb by omega, show rmVal % 8 = b.getD (at_ + 5) 0 % 8 by omega]
      dsimp only [rr, rx, rb, r2, v, kv]; rw [hhd.1, hhd.2.1, hhd.2.2, hmrm_eq]; simp [h6]
  | some d =>
    simp only [hd] at hregok ⊢
    rcases hregok with ⟨hd0, hd1, hd2, hd3⟩
    have hrb0 : regBind = 0 := by simp [regBind, hd]
    have hr2 : (d / 8) % 2 = rr := by dsimp only [rr]; omega
    have hr3 : d / 16 = r2 := by dsimp only [r2]; omega
    have hr4 : d % 8 = (b.getD (at_ + 5) 0 / 8) % 8 := by omega
    cases hs : w.same with
    | none =>
      simp only [hs, himmok', Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hk_cond.1, hk_cond.2, hv_cond.1, hv_cond.2,
        hrb0, hr2, hr3, hr4, hrmok', show (PrefixKind.evex == PrefixKind.evex) = true from rfl,
        show (Byte8Kind.none == Byte8Kind.reg) = false from rfl, show (Byte8Kind.none == Byte8Kind.rm) = false from rfl,
        List.isEmpty_nil, beq_self_eq_true, Bool.false_and, Bool.and_false, Bool.or_self, Bool.false_or, Bool.or_false,
        decide_true, bne_self_eq_false, show rmVal / 16 = rx by omega, show (rmVal / 8) % 2 = rb by omega, show rmVal % 8 = b.getD (at_ + 5) 0 % 8 by omega]
      dsimp only [rr, rx, rb, r2, v, kv]; rw [hhd.1, hhd.2.1, hhd.2.2, hmrm_eq]; simp [h6]
    | eqReg => exfalso; simpa [hs] using hsame
    | neReg => exfalso; simpa [hs] using hsame
    | eqV =>
      simp only [hs] at hsame ⊢
      have hsm : (rmVal == v) = true := beq_iff_eq.mpr hsame
      simp only [himmok', Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hk_cond.1, hk_cond.2, hv_cond.1, hv_cond.2,
        hrb0, hr2, hr3, hr4, hrmok', hsm, show (PrefixKind.evex == PrefixKind.evex) = true from rfl,
        show (Byte8Kind.none == Byte8Kind.reg) = false from rfl, show (Byte8Kind.none == Byte8Kind.rm) = false from rfl,
        List.isEmpty_nil, beq_self_eq_true, Bool.false_and, Bool.and_false, Bool.or_self, Bool.false_or, Bool.or_false,
        decide_true, bne_self_eq_false, show rmVal / 16 = rx by omega, show (rmVal / 8) % 2 = rb by omega, show rmVal % 8 = b.getD (at_ + 5) 0 % 8 by omega]
      dsimp only [rr, rx, rb, r2, v, kv]; rw [hhd.1, hhd.2.1, hhd.2.2, hmrm_eq]; simp [h6]
    | neV =>
      simp only [hs] at hsame ⊢
      have hsm : (rmVal != v) = true := bne_iff_ne.mpr hsame
      simp only [himmok', Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hk_cond.1, hk_cond.2, hv_cond.1, hv_cond.2,
        hrb0, hr2, hr3, hr4, hrmok', hsm, show (PrefixKind.evex == PrefixKind.evex) = true from rfl,
        show (Byte8Kind.none == Byte8Kind.reg) = false from rfl, show (Byte8Kind.none == Byte8Kind.rm) = false from rfl,
        List.isEmpty_nil, beq_self_eq_true, Bool.false_and, Bool.and_false, Bool.or_self, Bool.false_or, Bool.or_false,
        decide_true, bne_self_eq_false, show rmVal / 16 = rx by omega, show (rmVal / 8) % 2 = rb by omega, show rmVal % 8 = b.getD (at_ + 5) 0 % 8 by omega]
      dsimp only [rr, rx, rb, r2, v, kv]; rw [hhd.1, hhd.2.1, hhd.2.2, hmrm_eq]; simp [h6]

/-! ## VEX prefix abstraction & constructors -/

def VexHeadMatch (b : List Nat) (at_ pos vinfo : Nat) : Prop :=
  at_ + 3 ≤ pos ∧ pos ≤ at_ + 4 ∧ pos ≤ b.length ∧
  let op := vinfo % 256
  let mp := (vinfo / 256) % 4
  let pp := (vinfo / 1024) % 4
  let wbit := (vinfo / 4096) % 2
  let rr := (vinfo / 8192) % 2
  let rx := (vinfo / 16384) % 2
  let rb := (vinfo / 32768) % 2
  let v := vinfo / 65536
  v < 16 ∧ mp ≥ 1 ∧ mp ≤ 3 ∧
  (let last := (15 - v) * 8 + pp
   let head :=
     if rx == 0 && rb == 0 && wbit == 0 && mp == 1 then [197, (1 - rr) * 128 + last]
     else [196, (1 - rr) * 128 + (1 - rx) * 64 + (1 - rb) * 32 + mp, wbit * 128 + last]
   (b.drop at_).take (pos - at_) = head ++ [op] ∧ head.length + 1 = pos - at_)

theorem mk_vex_none {b : List Nat} {at_ : Nat} {w : TabWay}
    (hw : w ∈ specWays) (hk : w.kind = .vex) (hnd : w.need = 2) (hplus : w.plus = false)
    (hdig : w.digit = none) (hrl : w.regLim = .none) (hhk : w.hasK = false) (hhv : w.hasV = false)
    (himm : w.imm = .none) (hb8 : w.byte8 = .none) (hmk : w.modKind = .none)
    (hl : w.lbit = 0) (hw0 : w.wbit = 0) (hmp1 : w.map = 1) (hpp0 : w.pp = 0) (hop : w.op = 119)
    (hrem : at_ + 3 ≤ b.length)
    (hb0 : b.getD at_ 0 = 197) (hb1 : b.getD (at_ + 1) 0 = 248) (hb2 : b.getD (at_ + 2) 0 = 119) :
    MatchesWay specWays b at_ (packRes w.rowId w.wayId 2 3) := by
  refine ⟨w, hw, {}, [197, 248, 119], by rw [hnd]; rfl, by decide, by decide, by simpa using hrem, ?_, ?_⟩
  · unfold encodeWay
    rw [hk, hplus, hdig, hrl, hhk, hhv, himm, hb8, hmk, hl, hw0, hmp1, hpp0, hop]; rfl
  · simp only [List.length_cons, List.length_nil]
    rw [take_drop_three hrem, hb0, hb1, hb2]

theorem mk_vex_mem {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ pos vinfo tl : Nat} {w : TabWay}
    (hw : w ∈ specWays) (hk : w.kind = .vex) (hnd : w.need = 2) (hplus : w.plus = false)
    (hdig : w.digit = none) (hrl : w.regLim = .gpr16) (hhk : w.hasK = false) (hhv : w.hasV = false)
    (himm : w.imm = .none) (hb8 : w.byte8 = .none) (hmk : w.modKind = .mem) (hl : w.lbit = 0)
    (hsc : w.scale8 = 1) (hw0 : w.wbit = 0) (hmp1 : w.map = 1)
    (hvh : VexHeadMatch b at_ pos vinfo) (hpos : pos < b.length)
    (hop : vinfo % 256 = w.op) (hmp : (vinfo / 256) % 4 = 1) (hpp : (vinfo / 1024) % 4 = w.pp)
    (hwbit : (vinfo / 4096) % 2 = 0) (hv0 : vinfo / 65536 = 0)
    (hpm : parseMem b pos (b.getD pos 0) ((vinfo / 16384) % 2) 0 = tl) (hne : tl ≠ 0) :
    MatchesWay specWays b at_ (packRes w.rowId w.wayId 2 (pos - at_ + tl)) := by
  rcases hvh with ⟨hp1, hp2, _, _, _, _, hhd_eq, _⟩
  have hmrm := byte_lt_of_all hb hpos
  let rr := (vinfo / 8192) % 2
  let rx := (vinfo / 16384) % 2
  let rb := (vinfo / 32768) % 2
  obtain ⟨htl1, htl6, hlen, base, disp, idx, hemt⟩ :=
    parseMem_sound hb (pos := pos) (rx := rx) (rb := rb) (mode := 0) hpos (by omega) (by omega) (by omega) hpm hne
  let regVal := (b.getD pos 0 / 8) % 8 + rr * 8
  let bnd : InstBind := { reg := regVal, base := base, idx := idx, disp := disp }
  let enc := (b.drop at_).take (pos - at_ + tl)
  have henc_len : enc.length = pos - at_ + tl := length_take_drop (by omega)
  refine ⟨w, hw, bnd, enc, by rw [hnd, henc_len], by rw [henc_len]; omega, by rw [henc_len]; omega, by rw [henc_len]; omega, ?_, by rw [henc_len]⟩
  have hslice : enc = (b.drop at_).take (pos - at_) ++ (b.drop pos).take tl := by
    have h1 : at_ + (pos - at_) = pos := by omega
    simpa [enc, h1] using take_drop_add b at_ (pos - at_) tl
  unfold encodeWay
  rw [hk, hplus, hdig, hrl, hhk, hhv, himm, hb8, hmk, hl, hsc, hw0, hmp1]
  dsimp only [bnd]
  simp only [immOk, bytesValid, List.all_nil, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    List.isEmpty_nil, beq_self_eq_true, Bool.false_and, Bool.and_false, Bool.true_and, Bool.or_self, Bool.false_or, Bool.or_false,
    decide_true, bne_self_eq_false, regLimOk, decide_eq_true_eq,
    show regVal < 16 by omega, show (regVal / 8) % 2 = rr by omega,
    show regVal % 8 = (b.getD pos 0 / 8) % 8 by omega]
  rw [show modeHasIdx 0 = false from rfl, show modeScale 0 = 1 from rfl] at hemt
  rw [hemt]
  dsimp only [rr, rx, rb]
  simp only [Nat.zero_mod, Nat.sub_zero, Nat.zero_mul, Nat.add_zero, List.append_nil]
  rw [hslice, hhd_eq, hop, hmp, hpp, hwbit, hv0]
  simp [List.append_assoc]

theorem mk_vex_rip {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ pos vinfo : Nat} {w : TabWay}
    (hw : w ∈ specWays) (hk : w.kind = .vex) (hnd : w.need = 2) (hplus : w.plus = false)
    (hdig : w.digit = none) (hrl : w.regLim = .gpr16) (hhk : w.hasK = false) (hhv : w.hasV = false)
    (himm : w.imm = .none) (hb8 : w.byte8 = .none) (hmk : w.modKind = .rip) (hl : w.lbit = 0)
    (hw0 : w.wbit = 0) (hmp1 : w.map = 1) (hpp0 : w.pp = 0)
    (hvh : VexHeadMatch b at_ pos vinfo) (hrem : pos + 5 ≤ b.length)
    (hop : vinfo % 256 = w.op) (hmp : (vinfo / 256) % 4 = 1) (hpp : (vinfo / 1024) % 4 = 0)
    (hwbit : (vinfo / 4096) % 2 = 0) (hrx0 : (vinfo / 16384) % 2 = 0) (hrb0 : (vinfo / 32768) % 2 = 0)
    (hv0 : vinfo / 65536 = 0) (hmd0 : b.getD pos 0 / 64 = 0) (hlow5 : b.getD pos 0 % 8 = 5) :
    MatchesWay specWays b at_ (packRes w.rowId w.wayId 2 (pos - at_ + 5)) := by
  rcases hvh with ⟨hp1, hp2, _, _, _, _, hhd_eq, _⟩
  have hmrm := byte_lt_of_all hb (i := pos) (by omega)
  let rr := (vinfo / 8192) % 2
  let regVal := (b.getD pos 0 / 8) % 8 + rr * 8
  let ripB := (b.drop (pos + 1)).take 4
  let bnd : InstBind := { reg := regVal, ripBytes := ripB }
  let enc := (b.drop at_).take (pos - at_ + 5)
  have henc_len : enc.length = pos - at_ + 5 := length_take_drop (by omega)
  refine ⟨w, hw, bnd, enc, by rw [hnd, henc_len], by rw [henc_len]; omega, by rw [henc_len]; omega, by rw [henc_len]; omega, ?_, by rw [henc_len]⟩
  have hriplen : ripB.length = 4 := length_take_drop (by omega)
  have hripv : bytesValid ripB = true := bytesValid_take_drop hb _ _
  have hmrm_eq : (b.getD pos 0 / 8) % 8 * 8 + 5 = b.getD pos 0 := by omega
  have hslice : enc = (b.drop at_).take (pos - at_) ++ [b.getD pos 0] ++ ripB := by
    have h1 : at_ + (pos - at_) = pos := by omega
    have h2 : enc = (b.drop at_).take (pos - at_) ++ (b.drop pos).take (1 + 4) := by
      simpa [enc, h1] using take_drop_add b at_ (pos - at_) 5
    rw [h2, take_drop_add, take_drop_one (by omega), List.append_assoc]
  unfold encodeWay
  rw [hk, hplus, hdig, hrl, hhk, hhv, himm, hb8, hmk, hl, hw0, hmp1, hpp0]
  dsimp only [bnd]
  simp only [immOk, show bytesValid [] = true from rfl, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    List.isEmpty_nil, beq_self_eq_true, Bool.false_and, Bool.and_false, Bool.true_and, Bool.or_self, Bool.false_or, Bool.or_false,
    decide_true, bne_self_eq_false, regLimOk, hriplen, hripv,
    show regVal < 16 by omega, show (regVal / 8) % 2 = rr by omega,
    show regVal % 8 = (b.getD pos 0 / 8) % 8 by omega, Nat.zero_mod, Nat.sub_zero, Nat.zero_mul, Nat.add_zero, List.append_nil]
  dsimp only [rr]
  rw [hslice, hhd_eq, hop, hmp, hpp, hwbit, hrx0, hrb0, hv0, hmrm_eq]
  simp [List.append_assoc]

theorem mk_vex_reg {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ pos vinfo immLen : Nat} {w : TabWay}
    (hw : w ∈ specWays) (hk : w.kind = .vex) (hplus : w.plus = false)
    (hhk : w.hasK = false) (hb8 : w.byte8 = .none) (hmk : w.modKind = .rm) (hl : w.lbit = 0)
    (hrml : w.rmLim = .gpr16) (hsm : w.same = .none)
    (hvh : VexHeadMatch b at_ pos vinfo) (hrem : pos + 1 + immLen ≤ b.length) (himl : immLen ≤ 1)
    (hop : vinfo % 256 = w.op) (hmp : (vinfo / 256) % 4 = w.map) (hpp : (vinfo / 1024) % 4 = w.pp)
    (hwbit : (vinfo / 4096) % 2 = w.wbit) (hrx0 : (vinfo / 16384) % 2 = 0)
    (hmd3 : b.getD pos 0 / 64 = 3)
    (hvok : w.hasV = false → vinfo / 65536 = 0)
    (hregok : match w.digit with
      | some d => d < 8 ∧ (b.getD pos 0 / 8) % 8 = d ∧ (vinfo / 8192) % 2 = 0
      | none => w.regLim = .gpr16)
    (himmok : immOk w.imm ((b.drop (pos + 1)).take immLen) = true) :
    MatchesWay specWays b at_ (packRes w.rowId w.wayId w.need (pos - at_ + (1 + immLen))) := by
  rcases hvh with ⟨hp1, hp2, _, hvlt, _, _, hhd_eq, _⟩
  have hmrm := byte_lt_of_all hb (i := pos) (by omega)
  let rr := (vinfo / 8192) % 2
  let rb := (vinfo / 32768) % 2
  let v := vinfo / 65536
  let rmVal := b.getD pos 0 % 8 + rb * 8
  let regBind := match w.digit with | some _ => 0 | none => (b.getD pos 0 / 8) % 8 + rr * 8
  let immB := (b.drop (pos + 1)).take immLen
  let bnd : InstBind := { reg := regBind, rm := rmVal, v := v, immBytes := immB }
  let enc := (b.drop at_).take (pos - at_ + (1 + immLen))
  have henc_len : enc.length = pos - at_ + (1 + immLen) := length_take_drop (by omega)
  refine ⟨w, hw, bnd, enc, by rw [henc_len], by omega, by omega, by omega, ?_, by rw [henc_len]⟩
  have hv_cond : (w.hasV && decide (v ≥ 16)) = false ∧ (!w.hasV && v != 0) = false := by
    cases hv : w.hasV with
    | true => exact ⟨by simp [v]; omega, rfl⟩
    | false => have := hvok hv; exact ⟨rfl, by simp [v, this]⟩
  have hmrm_eq : 192 + (b.getD pos 0 / 8) % 8 * 8 + b.getD pos 0 % 8 = b.getD pos 0 := by omega
  have hslice : enc = (b.drop at_).take (pos - at_) ++ [b.getD pos 0] ++ immB := by
    have h1 : at_ + (pos - at_) = pos := by omega
    have h2 : enc = (b.drop at_).take (pos - at_) ++ (b.drop pos).take (1 + immLen) := by
      simpa [enc, h1] using take_drop_add b at_ (pos - at_) (1 + immLen)
    rw [h2, take_drop_add, take_drop_one (by omega), List.append_assoc]
  have himmok' : immOk w.imm immB = true := himmok
  have hrmok' : regLimOk .gpr16 rmVal = true := by simp [regLimOk, rmVal, rb]; omega
  unfold encodeWay
  rw [hk, hplus, hhk, hb8, hmk, hl, hrml, hsm]
  dsimp only [bnd]
  cases hd : w.digit with
  | none =>
    simp only [hd] at hregok ⊢
    rw [hregok]
    have hrb_eq : regBind = (b.getD pos 0 / 8) % 8 + rr * 8 := by simp [regBind, hd, rr]
    have hr1 : regLimOk .gpr16 regBind = true := by rw [hrb_eq]; simp [regLimOk, rr]; omega
    have hr2 : (regBind / 8) % 2 = rr := by rw [hrb_eq]; dsimp only [rr]; omega
    have hr4 : regBind % 8 = (b.getD pos 0 / 8) % 8 := by rw [hrb_eq]; dsimp only [rr]; omega
    simp only [himmok', Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hv_cond.1, hv_cond.2,
      hr1, hr2, hr4, hrmok',
      show (PrefixKind.vex == PrefixKind.evex) = false from rfl,
      show (Byte8Kind.none == Byte8Kind.reg) = false from rfl,
      show (Byte8Kind.none == Byte8Kind.rm) = false from rfl,
      Bool.false_and, Bool.and_false, Bool.or_self, Bool.false_or, Bool.or_false, decide_true,
      List.isEmpty_nil, beq_self_eq_true, bne_self_eq_false,
      show rmVal / 16 = 0 by omega, show (rmVal / 8) % 2 = rb by omega,
      show rmVal % 8 = b.getD pos 0 % 8 by omega, show v % 16 = v by omega, Nat.zero_mul, Nat.add_zero]
    dsimp only [rr, rb, v]
    rw [hslice, hhd_eq, hop, hmp, hpp, hwbit, hrx0, hmrm_eq]; simp [List.append_assoc]
  | some d =>
    simp only [hd] at hregok ⊢
    rcases hregok with ⟨hd0, hd1, hd2⟩
    have hrb0 : regBind = 0 := by simp [regBind, hd]
    have hr2 : (d / 8) % 2 = rr := by dsimp only [rr]; omega
    have hr4 : d % 8 = (b.getD pos 0 / 8) % 8 := by omega
    simp only [himmok', Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hv_cond.1, hv_cond.2,
      hrb0, hr2, hr4, hrmok',
      show (PrefixKind.vex == PrefixKind.evex) = false from rfl,
      show (Byte8Kind.none == Byte8Kind.reg) = false from rfl,
      show (Byte8Kind.none == Byte8Kind.rm) = false from rfl,
      Bool.false_and, Bool.and_false, Bool.or_self, Bool.false_or, Bool.or_false, decide_true,
      List.isEmpty_nil, beq_self_eq_true, bne_self_eq_false,
      show rmVal / 16 = 0 by omega, show (rmVal / 8) % 2 = rb by omega,
      show rmVal % 8 = b.getD pos 0 % 8 by omega, show v % 16 = v by omega, Nat.zero_mul, Nat.add_zero]
    dsimp only [rr, rb, v]
    rw [hslice, hhd_eq, hop, hmp, hpp, hwbit, hrx0, hmrm_eq]; simp [List.append_assoc]

/-! ## Legacy prefix abstraction & constructors -/

def LegHeadMatch (b : List Nat) (at_ pos info : Nat) : Prop :=
  at_ + 1 ≤ pos ∧ pos ≤ at_ + 5 ∧ pos ≤ b.length ∧ info < 65536 ∧
  let op := info % 256
  let mp := (info / 256) % 4
  let rb := (info / 1024) % 2
  let rx := (info / 2048) % 2
  let rr := (info / 4096) % 2
  let wbit := (info / 8192) % 2
  let hasRex := (info / 16384) % 2
  let pp66 := info / 32768
  let ppB := if pp66 = 1 then [102] else []
  let rexVal := wbit * 8 + rr * 4 + rx * 2 + rb
  let rexB := if hasRex = 1 then [64 + rexVal] else []
  let mpB := if mp = 0 then [] else if mp = 1 then [15] else if mp = 2 then [15, 56] else [15, 58]
  (hasRex = 0 → rexVal = 0) ∧
  (b.drop at_).take (pos - at_) = ppB ++ rexB ++ mpB ++ [op]

private theorem leg_head_rewrite {pp66 hasRex wbit rr rx rb mp : Nat} {lowByte : Bool}
    (_hpp : pp66 < 2) (_hhr : hasRex < 2) (_hw : wbit < 2) (_hrr : rr < 2) (_hrx : rx < 2) (_hrb : rb < 2) (_hmp : mp < 4)
    (hmin : hasRex = 1 ↔ (wbit * 8 + rr * 4 + rx * 2 + rb ≠ 0 ∨ lowByte = true)) :
    (if (if pp66 = 1 then 102 else 0) != 0 then [if pp66 = 1 then 102 else 0] else []) = (if pp66 = 1 then [102] else []) ∧
    (if (wbit * 8 + rr * 4 + rx * 2 + rb != 0 || lowByte) then [64 + (wbit * 8 + rr * 4 + rx * 2 + rb)] else []) =
      (if hasRex = 1 then [64 + (wbit * 8 + rr * 4 + rx * 2 + rb)] else []) ∧
    (if mp == 0 then [] else if mp == 1 then [15] else if mp == 2 then [15, 56] else [15, 58]) =
      (if mp = 0 then [] else if mp = 1 then [15] else if mp = 2 then [15, 56] else [15, 58]) := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : pp66 = 1 <;> simp [h]
  · by_cases h : hasRex = 1
    · have hc : (wbit * 8 + rr * 4 + rx * 2 + rb != 0 || lowByte) = true := by
        rcases hmin.mp h with h1 | h2
        · rw [Bool.or_eq_true, bne_iff_ne]; exact Or.inl h1
        · rw [Bool.or_eq_true]; exact Or.inr h2
      simp [h, hc]
    · have hc : (wbit * 8 + rr * 4 + rx * 2 + rb != 0 || lowByte) = false := by
        apply Bool.eq_false_iff.mpr; intro ht
        apply h; apply hmin.mpr
        simp only [Bool.or_eq_true, bne_iff_ne] at ht; exact ht
      simp [h, hc]
  · simp

theorem mk_leg_none {b : List Nat} (_hb : ∀ x ∈ b, x < 256) {at_ pos info immLen : Nat} {w : TabWay}
    (hw : w ∈ specWays) (hk : w.kind = .leg) (hnd : w.need = 0)
    (hdig : w.digit = none) (hhk : w.hasK = false) (hhv : w.hasV = false)
    (hb8 : w.byte8 = .none) (hmk : w.modKind = .none)
    (hlh : LegHeadMatch b at_ pos info) (hrem : pos + immLen ≤ b.length) (himl : immLen ≤ 8)
    (hpp : (if info / 32768 = 1 then 102 else 0) = w.pp)
    (hmp : (info / 256) % 4 = w.map) (hwbit : (info / 8192) % 2 = w.wbit)
    (hrr0 : (info / 4096) % 2 = 0) (hrx0 : (info / 2048) % 2 = 0)
    (hmin : (info / 16384) % 2 = 1 ↔ (info / 8192) % 2 * 8 + (info / 1024) % 2 ≠ 0)
    (hop_ok : if w.plus then w.op ≤ info % 256 ∧ info % 256 < w.op + 8 ∧ regLimOk w.regLim ((info % 256 - w.op) + (info / 1024) % 2 * 8) = true
              else info % 256 = w.op ∧ (info / 1024) % 2 = 0 ∧ w.regLim = .none)
    (himmok : immOk w.imm ((b.drop pos).take immLen) = true) :
    MatchesWay specWays b at_ (packRes w.rowId w.wayId 0 (pos - at_ + immLen)) := by
  rcases hlh with ⟨hp1, hp2, _, hinfo, _, hhd_eq⟩
  let rb := (info / 1024) % 2
  let regBind := if w.plus then (info % 256 - w.op) + rb * 8 else 0
  let immB := (b.drop pos).take immLen
  let bnd : InstBind := { reg := regBind, immBytes := immB }
  let enc := (b.drop at_).take (pos - at_ + immLen)
  have henc_len : enc.length = pos - at_ + immLen := length_take_drop (by omega)
  refine ⟨w, hw, bnd, enc, by rw [hnd, henc_len], by omega, by omega, by omega, ?_, by rw [henc_len]⟩
  have hslice : enc = (b.drop at_).take (pos - at_) ++ immB := by
    have h1 : at_ + (pos - at_) = pos := by omega
    simpa [enc, h1] using take_drop_add b at_ (pos - at_) immLen
  have hrew := leg_head_rewrite (pp66 := info / 32768) (hasRex := (info / 16384) % 2)
    (wbit := (info / 8192) % 2) (rr := 0) (rx := 0) (rb := rb) (mp := (info / 256) % 4) (lowByte := false)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simpa [rb] using hmin)
  have himmok' : immOk w.imm immB = true := himmok
  unfold encodeWay
  rw [hk, hdig, hhk, hhv, hb8, hmk]
  dsimp only [bnd]
  cases hpl : w.plus with
  | false =>
    simp only [hpl, Bool.false_eq_true, ↓reduceIte] at hop_ok ⊢
    rcases hop_ok with ⟨hop, hrb0, hrl⟩
    rw [hrl]
    have hreg0 : regBind = 0 := by simp [regBind, hpl]
    simp only [himmok', Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, regLimOk, beq_self_eq_true,
      show (Byte8Kind.none == Byte8Kind.reg) = false from rfl,
      Bool.false_and, Bool.and_false, Bool.or_self, Bool.false_or, Bool.or_false, decide_true,
      List.isEmpty_nil, bne_self_eq_false, Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.add_zero, hreg0]
    rw [hslice, hhd_eq, hrr0, hrx0, ← hpp, ← hmp, ← hwbit, hrew.1, hrew.2.2]
    have hr := hrew.2.1
    dsimp only [rb] at hr
    simp only [hrb0, Nat.zero_mul, Nat.add_zero, Bool.or_false] at hr ⊢
    rw [hr, hop]; simp [List.append_assoc]
  | true =>
    simp only [hpl, ↓reduceIte] at hop_ok ⊢
    rcases hop_ok with ⟨ho1, ho2, hreg⟩
    have hrb_eq : regBind = (info % 256 - w.op) + rb * 8 := by simp [regBind, hpl, rb]
    have hreg_div : regBind / 8 = rb := by rw [hrb_eq]; omega
    have hreg_mod : w.op + regBind % 8 = info % 256 := by rw [hrb_eq]; omega
    have hreg' : regLimOk w.regLim regBind = true := by rw [hrb_eq]; exact hreg
    simp only [himmok', Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hreg',
      show (Byte8Kind.none == Byte8Kind.reg) = false from rfl,
      Bool.false_and, Bool.and_false, Bool.true_and, Bool.or_self, Bool.false_or, Bool.or_false,
      List.isEmpty_nil, beq_self_eq_true, bne_self_eq_false, hreg_div, hreg_mod]
    rw [hslice, hhd_eq, hrr0, hrx0, ← hpp, ← hmp, ← hwbit, hrew.1, hrew.2.2]
    have hr := hrew.2.1
    dsimp only [rb] at hr ⊢
    simp only [Nat.zero_mul, Nat.add_zero, Bool.or_false] at hr ⊢
    rw [hr]; simp [List.append_assoc]

theorem mk_leg_reg {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ pos info immLen : Nat} {w : TabWay}
    (hw : w ∈ specWays) (hk : w.kind = .leg) (hplus : w.plus = false)
    (hhk : w.hasK = false) (hhv : w.hasV = false) (hmk : w.modKind = .rm)
    (hlh : LegHeadMatch b at_ pos info) (hrem : pos + 1 + immLen ≤ b.length) (himl : immLen ≤ 4)
    (hpp : (if info / 32768 = 1 then 102 else 0) = w.pp)
    (hmp : (info / 256) % 4 = w.map) (hwbit : (info / 8192) % 2 = w.wbit)
    (hop : info % 256 = w.op) (hrx0 : (info / 2048) % 2 = 0)
    (hmd3 : b.getD pos 0 / 64 = 3)
    (hmin : (info / 16384) % 2 = 1 ↔
      ((info / 8192) % 2 * 8 + (info / 4096) % 2 * 4 + (info / 1024) % 2 ≠ 0 ∨
       (w.byte8 == .rm && decide (4 ≤ b.getD pos 0 % 8 + (info / 1024) % 2 * 8) && decide (b.getD pos 0 % 8 + (info / 1024) % 2 * 8 ≤ 7)) = true))
    (hb8_not_reg : w.byte8 ≠ .reg)
    (hregok : match w.digit with
      | some d => d < 8 ∧ (b.getD pos 0 / 8) % 8 = d ∧ (info / 4096) % 2 = 0
      | none => w.regLim = .gpr16)
    (hrmok : regLimOk w.rmLim (b.getD pos 0 % 8 + (info / 1024) % 2 * 8) = true)
    (hsame : match w.same with
      | .none => True
      | .eqReg => (info / 4096) % 2 = (info / 1024) % 2 ∧ (b.getD pos 0 / 8) % 8 = b.getD pos 0 % 8
      | .neReg => ¬((info / 4096) % 2 = (info / 1024) % 2 ∧ (b.getD pos 0 / 8) % 8 = b.getD pos 0 % 8)
      | _ => False)
    (himmok : immOk w.imm ((b.drop (pos + 1)).take immLen) = true) :
    MatchesWay specWays b at_ (packRes w.rowId w.wayId w.need (pos - at_ + (1 + immLen))) := by
  rcases hlh with ⟨hp1, hp2, _, hinfo, _, hhd_eq⟩
  have hmrm := byte_lt_of_all hb (i := pos) (by omega)
  let rr := (info / 4096) % 2
  let rb := (info / 1024) % 2
  let rmVal := b.getD pos 0 % 8 + rb * 8
  let regBind := match w.digit with | some _ => 0 | none => (b.getD pos 0 / 8) % 8 + rr * 8
  let immB := (b.drop (pos + 1)).take immLen
  let bnd : InstBind := { reg := regBind, rm := rmVal, immBytes := immB }
  let enc := (b.drop at_).take (pos - at_ + (1 + immLen))
  have henc_len : enc.length = pos - at_ + (1 + immLen) := length_take_drop (by omega)
  refine ⟨w, hw, bnd, enc, by rw [henc_len], by omega, by omega, by omega, ?_, by rw [henc_len]⟩
  have hnotreg : (w.byte8 == .reg) = false := beq_false_of_ne hb8_not_reg
  have hrew := leg_head_rewrite (pp66 := info / 32768) (hasRex := (info / 16384) % 2)
    (wbit := (info / 8192) % 2) (rr := rr) (rx := 0) (rb := rb) (mp := (info / 256) % 4)
    (lowByte := w.byte8 == .rm && decide (4 ≤ rmVal) && decide (rmVal ≤ 7))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simpa [rr, rb, rmVal] using hmin)
  have hmrm_eq : 192 + (b.getD pos 0 / 8) % 8 * 8 + b.getD pos 0 % 8 = b.getD pos 0 := by omega
  have hslice : enc = (b.drop at_).take (pos - at_) ++ [b.getD pos 0] ++ immB := by
    have h1 : at_ + (pos - at_) = pos := by omega
    have h2 : enc = (b.drop at_).take (pos - at_) ++ (b.drop pos).take (1 + immLen) := by
      simpa [enc, h1] using take_drop_add b at_ (pos - at_) (1 + immLen)
    rw [h2, take_drop_add, take_drop_one (by omega), List.append_assoc]
  have himmok' : immOk w.imm immB = true := himmok
  have hrmok' : regLimOk w.rmLim rmVal = true := hrmok
  unfold encodeWay
  rw [hk, hplus, hhk, hhv, hmk]
  dsimp only [bnd]
  cases hd : w.digit with
  | none =>
    simp only [hd] at hregok ⊢
    rw [hregok]
    have hrb_eq : regBind = (b.getD pos 0 / 8) % 8 + rr * 8 := by simp [regBind, hd, rr]
    have hr1 : regLimOk .gpr16 regBind = true := by rw [hrb_eq]; simp [regLimOk, rr]; omega
    have hr2 : (regBind / 8) % 2 = rr := by rw [hrb_eq]; dsimp only [rr]; omega
    have hr4 : regBind % 8 = (b.getD pos 0 / 8) % 8 := by rw [hrb_eq]; dsimp only [rr]; omega
    have hsm_all : (match w.same with | .none => true | .eqReg => rmVal == regBind | .neReg => rmVal != regBind | .eqV => rmVal == 0 | .neV => rmVal != 0) = true := by
      cases hs : w.same with
      | none => rfl
      | eqReg => simp only [hs] at hsame; apply beq_iff_eq.mpr; rw [hrb_eq]; dsimp only [rmVal, rr, rb]; omega
      | neReg => simp only [hs] at hsame; apply bne_iff_ne.mpr; rw [hrb_eq]; dsimp only [rmVal, rr, rb]; omega
      | eqV => exfalso; simpa [hs] using hsame
      | neV => exfalso; simpa [hs] using hsame
    cases hs : w.same <;> simp only [hs] at hsm_all ⊢
    all_goals (
      simp only [himmok', Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        hr1, hr2, hr4, hrmok', hnotreg, hsm_all,
        Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false, Bool.or_self, decide_true,
        List.isEmpty_nil, beq_self_eq_true, bne_self_eq_false,
        show rmVal / 16 = 0 by omega, show (rmVal / 8) % 2 = rb by omega, show rmVal % 8 = b.getD pos 0 % 8 by omega]
      rw [hslice, hhd_eq, hrx0, ← hpp, ← hmp, ← hwbit, hrew.1, hrew.2.2]
      have hr := hrew.2.1; dsimp only [rr, rb] at hr ⊢
      simp only [Nat.zero_mul, Nat.add_zero] at hr ⊢
      rw [hr, hop, hmrm_eq])
  | some d =>
    simp only [hd] at hregok ⊢
    rcases hregok with ⟨hd0, hd1, hd2⟩
    have hrb0 : regBind = 0 := by simp [regBind, hd]
    have hr2 : (d / 8) % 2 = rr := by dsimp only [rr]; omega
    have hr4 : d % 8 = (b.getD pos 0 / 8) % 8 := by omega
    have hsm_all : (match w.same with | .none => true | .eqReg => rmVal == d | .neReg => rmVal != d | .eqV => rmVal == 0 | .neV => rmVal != 0) = true := by
      cases hs : w.same with
      | none => rfl
      | eqReg => simp only [hs] at hsame; apply beq_iff_eq.mpr; dsimp only [rmVal, rb]; omega
      | neReg => simp only [hs] at hsame; apply bne_iff_ne.mpr; dsimp only [rmVal, rb]; omega
      | eqV => exfalso; simpa [hs] using hsame
      | neV => exfalso; simpa [hs] using hsame
    cases hs : w.same <;> simp only [hs] at hsm_all ⊢
    all_goals (
      simp only [himmok', Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        hrb0, hr2, hr4, hrmok', hnotreg, hsm_all,
        Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false, Bool.or_self, decide_true,
        List.isEmpty_nil, beq_self_eq_true, bne_self_eq_false,
        show rmVal / 16 = 0 by omega, show (rmVal / 8) % 2 = rb by omega, show rmVal % 8 = b.getD pos 0 % 8 by omega]
      rw [hslice, hhd_eq, hrx0, ← hpp, ← hmp, ← hwbit, hrew.1, hrew.2.2]
      have hr := hrew.2.1; dsimp only [rr, rb] at hr ⊢
      simp only [Nat.zero_mul, Nat.add_zero] at hr ⊢
      rw [hr, hop, hmrm_eq])

theorem mk_leg_mem {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ pos info mode tl immLen : Nat} {w : TabWay}
    (hw : w ∈ specWays) (hk : w.kind = .leg) (hnd : w.need = 0) (hplus : w.plus = false)
    (hhk : w.hasK = false) (hhv : w.hasV = false) (hmk : w.modKind = if modeHasIdx mode then .memIdx else .mem)
    (hsc : w.scale8 = modeScale mode) (hm : mode ≤ 1)
    (hlh : LegHeadMatch b at_ pos info) (hpos : pos < b.length) (hrem : pos + tl + immLen ≤ b.length) (himl : immLen ≤ 1)
    (hpp : (if info / 32768 = 1 then 102 else 0) = w.pp)
    (hmp : (info / 256) % 4 = w.map) (hwbit : (info / 8192) % 2 = w.wbit)
    (hop : info % 256 = w.op)
    (hmin : (info / 16384) % 2 = 1 ↔
      ((info / 8192) % 2 * 8 + (info / 4096) % 2 * 4 + (info / 2048) % 2 * 2 + (info / 1024) % 2 ≠ 0 ∨
       (w.byte8 == .reg && decide (4 ≤ (b.getD pos 0 / 8) % 8 + (info / 4096) % 2 * 8) && decide ((b.getD pos 0 / 8) % 8 + (info / 4096) % 2 * 8 ≤ 7)) = true))
    (hregok : match w.digit with
      | some d => d < 8 ∧ (b.getD pos 0 / 8) % 8 = d ∧ (info / 4096) % 2 = 0 ∧ w.byte8 = .none
      | none => w.regLim = .gpr16)
    (hpm : parseMem b pos (b.getD pos 0) ((info / 2048) % 2) mode = tl) (hne : tl ≠ 0)
    (himmok : immOk w.imm ((b.drop (pos + tl)).take immLen) = true) :
    MatchesWay specWays b at_ (packRes w.rowId w.wayId 0 (pos - at_ + tl + immLen)) := by
  rcases hlh with ⟨hp1, hp2, _, hinfo, _, hhd_eq⟩
  have hmrm := byte_lt_of_all hb hpos
  let rr := (info / 4096) % 2
  let rx := (info / 2048) % 2
  let rb := (info / 1024) % 2
  obtain ⟨htl1, htl6, hlen, base, disp, idx, hemt⟩ :=
    parseMem_sound hb (pos := pos) (rx := rx) (rb := rb) (mode := mode) hpos (by omega) (by omega) (by omega) hpm hne
  let regBind := match w.digit with | some _ => 0 | none => (b.getD pos 0 / 8) % 8 + rr * 8
  let immB := (b.drop (pos + tl)).take immLen
  let bnd : InstBind := { reg := regBind, base := base, idx := idx, disp := disp, immBytes := immB }
  let enc := (b.drop at_).take (pos - at_ + tl + immLen)
  have henc_len : enc.length = pos - at_ + tl + immLen := length_take_drop (by omega)
  refine ⟨w, hw, bnd, enc, by rw [hnd, henc_len], by omega, by omega, by omega, ?_, by rw [henc_len]⟩
  have hrew := leg_head_rewrite (pp66 := info / 32768) (hasRex := (info / 16384) % 2)
    (wbit := (info / 8192) % 2) (rr := rr) (rx := rx) (rb := rb) (mp := (info / 256) % 4)
    (lowByte := w.byte8 == .reg && decide (4 ≤ (b.getD pos 0 / 8) % 8 + rr * 8) && decide ((b.getD pos 0 / 8) % 8 + rr * 8 ≤ 7))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simpa [rr, rx, rb] using hmin)
  have hslice : enc = (b.drop at_).take (pos - at_) ++ (b.drop pos).take tl ++ immB := by
    have h1 : at_ + (pos - at_) = pos := by omega
    have h2 : at_ + (pos - at_ + tl) = pos + tl := by omega
    have h3 := take_drop_add b at_ (pos - at_ + tl) immLen
    rw [h2] at h3
    rw [show enc = (b.drop at_).take (pos - at_ + tl + immLen) from rfl, h3, take_drop_add, h1]
  have himmok' : immOk w.imm immB = true := himmok
  unfold encodeWay
  rw [hk, hplus, hhk, hhv, hmk, hsc]
  dsimp only [bnd]
  cases hd : w.digit with
  | none =>
    simp only [hd] at hregok ⊢
    rw [hregok]
    have hrb_eq : regBind = (b.getD pos 0 / 8) % 8 + rr * 8 := by simp [regBind, hd, rr]
    have hr1 : regLimOk .gpr16 regBind = true := by rw [hrb_eq]; simp [regLimOk, rr]; omega
    have hr2 : (regBind / 8) % 2 = rr := by rw [hrb_eq]; dsimp only [rr]; omega
    have hr4 : regBind % 8 = (b.getD pos 0 / 8) % 8 := by rw [hrb_eq]; dsimp only [rr]; omega
    simp only [himmok', Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      hr1, hr2, hr4, Bool.false_and, Bool.and_false, Bool.or_self, Bool.false_or, Bool.or_false, decide_true,
      List.isEmpty_nil, beq_self_eq_true, bne_self_eq_false]
    rw [hrb_eq]
    cases hhi : modeHasIdx mode <;> simp only [hhi, Bool.false_eq_true, ↓reduceIte] at hemt ⊢
    · rw [hemt]; dsimp only
      rw [hslice, hhd_eq, ← hpp, ← hmp, ← hwbit, hrew.1, hrew.2.1, hrew.2.2, hop]
    · rw [hemt]; dsimp only
      rw [hslice, hhd_eq, ← hpp, ← hmp, ← hwbit, hrew.1, hrew.2.1, hrew.2.2, hop]
  | some d =>
    simp only [hd] at hregok ⊢
    rcases hregok with ⟨hd0, hd1, hd2, hbn⟩
    have hrb0 : regBind = 0 := by simp [regBind, hd]
    have hr2 : (d / 8) % 2 = rr := by dsimp only [rr]; omega
    have hr4 : d % 8 = (b.getD pos 0 / 8) % 8 := by omega
    have hno : (w.byte8 == .reg) = false := by rw [hbn]; rfl
    have hr := hrew.2.1; simp only [hno, Bool.false_and] at hr
    simp only [himmok', Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      hrb0, hr2, hr4, hno, Bool.false_and, Bool.and_false, Bool.or_self, Bool.false_or, Bool.or_false,
      List.isEmpty_nil, beq_self_eq_true, bne_self_eq_false]
    cases hhi : modeHasIdx mode <;> simp only [hhi, Bool.false_eq_true, ↓reduceIte] at hemt ⊢
    · rw [hemt]; dsimp only
      rw [hslice, hhd_eq, ← hpp, ← hmp, ← hwbit, hrew.1, hr, hrew.2.2, hop]
    · rw [hemt]; dsimp only
      rw [hslice, hhd_eq, ← hpp, ← hmp, ← hwbit, hrew.1, hr, hrew.2.2, hop]

theorem mk_leg_rip {b : List Nat} (hb : ∀ x ∈ b, x < 256) {at_ pos info : Nat} {w : TabWay}
    (hw : w ∈ specWays) (hk : w.kind = .leg) (hnd : w.need = 0) (hplus : w.plus = false)
    (hdig : w.digit = none) (hrl : w.regLim = .gpr16) (hhk : w.hasK = false) (hhv : w.hasV = false)
    (himm : w.imm = .none) (hb8 : w.byte8 = .none) (hmk : w.modKind = .rip)
    (hlh : LegHeadMatch b at_ pos info) (hrem : pos + 5 ≤ b.length)
    (hpp : (if info / 32768 = 1 then 102 else 0) = w.pp)
    (hmp : (info / 256) % 4 = w.map) (hwbit : (info / 8192) % 2 = w.wbit)
    (hop : info % 256 = w.op) (hrx0 : (info / 2048) % 2 = 0) (hrb0 : (info / 1024) % 2 = 0)
    (hmin : (info / 16384) % 2 = 1 ↔ (info / 8192) % 2 * 8 + (info / 4096) % 2 * 4 ≠ 0)
    (hmd0 : b.getD pos 0 / 64 = 0) (hlow5 : b.getD pos 0 % 8 = 5) :
    MatchesWay specWays b at_ (packRes w.rowId w.wayId 0 (pos - at_ + 5)) := by
  rcases hlh with ⟨hp1, hp2, _, hinfo, _, hhd_eq⟩
  have hmrm := byte_lt_of_all hb (i := pos) (by omega)
  let rr := (info / 4096) % 2
  let regVal := (b.getD pos 0 / 8) % 8 + rr * 8
  let ripB := (b.drop (pos + 1)).take 4
  let bnd : InstBind := { reg := regVal, ripBytes := ripB }
  let enc := (b.drop at_).take (pos - at_ + 5)
  have henc_len : enc.length = pos - at_ + 5 := length_take_drop (by omega)
  refine ⟨w, hw, bnd, enc, by rw [hnd, henc_len], by omega, by omega, by omega, ?_, by rw [henc_len]⟩
  have hriplen : ripB.length = 4 := length_take_drop (by omega)
  have hripv : bytesValid ripB = true := bytesValid_take_drop hb _ _
  have hmrm_eq : (b.getD pos 0 / 8) % 8 * 8 + 5 = b.getD pos 0 := by omega
  have hrew := leg_head_rewrite (pp66 := info / 32768) (hasRex := (info / 16384) % 2)
    (wbit := (info / 8192) % 2) (rr := rr) (rx := 0) (rb := 0) (mp := (info / 256) % 4) (lowByte := false)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simpa [rr] using hmin)
  have hslice : enc = (b.drop at_).take (pos - at_) ++ [b.getD pos 0] ++ ripB := by
    have h1 : at_ + (pos - at_) = pos := by omega
    have h2 : enc = (b.drop at_).take (pos - at_) ++ (b.drop pos).take (1 + 4) := by
      simpa [enc, h1] using take_drop_add b at_ (pos - at_) 5
    rw [h2, take_drop_add, take_drop_one (by omega), List.append_assoc]
  unfold encodeWay
  rw [hk, hplus, hdig, hrl, hhk, hhv, himm, hb8, hmk]
  dsimp only [bnd]
  simp only [immOk, show bytesValid [] = true from rfl, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    show (Byte8Kind.none == Byte8Kind.reg) = false from rfl,
    List.isEmpty_nil, beq_self_eq_true, Bool.false_and, Bool.and_false, Bool.or_self, Bool.false_or, Bool.or_false,
    decide_true, bne_self_eq_false, regLimOk, hriplen, hripv,
    show regVal < 16 by omega, show (regVal / 8) % 2 = rr by omega,
    show regVal % 8 = (b.getD pos 0 / 8) % 8 by omega]
  rw [hslice, hhd_eq, hrx0, hrb0, ← hpp, ← hmp, ← hwbit, hrew.1, hrew.2.2]
  have hr := hrew.2.1
  dsimp only [rr] at hr ⊢
  simp only [Nat.zero_mul, Nat.add_zero, Bool.or_false] at hr ⊢
  rw [hr, hop, hmrm_eq]; simp [List.append_assoc]
