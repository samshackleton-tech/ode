import X86TabCompleteVec

/-!
Completeness of `decOne` across Legacy Part 1:
- Universal legacy prefix/unpacking lemma `leg_one_complete` (reused by Part 2)
- All 21 `decLegNomod` ways
- All 27 `decLegW1Reg` ways
- All 10 `decLegW1Mem` ways
(58 / 113 Legacy ways; remaining 55 + top-level `decOne_complete` live in `X86TabCompleteLeg2.lean`.)
-/

namespace X86Tab

theorem legInfo_unpack {opByte mp rb rx rr wbit hasRex pp66 : Nat}
    (hop : opByte < 256) (hmp : mp < 4) (hrb : rb < 2) (hrx : rx < 2)
    (hrr : rr < 2) (hw : wbit < 2) (hhr : hasRex < 2) (_hpp : pp66 < 2) :
    let rexVal := wbit * 8 + rr * 4 + rx * 2 + rb
    let info := opByte + mp * 256 + rexVal * 1024 + hasRex * 16384 + pp66 * 32768
    info % 256 = opByte ∧ (info / 256) % 4 = mp ∧ (info / 1024) % 2 = rb ∧
    (info / 2048) % 2 = rx ∧ (info / 4096) % 2 = rr ∧ (info / 8192) % 2 = wbit ∧
    (info / 16384) % 2 = hasRex ∧ info / 32768 = pp66 := by
  intro rexVal info
  have hrv : rexVal < 16 := by dsimp only [rexVal]; omega
  have hinfo : info = opByte + 256 * (mp + 4 * (rb + 2 * (rx + 2 * (rr + 2 * (wbit + 2 * (hasRex + 2 * pp66)))))) := by
    dsimp only [info, rexVal]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hinfo, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hop]
  · have h1 : info / 256 = mp + 4 * (rb + 2 * (rx + 2 * (rr + 2 * (wbit + 2 * (hasRex + 2 * pp66))))) := by
      rw [hinfo, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hop, Nat.zero_add]
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmp]
  · have h2 : info / 1024 = rb + 2 * (rx + 2 * (rr + 2 * (wbit + 2 * (hasRex + 2 * pp66)))) := by
      have : info = (opByte + mp * 256) + 1024 * (rb + 2 * (rx + 2 * (rr + 2 * (wbit + 2 * (hasRex + 2 * pp66))))) := by
        dsimp only [info, rexVal]; omega
      rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrb]
  · have h3 : info / 2048 = rx + 2 * (rr + 2 * (wbit + 2 * (hasRex + 2 * pp66))) := by
      have : info = (opByte + mp * 256 + rb * 1024) + 2048 * (rx + 2 * (rr + 2 * (wbit + 2 * (hasRex + 2 * pp66)))) := by
        dsimp only [info, rexVal]; omega
      rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrx]
  · have h4 : info / 4096 = rr + 2 * (wbit + 2 * (hasRex + 2 * pp66)) := by
      have : info = (opByte + mp * 256 + rb * 1024 + rx * 2048) + 4096 * (rr + 2 * (wbit + 2 * (hasRex + 2 * pp66))) := by
        dsimp only [info, rexVal]; omega
      rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [h4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrr]
  · have h5 : info / 8192 = wbit + 2 * (hasRex + 2 * pp66) := by
      have : info = (opByte + mp * 256 + rb * 1024 + rx * 2048 + rr * 4096) + 8192 * (wbit + 2 * (hasRex + 2 * pp66)) := by
        dsimp only [info, rexVal]; omega
      rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [h5, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw]
  · have h6 : info / 16384 = hasRex + 2 * pp66 := by
      have : info = (opByte + mp * 256 + rexVal * 1024) + 16384 * (hasRex + 2 * pp66) := by
        dsimp only [info, rexVal]; omega
      rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [h6, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hhr]
  · have : info = (opByte + mp * 256 + rexVal * 1024 + hasRex * 16384) + 32768 * pp66 := by
      dsimp only [info, rexVal]; omega
    rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem encodeMemTail_rx_zero {reg3 base disp idx scale8 rx rb : Nat} {ts : List Nat}
    (h : encodeMemTail reg3 base disp idx false scale8 = some (rx, rb, ts)) : rx = 0 := by
  unfold encodeMemTail at h
  by_cases h1 : (decide (base ≥ 16) || decide (disp ≥ 4294967296)) = true
  · simp only [h1, ↓reduceIte] at h; cases h
  simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and] at h
  by_cases h2 : (idx != 0) = true
  · simp only [h2, ↓reduceIte] at h; cases h
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3 : (disp == 0 && base % 8 != 5) = true
  · simp only [h3, ↓reduceIte] at h; injection h with h; cases h; rfl
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h4 : dispFits8 disp scale8 = true
  · simp only [h4, ↓reduceIte] at h; injection h with h; cases h; rfl
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at h; injection h with h; cases h; rfl

theorem leg_mem_parse {pre suf head tail immB : List Nat} {opByte reg3 base disp idx rx rb : Nat}
    {hasIdx : Bool}
    (hmt : encodeMemTail reg3 base disp idx hasIdx 1 = some (rx, rb, tail)) (hreg : reg3 < 8) :
    let b := pre ++ (head ++ [opByte] ++ tail ++ immB) ++ suf
    let pos := pre.length + head.length + 1
    if hasIdx = false then
      parseMem b pos (tail.getD 0 0) rx 0 = tail.length
    else
      parseMem b pos (tail.getD 0 0) rx 1 = tail.length ∧
      parseMem b pos (tail.getD 0 0) rx 0 = 0 := by
  intro b pos
  have hsp : b = (pre ++ head ++ [opByte]) ++ tail ++ (immB ++ suf) := by simp [b, List.append_assoc]
  have hpos : pos = (pre ++ head ++ [opByte]).length := by simp [pos, Nat.add_assoc]
  cases hasIdx with
  | false =>
    simp only [↓reduceIte]
    obtain ⟨mrm, rest, htail_eq, _, _, _, _, hpm1, _⟩ :=
      parseMem_complete (pre := pre ++ head ++ [opByte]) (suf := immB ++ suf) (mode := 0) hreg (by decide) hmt
    subst htail_eq; rw [hsp, hpos]; exact hpm1
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte]
    obtain ⟨mrm, rest, htail_eq, _, _, _, _, hpm1, hpm2⟩ :=
      parseMem_complete (pre := pre ++ head ++ [opByte]) (suf := immB ++ suf) (mode := 1) hreg (by decide) hmt
    subst htail_eq; rw [hsp, hpos]; exact ⟨hpm1, hpm2 rfl⟩

theorem leg_mem_parse_0 {pre suf head tail immB : List Nat} {opByte reg3 base disp idx rx rb : Nat}
    (hmt : encodeMemTail reg3 base disp idx false 1 = some (rx, rb, tail)) (hreg : reg3 < 8) :
    let b := pre ++ (head ++ [opByte] ++ tail ++ immB) ++ suf
    let pos := pre.length + head.length + 1
    parseMem b pos (tail.getD 0 0) rx 0 = tail.length := by
  simpa using leg_mem_parse (pre := pre) (suf := suf) (head := head) (immB := immB) (opByte := opByte) hmt hreg

theorem leg_mem_parse_1 {pre suf head tail immB : List Nat} {opByte reg3 base disp idx rx rb : Nat}
    (hmt : encodeMemTail reg3 base disp idx true 1 = some (rx, rb, tail)) (hreg : reg3 < 8) :
    let b := pre ++ (head ++ [opByte] ++ tail ++ immB) ++ suf
    let pos := pre.length + head.length + 1
    parseMem b pos (tail.getD 0 0) rx 1 = tail.length ∧
    parseMem b pos (tail.getD 0 0) rx 0 = 0 := by
  simpa using leg_mem_parse (pre := pre) (suf := suf) (head := head) (immB := immB) (opByte := opByte) hmt hreg
theorem get_imm0_ex {b : List Nat} {pos : Nat} {P : Nat → Prop} {bs : List Nat}
    (hg : ∀ i, i < bs.length → b.getD (pos + i) 0 = bs.getD i 0)
    (he : ∃ x, bs = [x] ∧ P x) :
    bs.length = 1 ∧ P (b.getD pos 0) := by
  rcases he with ⟨x, rfl, hp⟩
  refine ⟨rfl, ?_⟩
  have h0 : b.getD pos 0 = x := by simpa using hg 0 (by simp)
  rw [h0]; exact hp

theorem len0_of_nil {bs : List Nat} (h : bs = []) : bs.length = 0 := by
  subst h; rfl

def digitOkLeg (w : TabWay) : Prop :=
  match w.digit with | some d => d < 8 | none => w.regLim ≠ .vec32

def opOkLeg (w : TabWay) : Prop :=
  (w.pp = 0 ∨ (w.pp = 102 ∧ w.map ≥ 1)) ∧ w.map < 4 ∧ w.wbit < 2 ∧
  (if w.plus then w.map = 0 ∧ w.op + 7 < 256 ∧
    (∀ r, r < 8 → w.op + r ∉ [195, 144, 15, 243, 102, 98, 196, 197] ∧ ¬(64 ≤ w.op + r ∧ w.op + r ≤ 79))
   else w.op < 256 ∧
    (w.map = 0 → w.op ∉ [195, 144, 15, 243, 102, 98, 196, 197] ∧ ¬(64 ≤ w.op ∧ w.op ≤ 79)) ∧
    (w.map = 1 → w.op ≠ 5 ∧ w.op ≠ 31 ∧ w.op ≠ 56 ∧ w.op ≠ 58))

theorem packRes_ne_zero {r w n l : Nat} (hr : r ≥ 1) : packRes r w n l ≠ 0 := by
  unfold packRes; omega

theorem eq_ite_ne_zero {a b c : Nat} (h : a = c) (hne : c ≠ 0) :
    (if a ≠ 0 then a else b) = c := by
  rw [h, ite_eq_left hne]

private theorem if_zero2 {P : Prop} [Decidable P] {a b : Nat} (ha : a = 0) (hb : b = 0) :
    (if P then a else b) = 0 := by
  by_cases h : P <;> simp [h, ha, hb]

theorem hasRex_no_low {w rr rx rb : Nat} (hw : w < 2) (hrr : rr < 2) (hrx : rx < 2) (hrb : rb < 2) :
    let rv := w * 8 + rr * 4 + rx * 2 + rb
    let hr := if rv ≠ 0 ∨ false = true then 1 else 0
    (hr = 0 → w + rr + rx + rb = 0) ∧ (hr ≠ 0 → w + rr + rx + rb ≠ 0) ∧
    (w = 0 → rr = 0 → rx = 0 → rb = 0 → hr = 0) ∧
    (w = 1 → hr = 1) := by
  dsimp only; by_cases h : w * 8 + rr * 4 + rx * 2 + rb ≠ 0 <;> simp [h] <;> omega

theorem decLegNomod_zero {b : List Nat} {at_ pos info : Nat}
    (h : info % 256 ≠ 5 ∧ info % 256 ≠ 13 ∧ info % 256 ≠ 37 ∧ info % 256 ≠ 45 ∧
         info % 256 ≠ 53 ∧ info % 256 ≠ 61 ∧ ¬(80 ≤ info % 256 ∧ info % 256 ≤ 95) ∧
         ¬(114 ≤ info % 256 ∧ info % 256 ≤ 119) ∧ info % 256 ≠ 176 ∧
         ¬(184 ≤ info % 256 ∧ info % 256 ≤ 191) ∧ info % 256 ≠ 232 ∧
         info % 256 ≠ 233 ∧ info % 256 ≠ 235) :
    decLegNomod b at_ pos info = 0 := by
  unfold decLegNomod; dsimp only
  repeat' (first | rfl | (rw [iteF]; rotate_left 1; focus omega) | apply if_zero2)

theorem leg_one_complete {w : TabWay} (bnd : InstBind) (enc pre suf : List Nat)
    (hk : w.kind = .leg) (hrm_ne : w.rmLim ≠ .vec32)
    (hdig : digitOkLeg w) (hop : opOkLeg w)
    (he : encodeWay w bnd = some enc) :
    let regVal := match w.digit with | some d => d | none => bnd.reg
    let rr := if w.plus then 0 else (regVal / 8) % 2
    let opByte := if w.plus then w.op + regVal % 8 else w.op
    let pp66 := if w.pp = 102 then 1 else 0
    ∃ (rx rb : Nat) (lowByte : Bool) (tail : List Nat),
      immOk w.imm bnd.immBytes = true ∧
      (match w.digit with | some _ => bnd.reg = 0 | none => regLimOk w.regLim bnd.reg = true) ∧
      regVal < 16 ∧ rx < 2 ∧ rb < 2 ∧
      (match w.modKind with
        | .none => rx = 0 ∧ rb = (if w.plus then regVal / 8 else 0) ∧
            lowByte = (w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7) ∧ tail = []
        | .rm => regLimOk w.rmLim bnd.rm = true ∧ bnd.rm < 16 ∧
            (match w.same with | .none => True | .eqReg => bnd.rm = regVal | .neReg => bnd.rm ≠ regVal | .eqV => bnd.rm = bnd.v | .neV => bnd.rm ≠ bnd.v) ∧
            rx = 0 ∧ rb = (bnd.rm / 8) % 2 ∧
            lowByte = ((w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7) || (w.byte8 == .rm && 4 ≤ bnd.rm && bnd.rm ≤ 7)) ∧
            tail = [192 + (regVal % 8) * 8 + bnd.rm % 8]
        | .rip => bnd.ripBytes.length = 4 ∧ rx = 0 ∧ rb = 0 ∧
            lowByte = (w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7) ∧
            tail = ((regVal % 8) * 8 + 5) :: bnd.ripBytes
        | .mem => encodeMemTail (regVal % 8) bnd.base bnd.disp bnd.idx false w.scale8 = some (rx, rb, tail) ∧
            rx = 0 ∧ 1 ≤ tail.length ∧ lowByte = (w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7)
        | .memIdx => encodeMemTail (regVal % 8) bnd.base bnd.disp bnd.idx true w.scale8 = some (rx, rb, tail) ∧
            1 ≤ tail.length ∧ lowByte = (w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7)) ∧
      let rexVal := w.wbit * 8 + rr * 4 + rx * 2 + rb
      let hasRex := if rexVal ≠ 0 ∨ lowByte = true then 1 else 0
      let ppB := if pp66 = 1 then [102] else []
      let rexB := if hasRex = 1 then [64 + rexVal] else []
      let mpB := if w.map = 0 then [] else if w.map = 1 then [15] else if w.map = 2 then [15, 56] else [15, 58]
      let head := ppB ++ rexB ++ mpB
      let b := pre ++ (head ++ [opByte] ++ tail ++ bnd.immBytes) ++ suf
      let pos := pre.length + head.length + 1
      let info := opByte + w.map * 256 + rexVal * 1024 + hasRex * 16384 + pp66 * 32768
      enc = head ++ [opByte] ++ tail ++ bnd.immBytes ∧
      (info % 256 = opByte ∧ (info / 256) % 4 = w.map ∧ (info / 1024) % 2 = rb ∧
       (info / 2048) % 2 = rx ∧ (info / 4096) % 2 = rr ∧ (info / 8192) % 2 = w.wbit ∧
       (info / 16384) % 2 = hasRex ∧ info / 32768 = pp66) ∧
      decOne b pre.length =
        (if w.map = 0 then
          if pp66 ≠ 0 then 0
          else
            let r0 := decLegNomod b pre.length pos info
            if r0 ≠ 0 then r0
            else if pos ≥ b.length then 0
            else if w.wbit = 1 then
              if b.getD pos 0 / 64 = 3 then decLegW1Reg b pre.length pos info
              else decLegW1Mem b pre.length pos info
            else decLegW0M0 b pre.length pos info
        else if w.map = 2 ∨ w.map = 3 then decLegM23 b pre.length pos info
        else if pp66 = 0 then decLegM1P0 b pre.length pos info
        else decLegM1P66 b pre.length pos info) ∧
      pos - pre.length = head.length + 1 ∧
      (1 ≤ tail.length → b.getD pos 0 = tail.getD 0 0) ∧
      (∀ k, k < bnd.immBytes.length → b.getD (pos + tail.length + k) 0 = bnd.immBytes.getD k 0) ∧
      b.length - pos ≥ tail.length + bnd.immBytes.length := by
  rcases hop with ⟨hpp_cases, hmp_lt, hw_lt, hop_ok⟩
  rcases encodeWay_nonlit_inv (by rw [hk]; decide) he with ⟨hi, _, _, hreg_ok, _, rx, rb, lowByte, tail, hmk_ok, henc⟩
  rw [hk] at henc; dsimp only at henc
  let regVal := match w.digit with | some d => d | none => bnd.reg
  have hrv_lt : regVal < 16 := by
    unfold digitOkLeg at hdig; dsimp only [regVal]
    cases hd : w.digit <;> simp only [hd] at hreg_ok hdig ⊢
    · cases hrl : w.regLim <;> rw [hrl] at hreg_ok hdig <;> simp [regLimOk] at hreg_ok
      · omega
      · exact hreg_ok
      · exact (hdig rfl).elim
      · omega
      · omega
      · omega
    · omega
  have hrx_rb : rx < 2 ∧ rb < 2 := by
    cases hmk : w.modKind with
    | none =>
      rw [hmk] at hmk_ok; dsimp only at hmk_ok; rcases hmk_ok with ⟨hrx, hrb, _⟩
      have hrv' : (match w.digit with | some d => d | none => bnd.reg) < 16 := hrv_lt
      cases hd : w.digit <;> rw [hd] at hrb hrv' <;> dsimp only at hrb hrv' <;>
        cases hp : w.plus <;> rw [hp] at hrb <;> simp at hrb <;> omega
    | rm =>
      rw [hmk] at hmk_ok; dsimp only at hmk_ok; rcases hmk_ok with ⟨hrm_ok, _, hrx, hrb, _, _⟩
      have h16 : bnd.rm < 16 := by
        cases hrl : w.rmLim <;> rw [hrl] at hrm_ok hrm_ne <;> simp [regLimOk] at hrm_ok
        · omega
        · exact hrm_ok
        · exact (hrm_ne rfl).elim
        · omega
        · omega
        · omega
      omega
    | mem => rw [hmk] at hmk_ok; dsimp only at hmk_ok; have hmd := encodeMemTail_md_lt (by omega) hmk_ok.1; exact ⟨hmd.1, hmd.2.1⟩
    | memIdx => rw [hmk] at hmk_ok; dsimp only at hmk_ok; have hmd := encodeMemTail_md_lt (by omega) hmk_ok.1; exact ⟨hmd.1, hmd.2.1⟩
    | rip => rw [hmk] at hmk_ok; dsimp only at hmk_ok; rcases hmk_ok with ⟨_, _, hrx, hrb, _, _⟩; omega
  rcases hrx_rb with ⟨hrx_lt, hrb_lt⟩
  let rr := if w.plus then 0 else (regVal / 8) % 2
  have hrr_lt : rr < 2 := by dsimp only [rr]; cases w.plus <;> simp <;> omega
  let opByte := if w.plus then w.op + regVal % 8 else w.op
  have hop_lt : opByte < 256 := by
    dsimp only [opByte]; cases hp : w.plus <;> rw [hp] at hop_ok <;> simp at hop_ok ⊢ <;> omega
  let pp66 := if w.pp = 102 then 1 else 0
  let rexVal := w.wbit * 8 + rr * 4 + rx * 2 + rb
  let hasRex := if rexVal ≠ 0 ∨ lowByte = true then 1 else 0
  let ppB := if pp66 = 1 then [102] else []
  let rexB := if hasRex = 1 then [64 + rexVal] else []
  let mpB := if w.map = 0 then [] else if w.map = 1 then [15] else if w.map = 2 then [15, 56] else [15, 58]
  have henc' : enc = (ppB ++ rexB ++ mpB) ++ [opByte] ++ tail ++ bnd.immBytes := by
    have hpp_eq : (if (w.pp != 0) = true then [w.pp] else []) = ppB := by
      dsimp only [ppB, pp66]
      rcases hpp_cases with h0 | ⟨h102, _⟩
      · simp [h0]
      · simp [h102]
    have hrex_eq : (if (rexVal != 0 || lowByte) = true then [64 + rexVal] else []) = rexB := by
      dsimp only [rexB, hasRex]
      by_cases h : rexVal ≠ 0 ∨ lowByte = true
      · have hb : (rexVal != 0 || lowByte) = true := by
          rcases h with h1 | h2
          · simp [bne_iff_ne, h1]
          · simp [h2]
        simp [h, hb]
      · have hb : (rexVal != 0 || lowByte) = false := by
          cases lowByte <;> simp_all
        simp [h, hb]
    have hmp_eq : (if (w.map == 0) = true then [] else if (w.map == 1) = true then [15] else if (w.map == 2) = true then [15, 56] else [15, 58]) = mpB := by
      dsimp only [mpB]; by_cases h0 : w.map = 0 <;> by_cases h1 : w.map = 1 <;> by_cases h2 : w.map = 2 <;> simp [h0, h1, h2]
    change enc = (((if (w.pp != 0) = true then [w.pp] else []) ++
                   (if (rexVal != 0 || lowByte) = true then [64 + rexVal] else []) ++
                   (if (w.map == 0) = true then [] else if (w.map == 1) = true then [15] else if (w.map == 2) = true then [15, 56] else [15, 58])) ++
                  [opByte] ++ tail ++ bnd.immBytes) at henc
    rw [hpp_eq, hrex_eq, hmp_eq] at henc; exact henc
  have hno66 : pp66 = 0 → hasRex = 0 → w.map = 0 → opByte ≠ 102 := by
    intro _ _ hm0; dsimp only [opByte]; cases hp : w.plus <;> rw [hp] at hop_ok <;> simp at hop_ok ⊢
    · have := (hop_ok.2.1 hm0).1; omega
    · have := (hop_ok.2.2 (regVal % 8) (by omega)).1; omega
  have hnorex : hasRex = 0 → w.map = 0 → ¬(64 ≤ opByte ∧ opByte ≤ 79) := by
    intro _ hm0; dsimp only [opByte]; cases hp : w.plus <;> rw [hp] at hop_ok <;> simp at hop_ok ⊢
    · exact (hop_ok.2.1 hm0).2
    · exact (hop_ok.2.2 (regVal % 8) (by omega)).2
  have hno15 : w.map = 0 → opByte ≠ 15 := by
    intro hm0; dsimp only [opByte]; cases hp : w.plus <;> rw [hp] at hop_ok <;> simp at hop_ok ⊢
    · have := (hop_ok.2.1 hm0).1; omega
    · have := (hop_ok.2.2 (regVal % 8) (by omega)).1; omega
  have hno5658 : w.map = 1 → opByte ≠ 56 ∧ opByte ≠ 58 := by
    intro hm1; dsimp only [opByte]; cases hp : w.plus <;> rw [hp] at hop_ok <;> simp at hop_ok ⊢
    · exact ⟨(hop_ok.2.2 hm1).2.2.1, (hop_ok.2.2 hm1).2.2.2⟩
    · omega
  let head := ppB ++ rexB ++ mpB
  let b := pre ++ (head ++ [opByte] ++ tail ++ bnd.immBytes) ++ suf
  let pos := pre.length + head.length + 1
  have hget : ∀ c d x, b = pre ++ c ++ (x :: d) → b.getD (pre.length + c.length) 0 = x := by
    intro c d x hb; rw [hb]; exact getD_mid_split pre c d x
  have hnot_lit : decLit b pre.length = 0 ∧ b.getD pre.length 0 ≠ 98 ∧ b.getD pre.length 0 ≠ 196 ∧ b.getD pre.length 0 ≠ 197 := by
    by_cases hp1 : pp66 = 1
    · have hm_ge1 : w.map ≥ 1 := by
        rcases hpp_cases with h0 | ⟨_, hm⟩
        · simp [pp66, h0] at hp1
        · exact hm
      have hpp_e : ppB = [102] := by simp [ppB, hp1]
      have g0 : b.getD pre.length 0 = 102 := by
        simpa using hget [] (rexB ++ mpB ++ [opByte] ++ tail ++ bnd.immBytes ++ suf) 102 (by simp [b, head, hpp_e, List.append_assoc])
      by_cases hhr1 : hasRex = 1
      · have hre : rexB = [64 + rexVal] := by simp [rexB, hhr1]
        have g1 : b.getD (pre.length + 1) 0 = 64 + rexVal := by
          simpa using hget [102] (mpB ++ [opByte] ++ tail ++ bnd.immBytes ++ suf) (64 + rexVal) (by simp [b, head, hpp_e, hre, List.append_assoc])
        exact ⟨decLit_zero_of_102 g0 (by omega) (by omega) (by omega) (by omega), by omega, by omega, by omega⟩
      · have hre : rexB = [] := by simp [rexB, hhr1]
        have g1 : b.getD (pre.length + 1) 0 = 15 := by
          have : ∃ r, mpB = 15 :: r := by
            dsimp only [mpB]; by_cases hm1 : w.map = 1; · exact ⟨[], by simp [hm1]⟩
            by_cases hm2 : w.map = 2; · exact ⟨[56], by simp [hm1, hm2, show w.map ≠ 0 by omega]⟩
            exact ⟨[58], by simp [hm1, hm2, show w.map ≠ 0 by omega]⟩
          rcases this with ⟨r, hr⟩
          simpa using hget [102] (r ++ [opByte] ++ tail ++ bnd.immBytes ++ suf) 15 (by simp [b, head, hpp_e, hre, hr, List.append_assoc])
        have g2_ne : b.getD (pre.length + 2) 0 ≠ 31 := by
          by_cases hm1 : w.map = 1
          · have hmpe : mpB = [15] := by simp [mpB, hm1]
            have g2' : b.getD (pre.length + 2) 0 = opByte := by
              simpa using hget [102, 15] (tail ++ bnd.immBytes ++ suf) opByte (by simp [b, head, hpp_e, hre, hmpe, List.append_assoc])
            rw [g2']; dsimp only [opByte]; cases hp : w.plus <;> rw [hp] at hop_ok <;> simp at hop_ok ⊢
            · exact (hop_ok.2.2 hm1).2.1
            · omega
          · by_cases hm2 : w.map = 2
            · have hmpe : mpB = [15, 56] := by simp [mpB, hm2, show w.map ≠ 0 by omega]
              have g2' : b.getD (pre.length + 2) 0 = 56 := by
                simpa using hget [102, 15] (opByte :: (tail ++ bnd.immBytes ++ suf)) 56 (by simp [b, head, hpp_e, hre, hmpe, List.append_assoc])
              rw [g2']; decide
            · have hmpe : mpB = [15, 58] := by simp [mpB, hm1, hm2, show w.map ≠ 0 by omega]
              have g2' : b.getD (pre.length + 2) 0 = 58 := by
                simpa using hget [102, 15] (opByte :: (tail ++ bnd.immBytes ++ suf)) 58 (by simp [b, head, hpp_e, hre, hmpe, List.append_assoc])
              rw [g2']; decide
        exact ⟨decLit_zero_of_102 g0 (by omega) (by omega) (by omega) (fun _ => g2_ne), by omega, by omega, by omega⟩
    · have hpp_e : ppB = [] := by simp [ppB, hp1]
      by_cases hhr1 : hasRex = 1
      · have hre : rexB = [64 + rexVal] := by simp [rexB, hhr1]
        have g0 : b.getD pre.length 0 = 64 + rexVal := by
          simpa using hget [] (mpB ++ [opByte] ++ tail ++ bnd.immBytes ++ suf) (64 + rexVal) (by simp [b, head, hpp_e, hre, List.append_assoc])
        exact ⟨decLit_zero_of_first (by omega) (by omega) (by omega) (by omega) (by omega), by omega, by omega, by omega⟩
      · have hre : rexB = [] := by simp [rexB, hhr1]
        by_cases hm0 : w.map = 0
        · have hmpe : mpB = [] := by simp [mpB, hm0]
          have g0 : b.getD pre.length 0 = opByte := by
            simpa using hget [] (tail ++ bnd.immBytes ++ suf) opByte (by simp [b, head, hpp_e, hre, hmpe, List.append_assoc])
          have hbad : opByte ∉ [195, 144, 15, 243, 102, 98, 196, 197] := by
            dsimp only [opByte]; cases hp : w.plus <;> rw [hp] at hop_ok <;> simp at hop_ok ⊢
            · exact (hop_ok.2.1 hm0).1
            · exact (hop_ok.2.2 (regVal % 8) (by omega)).1
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hbad
          exact ⟨decLit_zero_of_first (by omega) (by omega) (by omega) (by omega) (by omega), by omega, by omega, by omega⟩
        · have g0 : b.getD pre.length 0 = 15 := by
            have : ∃ r, mpB = 15 :: r := by
              dsimp only [mpB]; by_cases hm1 : w.map = 1; · exact ⟨[], by simp [hm1]⟩
              by_cases hm2 : w.map = 2; · exact ⟨[56], by simp [hm0, hm1, hm2]⟩
              exact ⟨[58], by simp [hm0, hm1, hm2]⟩
            rcases this with ⟨r, hr⟩
            simpa using hget [] (r ++ [opByte] ++ tail ++ bnd.immBytes ++ suf) 15 (by simp [b, head, hpp_e, hre, hr, List.append_assoc])
          have g1_ne : b.getD (pre.length + 1) 0 ≠ 5 ∧ b.getD (pre.length + 1) 0 ≠ 31 := by
            by_cases hm1 : w.map = 1
            · have hmpe : mpB = [15] := by simp [mpB, hm1]
              have g1 : b.getD (pre.length + 1) 0 = opByte := by
                simpa using hget [15] (tail ++ bnd.immBytes ++ suf) opByte (by simp [b, head, hpp_e, hre, hmpe, List.append_assoc])
              rw [g1]; dsimp only [opByte]; cases hp : w.plus <;> rw [hp] at hop_ok <;> simp at hop_ok ⊢
              · exact ⟨(hop_ok.2.2 hm1).1, (hop_ok.2.2 hm1).2.1⟩
              · omega
            · by_cases hm2 : w.map = 2
              · have hmpe : mpB = [15, 56] := by simp [mpB, hm0, hm1, hm2]
                have g1 : b.getD (pre.length + 1) 0 = 56 := by
                  simpa using hget [15] (opByte :: (tail ++ bnd.immBytes ++ suf)) 56 (by simp [b, head, hpp_e, hre, hmpe, List.append_assoc])
                rw [g1]; decide
              · have hmpe : mpB = [15, 58] := by simp [mpB, hm0, hm1, hm2]
                have g1 : b.getD (pre.length + 1) 0 = 58 := by
                  simpa using hget [15] (opByte :: (tail ++ bnd.immBytes ++ suf)) 58 (by simp [b, head, hpp_e, hre, hmpe, List.append_assoc])
                rw [g1]; decide
          exact ⟨decLit_zero_of_15 g0 g1_ne.1 g1_ne.2, by rw [g0]; decide, by rw [g0]; decide, by rw [g0]; decide⟩
  have hstep := decLegacy_step (pre := pre) (suf := suf) (ppB := ppB) (rexB := rexB) (mpB := mpB)
    (tail := tail) (immB := bnd.immBytes) (pp66 := pp66) (hasRex := hasRex) (rexVal := rexVal)
    (mp := w.map) (opByte := opByte)
    (by dsimp only [pp66]; split <;> omega) (by dsimp only [hasRex]; split <;> omega)
    (by dsimp only [rexVal]; omega) hmp_lt
    (fun h => by
      dsimp only [hasRex] at h
      by_cases hc : rexVal ≠ 0 ∨ lowByte = true
      · simp [hc] at h
      · by_cases hrv : rexVal = 0
        · exact hrv
        · exact (hc (Or.inl hrv)).elim)
    rfl rfl rfl hop_lt hno66 hnorex hno15 hno5658
  have hdec1 : decOne b pre.length = decLegacy b pre.length :=
    decOne_leg_eq hnot_lit.1 (by simp [b, head]; omega) hnot_lit.2.1 hnot_lit.2.2.1 hnot_lit.2.2.2
  have hpos_eq : pre.length + (ppB.length + rexB.length + mpB.length + 1) = pos := by
    dsimp only [pos, head]; simp [List.length_append]; omega
  have hrv_w : rexVal / 8 = w.wbit := by dsimp only [rexVal]; omega
  have hu := legInfo_unpack (opByte := opByte) (mp := w.map) (rb := rb) (rx := rx) (rr := rr)
    (wbit := w.wbit) (hasRex := hasRex) (pp66 := pp66)
    hop_lt hmp_lt hrb_lt hrx_lt hrr_lt hw_lt (by dsimp only [hasRex]; split <;> omega) (by dsimp only [pp66]; split <;> omega)
  have gpos : 1 ≤ tail.length → b.getD pos 0 = tail.getD 0 0 := by
    intro ht; cases tail with
    | nil => simp at ht
    | cons t0 ts =>
      have h := hget (head ++ [opByte]) (ts ++ bnd.immBytes ++ suf) t0 (by simp [b, List.append_assoc])
      simpa [pos, List.length_append, Nat.add_assoc] using h
  have g_imm : ∀ k, k < bnd.immBytes.length → b.getD (pos + tail.length + k) 0 = bnd.immBytes.getD k 0 := by
    intro k hk'
    have hsp : b = (pre ++ head ++ [opByte] ++ tail) ++ bnd.immBytes ++ suf := by simp [b, List.append_assoc]
    have hidx : pos + tail.length + k = (pre ++ head ++ [opByte] ++ tail).length + k := by simp [pos]; omega
    rw [hsp, hidx, getD_append_mid (pre := pre ++ head ++ [opByte] ++ tail) (enc := bnd.immBytes) (suf := suf) hk',
        getD_eq_getElem hk']
  have hrem : b.length - pos ≥ tail.length + bnd.immBytes.length := by simp [b, pos]; omega
  refine ⟨rx, rb, lowByte, tail, hi, hreg_ok, hrv_lt, hrx_lt, hrb_lt, ?_, henc', hu, ?_, by omega, gpos, g_imm, hrem⟩
  · cases hmk : w.modKind with
    | none => rw [hmk] at hmk_ok; exact ⟨hmk_ok.1, hmk_ok.2.1, hmk_ok.2.2.1, hmk_ok.2.2.2.1⟩
    | rm =>
      rw [hmk] at hmk_ok; rcases hmk_ok with ⟨hrm_ok, hsm, hrx, hrb, hlb, htl⟩
      have h16 : bnd.rm < 16 := by
        cases hrl : w.rmLim <;> rw [hrl] at hrm_ok hrm_ne <;> simp [regLimOk] at hrm_ok
        · omega
        · exact hrm_ok
        · exact (hrm_ne rfl).elim
        · omega
        · omega
        · omega
      exact ⟨hrm_ok, h16, hsm, by omega, hrb, hlb, htl⟩
    | rip => rw [hmk] at hmk_ok; rcases hmk_ok with ⟨a, _, b, c, d, e⟩; exact ⟨a, b, c, d, e⟩
    | mem =>
      rw [hmk] at hmk_ok
      exact ⟨hmk_ok.1, encodeMemTail_rx_zero hmk_ok.1, (encodeMemTail_md_lt (by omega) hmk_ok.1).2.2.1, hmk_ok.2⟩
    | memIdx =>
      rw [hmk] at hmk_ok
      exact ⟨hmk_ok.1, (encodeMemTail_md_lt (by omega) hmk_ok.1).2.2.1, hmk_ok.2⟩
  · rw [hdec1]; dsimp only at hstep; rw [hpos_eq, hrv_w] at hstep; exact hstep

/-! ## All 21 `decLegNomod` ways complete -/

local macro "finish_leg_nomod" bnd:ident enc:ident pre:ident suf:ident he:ident : tactic => `(tactic| (
  dsimp only [wayAt, sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7] at *
  simp only [Nat.reduceDiv, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte] at *
  rcases leg_one_complete $bnd $enc $pre $suf rfl (by decide) (by unfold digitOkLeg; decide) (by unfold opOkLeg; decide) $he with
    ⟨rx, rb, lowByte, tail, hi, hreg_ok, hrv_lt, hrx_lt, hrb_lt, hmk_ok, henc,
     ⟨hu_op, hu_mp, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, hu_pp⟩, hdec, hblen, gpos, g_imm, hrem⟩
  dsimp only at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, show ¬((0 : Nat) = 102) by decide, show ¬((0 : Nat) ≠ 0) by decide] at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  subst henc
  have himm_len := immOk_len hi; dsimp only at himm_len
  (try (have hreg_b := regLimOk_bounds hreg_ok; dsimp only at hreg_b))
  rcases hmk_ok with ⟨hrx_eq, hrb_eq, hlb_eq, htl⟩
  subst hrx_eq; subst hrb_eq; subst htl
  simp only [show (Byte8Kind.none == Byte8Kind.reg) = false from rfl, Bool.false_and] at hlb_eq
  subst hlb_eq
  simp only [List.length_nil, Nat.zero_add] at hrem
  rw [hdec]
  (try (have himm_0 := len0_of_nil himm_len))
  apply eq_ite_ne_zero _ (packRes_ne_zero (by decide))
  unfold decLegNomod; dsimp only
  simp only [hblen, hu_op, hu_rb, hu_rx, hu_rr, hu_w, hu_hr]
  clear hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hi gpos g_imm
  (try rw [hreg_b] at hrem ⊢)
  simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, Bool.false_eq_true, or_false,
             ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hrem ⊢
  first
  | (step_ite; (try simp only [List.length_append, List.length_cons, List.length_nil])
     solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega)))
  | (by_cases hrbz : ($bnd).reg / 8 = 0 <;> focus (
       (try simp only [hrbz, Nat.zero_ne_one, ne_eq, not_true_eq_false, not_false_eq_true,
                       and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, ↓reduceIte] at hrem ⊢)
       (try simp only [List.length_append, List.length_cons, List.length_nil] at hrem ⊢)
       step_ite
       solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega))))))

private theorem leg_nomod_1 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 3, wayAt 8, wayAt 14, wayAt 19])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> finish_leg_nomod bnd enc pre suf he

private theorem leg_nomod_2 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 25, wayAt 34, wayAt 39, wayAt 52])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> finish_leg_nomod bnd enc pre suf he

private theorem leg_nomod_3 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 58, wayAt 66, wayAt 70, wayAt 71])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> finish_leg_nomod bnd enc pre suf he

private theorem leg_nomod_4 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 72, wayAt 75, wayAt 76, wayAt 77])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> finish_leg_nomod bnd enc pre suf he

private theorem leg_nomod_5 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 79, wayAt 81, wayAt 83, wayAt 85, wayAt 87])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> finish_leg_nomod bnd enc pre suf he

theorem leg_nomod_complete {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 3, wayAt 8, wayAt 14, wayAt 19, wayAt 25, wayAt 34, wayAt 39,
               wayAt 52, wayAt 58, wayAt 66, wayAt 70, wayAt 71, wayAt 72, wayAt 75,
               wayAt 76, wayAt 77, wayAt 79, wayAt 81, wayAt 83, wayAt 85, wayAt 87])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals solve
    | (apply leg_nomod_1 _ he; simp [h])
    | (apply leg_nomod_2 _ he; simp [h])
    | (apply leg_nomod_3 _ he; simp [h])
    | (apply leg_nomod_4 _ he; simp [h])
    | (apply leg_nomod_5 _ he; simp [h])

/-! ## All 27 `decLegW1Reg` ways complete -/

local macro "finish_leg_w1reg" bnd:ident enc:ident pre:ident suf:ident he:ident : tactic => `(tactic| (
  dsimp only [wayAt, sw0, sw1, sw2, sw3] at *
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
  subst hrx_eq; subst hrb_eq; subst hlb_eq
  have hmrm := mrm_rm_eq htl (by omega) (by omega)
  subst htl
  have gp0 := gpos (by simp)
  simp only [List.length_cons, List.length_nil] at hrem g_imm
  (try (have himm_ex := get_imm0_ex g_imm himm_len; simp only [Nat.zero_add] at himm_ex))
  rw [hdec, decLegNomod_zero (by rw [hu_op]; decide), iteF (by decide), iteF (by omega), gp0, iteT hmrm.1]
  unfold decLegW1Reg; dsimp only
  simp only [hblen, gp0, hu_op, hu_rb, hu_rx, hu_rr, hmrm.2.1, hmrm.2.2]
  clear hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hi gpos g_imm gp0 hmrm
  step_ite
  simp only [List.length_append, List.length_cons, List.length_nil]
  solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega))))

private theorem leg_w1reg_1 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 0, wayAt 1, wayAt 2, wayAt 5])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> finish_leg_w1reg bnd enc pre suf he

private theorem leg_w1reg_2 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 6, wayAt 7, wayAt 11, wayAt 12])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> finish_leg_w1reg bnd enc pre suf he

private theorem leg_w1reg_3 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 13, wayAt 16, wayAt 17, wayAt 18])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> finish_leg_w1reg bnd enc pre suf he

private theorem leg_w1reg_4 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 21, wayAt 22, wayAt 23, wayAt 24])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> finish_leg_w1reg bnd enc pre suf he

private theorem leg_w1reg_5a {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 26, wayAt 27])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> finish_leg_w1reg bnd enc pre suf he

private theorem leg_w1reg_5b {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 28, wayAt 29])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> finish_leg_w1reg bnd enc pre suf he

private theorem leg_w1reg_6 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 30, wayAt 31, wayAt 32, wayAt 33])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> finish_leg_w1reg bnd enc pre suf he

private theorem leg_w1reg_7 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 36, wayAt 37, wayAt 38])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> finish_leg_w1reg bnd enc pre suf he

theorem leg_w1reg_complete {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 0, wayAt 1, wayAt 2, wayAt 5, wayAt 6, wayAt 7, wayAt 11, wayAt 12,
               wayAt 13, wayAt 16, wayAt 17, wayAt 18, wayAt 21, wayAt 22, wayAt 23, wayAt 24,
               wayAt 26, wayAt 27, wayAt 28, wayAt 29, wayAt 30, wayAt 31, wayAt 32, wayAt 33,
               wayAt 36, wayAt 37, wayAt 38])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals solve
    | (apply leg_w1reg_1 _ he; simp [h])
    | (apply leg_w1reg_2 _ he; simp [h])
    | (apply leg_w1reg_3 _ he; simp [h])
    | (apply leg_w1reg_4 _ he; simp [h])
    | (apply leg_w1reg_5a _ he; simp [h])
    | (apply leg_w1reg_5b _ he; simp [h])
    | (apply leg_w1reg_6 _ he; simp [h])
    | (apply leg_w1reg_7 _ he; simp [h])

/-! ## All 10 `decLegW1Mem` ways complete -/

local macro "finish_leg_w1mem" bnd:ident enc:ident pre:ident suf:ident he:ident : tactic => `(tactic| (
  dsimp only [wayAt, sw0, sw1, sw2, sw3, sw4] at *
  simp only [Nat.reduceDiv, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte] at *
  rcases leg_one_complete $bnd $enc $pre $suf rfl (by decide) (by unfold digitOkLeg; decide) (by unfold opOkLeg; decide) $he with
    ⟨rx, rb, lowByte, tail, hi, hreg_ok, hrv_lt, hrx_lt, hrb_lt, hmk_ok, henc,
     ⟨hu_op, hu_mp, hu_rb, hu_rx, hu_rr, hu_w, hu_hr, hu_pp⟩, hdec, hblen, gpos, g_imm, hrem⟩
  dsimp only at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, show ¬((0 : Nat) = 102) by decide, show ¬((0 : Nat) ≠ 0) by decide] at hi hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hblen gpos g_imm hrem ⊢
  subst henc
  have himm_len := immOk_len hi; dsimp only at himm_len
  (try (have hreg_b := regLimOk_bounds hreg_ok; dsimp only at hreg_b))
  first
  | (rcases hmk_ok with ⟨hrip4, hrx_eq, hrb_eq, hlb_eq, htl⟩
     subst hrx_eq; subst hrb_eq
     have hmrm := mrm_rip_eq htl (by omega)
     subst htl
     have gp0 := gpos (by simp)
     simp only [List.length_cons, List.length_nil, hrip4] at hrem
     rw [hdec, decLegNomod_zero (by rw [hu_op]; decide), iteF (by decide), iteF (by omega), gp0, iteF (by omega)]
     unfold decLegW1Mem; dsimp only
     simp only [hblen, gp0, hu_op, hu_rb, hu_rx, hmrm.1, hmrm.2.2]
     clear hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hi gpos g_imm gp0 hmrm
     step_ite
     simp only [List.length_append, List.length_cons, List.length_nil, hrip4]
     solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega)))
  | (rcases hmk_ok with ⟨hmt, hrx_eq, htl_len, hlb_eq⟩
     subst hrx_eq
     have hmd := encodeMemTail_md_lt (by omega) hmt
     have gp0 := gpos htl_len
     rw [hdec, decLegNomod_zero (by rw [hu_op]; decide), iteF (by decide), iteF (by omega), gp0, iteF (by omega)]
     unfold decLegW1Mem; dsimp only
     simp only [hblen, gp0, hu_op, hu_rb, hu_rx]
     rw [leg_mem_parse_0 hmt (by omega)]
     have hmd_lt := hmd.2.2.2.1; have hmd_nrip := hmd.2.2.2.2
     clear hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hi gpos g_imm gp0 hmd hmt
     step_ite
     simp only [List.length_append, List.length_cons, List.length_nil]
     solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega)))
  | (rcases hmk_ok with ⟨hmt, htl_len, hlb_eq⟩
     have hmd := encodeMemTail_md_lt (by omega) hmt
     have gp0 := gpos htl_len
     rw [hdec, decLegNomod_zero (by rw [hu_op]; decide), iteF (by decide), iteF (by omega), gp0, iteF (by omega)]
     unfold decLegW1Mem; dsimp only
     simp only [hblen, gp0, hu_op, hu_rb, hu_rx]
     rw [(leg_mem_parse_1 hmt (by omega)).1, (leg_mem_parse_1 hmt (by omega)).2]
     have hmd_lt := hmd.2.2.2.1; have hmd_nrip := hmd.2.2.2.2
     clear hu_op hu_mp hu_rb hu_rx hu_rr hu_w hu_hr hu_pp hdec hi gpos g_imm gp0 hmd hmt
     step_ite
     simp only [List.length_append, List.length_cons, List.length_nil]
     solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega)))))

private theorem leg_w1mem_1 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 4, wayAt 9, wayAt 15, wayAt 20, wayAt 35])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> finish_leg_w1mem bnd enc pre suf he

private theorem leg_w1mem_2 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 40, wayAt 41, wayAt 48, wayAt 49, wayAt 50])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> finish_leg_w1mem bnd enc pre suf he

theorem leg_w1mem_complete {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 4, wayAt 9, wayAt 15, wayAt 20, wayAt 35, wayAt 40, wayAt 41, wayAt 48, wayAt 49, wayAt 50])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | h | h | h | h | h | h | h | h | h
  all_goals solve
    | (apply leg_w1mem_1 _ he; simp [h])
    | (apply leg_w1mem_2 _ he; simp [h])

end X86Tab
