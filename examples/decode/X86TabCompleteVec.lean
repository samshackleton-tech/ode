import X86TabComplete

/-!
Completeness of `decOne` across all 18 Literal ways, all 26 EVEX ways, and all 27 VEX ways,
plus the universal non-literal `encodeWay_nonlit_inv` inverter reused by Legacy completeness.
-/

namespace X86Tab

theorem iteT {P : Prop} [Decidable P] {α : Type} {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left h

theorem iteF {P : Prop} [Decidable P] {α : Type} {a b : α} (h : ¬P) :
    (if P then a else b) = b := ite_eq_right h

macro "step_ite" : tactic =>
  `(tactic| repeat' (first
    | (rw [iteT]; rotate_left 1; focus (first | rfl | trivial | decide | ((try simp only [and_true, true_and, or_false, false_or]); omega)))
    | (rw [iteF]; rotate_left 1; focus (first | decide | ((try simp only [and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or]); omega)))))

private theorem getD_pre_lit {pre suf l : List Nat} {k : Nat} (hk : k < l.length) :
    (pre ++ l ++ suf).getD (pre.length + k) 0 = l[k] :=
  getD_append_mid (pre := pre) (enc := l) (suf := suf) hk

private theorem getD_pre_lit0 {pre suf l : List Nat} (h : 0 < l.length) :
    (pre ++ l ++ suf).getD pre.length 0 = l[0] :=
  getD_append_zero (pre := pre) (enc := l) (suf := suf) h

private theorem lit_encode_inv {w : TabWay} {bnd : InstBind} {enc : List Nat}
    (hk : w.kind = .lit) (he : encodeWay w bnd = some enc) : enc = w.lit := by
  unfold encodeWay at he; rw [hk] at he; dsimp only at he
  split at he
  · injection he with h; exact h.symm
  · cases he

private theorem isNopTail9_yes {pre p suf : List Nat} :
    isNopTail9 (pre ++ (p ++ [46, 15, 31, 132, 0, 0, 0, 0, 0]) ++ suf) (pre.length + p.length) = 1 := by
  have hsp : pre ++ (p ++ [46, 15, 31, 132, 0, 0, 0, 0, 0]) ++ suf =
      (pre ++ p) ++ [46, 15, 31, 132, 0, 0, 0, 0, 0] ++ suf := by simp [List.append_assoc]
  have hpl : pre.length + p.length = (pre ++ p).length := by simp
  rw [hsp, hpl]; unfold isNopTail9
  rw [getD_append_zero (by decide),
      getD_append_mid (k := 1) (by decide), getD_append_mid (k := 2) (by decide),
      getD_append_mid (k := 3) (by decide), getD_append_mid (k := 4) (by decide),
      getD_append_mid (k := 5) (by decide), getD_append_mid (k := 6) (by decide),
      getD_append_mid (k := 7) (by decide), getD_append_mid (k := 8) (by decide)]
  rw [iteT (by simp; omega)]

private theorem isNopTail9_no {b : List Nat} {pos : Nat} (h : b.getD pos 0 ≠ 46) :
    isNopTail9 b pos = 0 := by
  unfold isNopTail9; rw [iteF (fun hc => h hc.2.1)]

private theorem decOne_of_decLit {b : List Nat} {at_ rid wid n : Nat}
    (hr : rid ≥ 1) (h : decLit b at_ = packRes rid wid 0 n) :
    decOne b at_ = packRes rid wid 0 n := by
  unfold decOne; rw [h, iteT (by unfold packRes; omega)]

/-! ## All 18 Literal ways complete -/

theorem lit_complete_way {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 73, wayAt 74, wayAt 89, wayAt 90, wayAt 91, wayAt 92, wayAt 93, wayAt 94,
               wayAt 95, wayAt 96, wayAt 97, wayAt 98, wayAt 99, wayAt 100, wayAt 101, wayAt 102,
               wayAt 103, wayAt 104])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (
    have henc := lit_encode_inv rfl he; subst henc
    simp only [wayAt, sw6, sw7, sw8, Nat.reduceDiv, Nat.reduceMod, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    apply decOne_of_decLit (by decide)
    unfold decLit; dsimp only
    try rw [getD_pre_lit0 (by decide)]
    try rw [getD_pre_lit (k := 1) (by decide)]
    try rw [getD_pre_lit (k := 2) (by decide)]
    try rw [getD_pre_lit (k := 3) (by decide)]
    try rw [getD_pre_lit (k := 4) (by decide)]
    try rw [getD_pre_lit (k := 5) (by decide)]
    try rw [getD_pre_lit (k := 6) (by decide)]
    try rw [getD_pre_lit (k := 7) (by decide)]
    try rw [getD_pre_lit (k := 8) (by decide)]
    simp only [List.length_append, List.length_cons, List.length_nil,
      List.getElem_cons_zero, List.getElem_cons_succ, Nat.reduceAdd]
    step_ite
    try rfl)
  all_goals (
    unfold decLit66; dsimp only
    try rw [getD_pre_lit0 (by decide)]
    try rw [getD_pre_lit (k := 1) (by decide)]
    try rw [getD_pre_lit (k := 2) (by decide)]
    try rw [getD_pre_lit (k := 3) (by decide)]
    try rw [getD_pre_lit (k := 4) (by decide)]
    try rw [getD_pre_lit (k := 5) (by decide)]
    try rw [getD_pre_lit (k := 6) (by decide)]
    try rw [getD_pre_lit (k := 7) (by decide)]
    try rw [getD_pre_lit (k := 8) (by decide)]
    simp only [List.length_append, List.length_cons, List.length_nil,
      List.getElem_cons_zero, List.getElem_cons_succ]
    try (rw [isNopTail9_no (by rw [getD_pre_lit (k := 1) (by decide)]; decide)])
    try (rw [isNopTail9_no (by rw [getD_pre_lit (k := 2) (by decide)]; decide)])
    try (rw [isNopTail9_no (by rw [getD_pre_lit (k := 3) (by decide)]; decide)])
    try (rw [isNopTail9_no (by rw [getD_pre_lit (k := 4) (by decide)]; decide)])
    try (rw [isNopTail9_no (by rw [getD_pre_lit (k := 5) (by decide)]; decide)])
    try (have hnt := isNopTail9_yes (pre := pre) (p := [102]) (suf := suf);
         simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hnt; rw [hnt])
    try (have hnt := isNopTail9_yes (pre := pre) (p := [102, 102]) (suf := suf);
         simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hnt; rw [hnt])
    try (have hnt := isNopTail9_yes (pre := pre) (p := [102, 102, 102]) (suf := suf);
         simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hnt; rw [hnt])
    try (have hnt := isNopTail9_yes (pre := pre) (p := [102, 102, 102, 102]) (suf := suf);
         simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hnt; rw [hnt])
    try (have hnt := isNopTail9_yes (pre := pre) (p := [102, 102, 102, 102, 102]) (suf := suf);
         simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hnt; rw [hnt])
    try (have hnt := isNopTail9_yes (pre := pre) (p := [102, 102, 102, 102, 102, 102]) (suf := suf);
         simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hnt; rw [hnt])
    step_ite)

/-! ## Universal non-literal `encodeWay` inverter (EVEX, VEX, and Legacy) -/

theorem if_not_none_some {c : Bool} {α : Type} {e : Option α} {x : α}
    (h : (if !c then none else e) = some x) : c = true ∧ e = some x := by
  cases c with | false => cases h | true => exact ⟨rfl, h⟩

theorem if_none_some {c : Bool} {α : Type} {e : Option α} {x : α}
    (h : (if c then none else e) = some x) : c = false ∧ e = some x := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩

private theorem or5_false {a b c d e : Bool} (h : (a || b || c || d || e) = false) :
    a = false ∧ b = false ∧ c = false ∧ d = false ∧ e = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp at h ⊢

private theorem or6_false {a b c d e f : Bool} (h : (a || b || c || d || e || f) = false) :
    a = false ∧ b = false ∧ c = false ∧ d = false ∧ e = false ∧ f = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp at h ⊢

private def tailResOf (w : TabWay) (bnd : InstBind) : Option (Nat × Nat × Bool × List Nat) :=
  let regVal := match w.digit with | some d => d | none => bnd.reg
  let reg3 := regVal % 8
  let lowByte0 := w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7
  match w.modKind with
  | .none =>
    if bnd.rm != 0 || bnd.base != 0 || bnd.idx != 0 || bnd.disp != 0 || !bnd.ripBytes.isEmpty then none
    else some (0, if w.plus then regVal / 8 else 0, lowByte0, [])
  | .rm =>
    if !regLimOk w.rmLim bnd.rm || bnd.base != 0 || bnd.idx != 0 || bnd.disp != 0 || !bnd.ripBytes.isEmpty then none
    else
      let sameOk :=
        match w.same with
        | .none => true
        | .eqReg => bnd.rm == regVal
        | .neReg => bnd.rm != regVal
        | .eqV => bnd.rm == bnd.v
        | .neV => bnd.rm != bnd.v
      if !sameOk then none
      else
        let lb := lowByte0 || (w.byte8 == .rm && 4 ≤ bnd.rm && bnd.rm ≤ 7)
        some (bnd.rm / 16, (bnd.rm / 8) % 2, lb, [192 + reg3 * 8 + bnd.rm % 8])
  | .rip =>
    if bnd.rm != 0 || bnd.base != 0 || bnd.idx != 0 || bnd.disp != 0 || bnd.ripBytes.length != 4 || !bytesValid bnd.ripBytes then none
    else some (0, 0, lowByte0, (reg3 * 8 + 5) :: bnd.ripBytes)
  | .mem =>
    if bnd.rm != 0 || !bnd.ripBytes.isEmpty then none
    else match encodeMemTail reg3 bnd.base bnd.disp bnd.idx false w.scale8 with
      | none => none
      | some (rx, rb, ts) => some (rx, rb, lowByte0, ts)
  | .memIdx =>
    if bnd.rm != 0 || !bnd.ripBytes.isEmpty then none
    else match encodeMemTail reg3 bnd.base bnd.disp bnd.idx true w.scale8 with
      | none => none
      | some (rx, rb, ts) => some (rx, rb, lowByte0, ts)

private theorem tailResOf_inv {w : TabWay} {bnd : InstBind} {rx rb : Nat} {lowByte : Bool} {tail : List Nat}
    (h : tailResOf w bnd = some (rx, rb, lowByte, tail)) :
    let regVal := match w.digit with | some d => d | none => bnd.reg
    match w.modKind with
    | .none => rx = 0 ∧ rb = (if w.plus then regVal / 8 else 0) ∧
        lowByte = (w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7) ∧ tail = [] ∧
        bnd.rm = 0 ∧ bnd.base = 0 ∧ bnd.idx = 0 ∧ bnd.disp = 0 ∧ bnd.ripBytes = []
    | .rm => regLimOk w.rmLim bnd.rm = true ∧
        (match w.same with
         | .none => True | .eqReg => bnd.rm = regVal | .neReg => bnd.rm ≠ regVal
         | .eqV => bnd.rm = bnd.v | .neV => bnd.rm ≠ bnd.v) ∧
        rx = bnd.rm / 16 ∧ rb = (bnd.rm / 8) % 2 ∧
        lowByte = ((w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7) || (w.byte8 == .rm && 4 ≤ bnd.rm && bnd.rm ≤ 7)) ∧
        tail = [192 + (regVal % 8) * 8 + bnd.rm % 8]
    | .rip => bnd.ripBytes.length = 4 ∧ bytesValid bnd.ripBytes = true ∧ rx = 0 ∧ rb = 0 ∧
        lowByte = (w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7) ∧
        tail = ((regVal % 8) * 8 + 5) :: bnd.ripBytes
    | .mem => encodeMemTail (regVal % 8) bnd.base bnd.disp bnd.idx false w.scale8 = some (rx, rb, tail) ∧
        lowByte = (w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7)
    | .memIdx => encodeMemTail (regVal % 8) bnd.base bnd.disp bnd.idx true w.scale8 = some (rx, rb, tail) ∧
        lowByte = (w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7) := by
  unfold tailResOf at h
  cases hmk : w.modKind with
  | none =>
    rw [hmk] at h; dsimp only at h
    rcases if_none_some h with ⟨h0, h⟩
    injection h with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rcases or5_false h0 with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨rfl, rfl, rfl, rfl, bne_eq_false_iff_eq.mp h1, bne_eq_false_iff_eq.mp h2,
            bne_eq_false_iff_eq.mp h3, bne_eq_false_iff_eq.mp h4, ?_⟩
    cases hr : bnd.ripBytes with | nil => rfl | cons x xs => simp [hr] at h5
  | rm =>
    rw [hmk] at h; dsimp only at h
    rcases if_none_some h with ⟨h0, h⟩
    rcases if_not_none_some h with ⟨hsm, h⟩
    injection h with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hrml : regLimOk w.rmLim bnd.rm = true := by
      have h1 := (or5_false h0).1; cases h' : regLimOk w.rmLim bnd.rm <;> simp [h'] at h1; rfl
    refine ⟨hrml, ?_, rfl, rfl, rfl, rfl⟩
    cases hs : w.same with
    | none => trivial
    | eqReg => rw [hs] at hsm; exact beq_iff_eq.mp hsm
    | neReg => rw [hs] at hsm; exact bne_iff_ne.mp hsm
    | eqV => rw [hs] at hsm; exact beq_iff_eq.mp hsm
    | neV => rw [hs] at hsm; exact bne_iff_ne.mp hsm
  | mem =>
    rw [hmk] at h; dsimp only at h
    rcases if_none_some h with ⟨_, h⟩
    cases hemt : encodeMemTail ((match w.digit with | some d => d | none => bnd.reg) % 8) bnd.base bnd.disp bnd.idx false w.scale8 with
    | none => rw [hemt] at h; cases h
    | some v =>
      rcases v with ⟨rx', rb', ts⟩
      rw [hemt] at h; injection h with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨hemt, rfl⟩
  | memIdx =>
    rw [hmk] at h; dsimp only at h
    rcases if_none_some h with ⟨_, h⟩
    cases hemt : encodeMemTail ((match w.digit with | some d => d | none => bnd.reg) % 8) bnd.base bnd.disp bnd.idx true w.scale8 with
    | none => rw [hemt] at h; cases h
    | some v =>
      rcases v with ⟨rx', rb', ts⟩
      rw [hemt] at h; injection h with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨hemt, rfl⟩
  | rip =>
    rw [hmk] at h; dsimp only at h
    rcases if_none_some h with ⟨h0, h⟩
    injection h with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rcases or6_false h0 with ⟨_, _, _, _, h5, h6⟩
    exact ⟨bne_eq_false_iff_eq.mp h5, by cases h' : bytesValid bnd.ripBytes <;> simp [h'] at h6; rfl, rfl, rfl, rfl, rfl⟩

theorem encodeWay_nonlit_inv {w : TabWay} {bnd : InstBind} {enc : List Nat}
    (hnl : w.kind ≠ .lit) (he : encodeWay w bnd = some enc) :
    immOk w.imm bnd.immBytes = true ∧
    (if w.hasK then 1 ≤ bnd.k ∧ bnd.k < 8 else bnd.k = 0) ∧
    (if w.hasV then bnd.v < (if w.kind == .evex then 32 else 16) else bnd.v = 0) ∧
    (let regVal := match w.digit with | some d => d | none => bnd.reg
     (match w.digit with | some _ => bnd.reg = 0 | none => regLimOk w.regLim bnd.reg = true) ∧
     (w.plus = true → bnd.rm = 0 ∧ bnd.base = 0 ∧ bnd.idx = 0 ∧ bnd.disp = 0 ∧ bnd.ripBytes = []) ∧
     ∃ (rx rb : Nat) (lowByte : Bool) (tail : List Nat),
       (match w.modKind with
        | .none => rx = 0 ∧ rb = (if w.plus then regVal / 8 else 0) ∧
            lowByte = (w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7) ∧ tail = [] ∧
            bnd.rm = 0 ∧ bnd.base = 0 ∧ bnd.idx = 0 ∧ bnd.disp = 0 ∧ bnd.ripBytes = []
        | .rm => regLimOk w.rmLim bnd.rm = true ∧
            (match w.same with
             | .none => True | .eqReg => bnd.rm = regVal | .neReg => bnd.rm ≠ regVal
             | .eqV => bnd.rm = bnd.v | .neV => bnd.rm ≠ bnd.v) ∧
            rx = bnd.rm / 16 ∧ rb = (bnd.rm / 8) % 2 ∧
            lowByte = ((w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7) || (w.byte8 == .rm && 4 ≤ bnd.rm && bnd.rm ≤ 7)) ∧
            tail = [192 + (regVal % 8) * 8 + bnd.rm % 8]
        | .rip => bnd.ripBytes.length = 4 ∧ bytesValid bnd.ripBytes = true ∧ rx = 0 ∧ rb = 0 ∧
            lowByte = (w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7) ∧
            tail = ((regVal % 8) * 8 + 5) :: bnd.ripBytes
        | .mem => encodeMemTail (regVal % 8) bnd.base bnd.disp bnd.idx false w.scale8 = some (rx, rb, tail) ∧
            lowByte = (w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7)
        | .memIdx => encodeMemTail (regVal % 8) bnd.base bnd.disp bnd.idx true w.scale8 = some (rx, rb, tail) ∧
            lowByte = (w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7)) ∧
       let rr := if w.plus then 0 else (regVal / 8) % 2
       let r2 := if w.plus then 0 else regVal / 16
       let opByte := if w.plus then w.op + regVal % 8 else w.op
       let head : List Nat :=
         match w.kind with
         | .lit => []
         | .leg =>
           let ppB := if w.pp != 0 then [w.pp] else []
           let rexVal := w.wbit * 8 + rr * 4 + rx * 2 + rb
           let rexB := if rexVal != 0 || lowByte then [64 + rexVal] else []
           let mpB :=
             if w.map == 0 then []
             else if w.map == 1 then [15]
             else if w.map == 2 then [15, 56]
             else [15, 58]
           ppB ++ rexB ++ mpB
         | .vex =>
           let last := (15 - bnd.v % 16) * 8 + w.lbit * 4 + w.pp
           if rx == 0 && rb == 0 && w.wbit == 0 && w.map == 1 then
             [197, (1 - rr) * 128 + last]
           else
             [196, (1 - rr) * 128 + (1 - rx) * 64 + (1 - rb) * 32 + w.map, w.wbit * 128 + last]
         | .evex =>
           let p0 := (1 - rr) * 128 + (1 - rx) * 64 + (1 - rb) * 32 + (1 - r2) * 16 + w.map
           let p1 := w.wbit * 128 + (15 - bnd.v % 16) * 8 + 4 + w.pp
           let p2 := w.lbit * 32 + (1 - bnd.v / 16) * 8 + bnd.k
           [98, p0, p1, p2]
       enc = head ++ [opByte] ++ tail ++ bnd.immBytes) := by
  unfold encodeWay at he
  cases hk : w.kind
  · exact (hnl hk).elim
  all_goals
    rw [hk] at he; dsimp only at he
    rcases if_not_none_some he with ⟨hi', he⟩
    rcases if_none_some he with ⟨hk1, he⟩
    rcases if_none_some he with ⟨hk2, he⟩
    rcases if_none_some he with ⟨hv1, he⟩
    rcases if_none_some he with ⟨hv2, he⟩
    rcases if_not_none_some he with ⟨hreg, he⟩
    rcases if_none_some he with ⟨hplus, he⟩
    have hk' : if w.hasK then 1 ≤ bnd.k ∧ bnd.k < 8 else bnd.k = 0 := by
      cases hhk : w.hasK <;> rw [hhk] at hk1 hk2
      · simp only [Bool.false_eq_true, ↓reduceIte]; simp only [Bool.not_false, Bool.true_and] at hk2; exact bne_eq_false_iff_eq.mp hk2
      · simp only [↓reduceIte]; simp only [Bool.true_and, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hk1; omega
    have hv' : if w.hasV then bnd.v < (if w.kind == .evex then 32 else 16) else bnd.v = 0 := by
      rw [hk]; cases hhv : w.hasV <;> rw [hhv] at hv1 hv2
      · simp only [Bool.false_eq_true, ↓reduceIte]; simp only [Bool.not_false, Bool.true_and] at hv2; exact bne_eq_false_iff_eq.mp hv2
      · simp only [↓reduceIte]; simp only [Bool.true_and, decide_eq_false_iff_not] at hv1; omega
    rw [hk] at hv'
    have hreg' : match w.digit with | some _ => bnd.reg = 0 | none => regLimOk w.regLim bnd.reg = true := by
      cases hd : w.digit <;> rw [hd] at hreg <;> dsimp only at hreg ⊢
      · exact hreg
      · exact beq_iff_eq.mp hreg
    have hplus' : w.plus = true → bnd.rm = 0 ∧ bnd.base = 0 ∧ bnd.idx = 0 ∧ bnd.disp = 0 ∧ bnd.ripBytes = [] := by
      intro hp; rw [hp] at hplus; simp only [Bool.true_and] at hplus
      rcases or5_false hplus with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨bne_eq_false_iff_eq.mp h1, bne_eq_false_iff_eq.mp h2, bne_eq_false_iff_eq.mp h3, bne_eq_false_iff_eq.mp h4, ?_⟩
      cases hr : bnd.ripBytes with | nil => rfl | cons x xs => simp [hr] at h5
    change (match tailResOf w bnd with | none => none | some (rx, rb, lowByte, tail) => _) = some enc at he
    cases htr : tailResOf w bnd with
    | none => rw [htr] at he; cases he
    | some v =>
      rcases v with ⟨rx, rb, lowByte, tail⟩
      rw [htr] at he; dsimp only at he; injection he with he
      exact ⟨hi', hk', hv', hreg', hplus', rx, rb, lowByte, tail, tailResOf_inv htr, he.symm⟩

/-! ## All 26 EVEX ways complete (split into 4 fast groups of 6-7 ways) -/

private theorem evex_mem_parse {pre suf tail immB : List Nat} {p0 p1 p2 op reg3 base disp idx rx rb mode : Nat}
    (hm : mode < 5) (hmt : encodeMemTail reg3 base disp idx (modeHasIdx mode) (modeScale mode) = some (rx, rb, tail))
    (hreg : reg3 < 8) :
    let b := pre ++ ([98, p0, p1, p2, op] ++ tail ++ immB) ++ suf
    parseMem b (pre.length + 5) (tail.getD 0 0) rx mode = tail.length ∧
    (modeHasIdx mode = true → parseMem b (pre.length + 5) (tail.getD 0 0) rx (mode - 1) = 0) := by
  intro b
  have hsp : b = (pre ++ [98, p0, p1, p2, op]) ++ tail ++ (immB ++ suf) := by simp [b, List.append_assoc]
  have hpos : pre.length + 5 = (pre ++ [98, p0, p1, p2, op]).length := by simp
  obtain ⟨mrm, rest, htail_eq, _, _, _, _, hpm1, hpm2⟩ :=
    parseMem_complete (pre := pre ++ [98, p0, p1, p2, op]) (suf := immB ++ suf) hreg hm hmt
  subst htail_eq; rw [hsp, hpos]; exact ⟨hpm1, hpm2⟩

private theorem evex_mem_parse_any {pre suf tail immB : List Nat} {p0 p1 p2 op reg3 base disp idx rx rb : Nat}
    {hasIdx : Bool} {scale8 : Nat}
    (hmt : encodeMemTail reg3 base disp idx hasIdx scale8 = some (rx, rb, tail)) (hreg : reg3 < 8) :
    let b := pre ++ ([98, p0, p1, p2, op] ++ tail ++ immB) ++ suf
    if hasIdx = false ∧ scale8 = 4 then
      parseMem b (pre.length + 5) (tail.getD 0 0) rx 2 = tail.length
    else if hasIdx = false ∧ scale8 = 64 then
      parseMem b (pre.length + 5) (tail.getD 0 0) rx 3 = tail.length
    else if hasIdx = true ∧ scale8 = 64 then
      parseMem b (pre.length + 5) (tail.getD 0 0) rx 4 = tail.length ∧
      parseMem b (pre.length + 5) (tail.getD 0 0) rx 3 = 0
    else True := by
  by_cases h1 : hasIdx = false ∧ scale8 = 4
  · rcases h1 with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; exact (evex_mem_parse (mode := 2) (by decide) hmt hreg).1
  · rw [iteF h1]
    by_cases h2 : hasIdx = false ∧ scale8 = 64
    · rcases h2 with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; exact (evex_mem_parse (mode := 3) (by decide) hmt hreg).1
    · rw [iteF h2]
      by_cases h3 : hasIdx = true ∧ scale8 = 64
      · rcases h3 with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
        exact ⟨(evex_mem_parse (mode := 4) (by decide) hmt hreg).1, (evex_mem_parse (mode := 4) (by decide) hmt hreg).2 rfl⟩
      · rw [iteF h3]; trivial

private def digitOkEvex (w : TabWay) : Prop :=
  match w.digit with | some d => d < 8 | none => w.regLim ≠ .none

private theorem evex_setup {w : TabWay} {bnd : InstBind} {enc : List Nat}
    (hk : w.kind = .evex) (hplus : w.plus = false) (hmk_ne : w.modKind ≠ .none)
    (hdig_lt : digitOkEvex w)
    (he : encodeWay w bnd = some enc) :
    let regVal := match w.digit with | some d => d | none => bnd.reg
    immOk w.imm bnd.immBytes = true ∧
    (if w.hasK then 1 ≤ bnd.k ∧ bnd.k < 8 else bnd.k = 0) ∧
    (if w.hasV then bnd.v < 32 else bnd.v = 0) ∧
    (match w.digit with | some _ => bnd.reg = 0 | none => regLimOk w.regLim bnd.reg = true) ∧
    regVal < 32 ∧ bnd.v < 32 ∧ bnd.k < 8 ∧
    ∃ (rx rb : Nat) (lowByte : Bool) (tail : List Nat),
      rx < 2 ∧ rb < 2 ∧ 1 ≤ tail.length ∧
      (match w.modKind with
        | .none => False
        | .rm => regLimOk w.rmLim bnd.rm = true ∧
            (match w.same with | .none => True | .eqReg => bnd.rm = regVal | .neReg => bnd.rm ≠ regVal | .eqV => bnd.rm = bnd.v | .neV => bnd.rm ≠ bnd.v) ∧
            rx = bnd.rm / 16 ∧ rb = (bnd.rm / 8) % 2 ∧
            lowByte = ((w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7) || (w.byte8 == .rm && 4 ≤ bnd.rm && bnd.rm ≤ 7)) ∧
            tail = [192 + (regVal % 8) * 8 + bnd.rm % 8]
        | .rip => bnd.ripBytes.length = 4 ∧ bytesValid bnd.ripBytes = true ∧ rx = 0 ∧ rb = 0 ∧
            lowByte = (w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7) ∧
            tail = ((regVal % 8) * 8 + 5) :: bnd.ripBytes
        | .mem => encodeMemTail (regVal % 8) bnd.base bnd.disp bnd.idx false w.scale8 = some (rx, rb, tail) ∧
            lowByte = (w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7)
        | .memIdx => encodeMemTail (regVal % 8) bnd.base bnd.disp bnd.idx true w.scale8 = some (rx, rb, tail) ∧
            lowByte = (w.byte8 == .reg && 4 ≤ regVal && regVal ≤ 7)) ∧
      let p0 := (1 - (regVal / 8) % 2) * 128 + (1 - rx) * 64 + (1 - rb) * 32 + (1 - regVal / 16) * 16 + w.map
      let p1 := w.wbit * 128 + (15 - bnd.v % 16) * 8 + 4 + w.pp
      let p2 := w.lbit * 32 + (1 - bnd.v / 16) * 8 + bnd.k
      enc = [98, p0, p1, p2, w.op] ++ tail ++ bnd.immBytes := by
  rcases encodeWay_nonlit_inv (by rw [hk]; decide) he with ⟨hi, hk_ok, hv_ok, hreg_ok, _, rx, rb, lowByte, tail, hmk_ok, henc⟩
  rw [hk] at hv_ok henc; rw [hplus] at henc; dsimp only at hv_ok henc
  simp only [Bool.false_eq_true, ↓reduceIte, show (PrefixKind.evex == PrefixKind.evex) = true from rfl] at hv_ok henc
  have hrv_lt : (match w.digit with | some d => d | none => bnd.reg) < 32 := by
    unfold digitOkEvex at hdig_lt
    cases hd : w.digit <;> simp only [hd] at hreg_ok hdig_lt ⊢
    · cases hrl : w.regLim <;> rw [hrl] at hreg_ok hdig_lt <;> simp [regLimOk] at hreg_ok <;> omega
    · omega
  have hv_lt : bnd.v < 32 := by cases hhv : w.hasV <;> simp only [hhv, Bool.false_eq_true, ↓reduceIte] at hv_ok <;> omega
  have hk_lt : bnd.k < 8 := by cases hhk : w.hasK <;> simp only [hhk, Bool.false_eq_true, ↓reduceIte] at hk_ok <;> omega
  refine ⟨hi, hk_ok, hv_ok, hreg_ok, hrv_lt, hv_lt, hk_lt, rx, rb, lowByte, tail, ?_, ?_, ?_, ?_, ?_⟩
  · cases hmk : w.modKind with
    | none => exact (hmk_ne hmk).elim
    | rm => rw [hmk] at hmk_ok; dsimp only at hmk_ok; rcases hmk_ok with ⟨hrm_ok, _, hrx, _, _, _⟩; have h32 : bnd.rm < 32 := by { cases hrl : w.rmLim <;> rw [hrl] at hrm_ok <;> simp [regLimOk] at hrm_ok <;> omega }; omega
    | mem => rw [hmk] at hmk_ok; dsimp only at hmk_ok; exact (encodeMemTail_md_lt (by omega) hmk_ok.1).1
    | memIdx => rw [hmk] at hmk_ok; dsimp only at hmk_ok; exact (encodeMemTail_md_lt (by omega) hmk_ok.1).1
    | rip => rw [hmk] at hmk_ok; dsimp only at hmk_ok; rcases hmk_ok with ⟨_, _, hrx, _, _, _⟩; omega
  · cases hmk : w.modKind with
    | none => exact (hmk_ne hmk).elim
    | rm => rw [hmk] at hmk_ok; dsimp only at hmk_ok; rcases hmk_ok with ⟨_, _, _, hrb, _, _⟩; omega
    | mem => rw [hmk] at hmk_ok; dsimp only at hmk_ok; exact (encodeMemTail_md_lt (by omega) hmk_ok.1).2.1
    | memIdx => rw [hmk] at hmk_ok; dsimp only at hmk_ok; exact (encodeMemTail_md_lt (by omega) hmk_ok.1).2.1
    | rip => rw [hmk] at hmk_ok; dsimp only at hmk_ok; rcases hmk_ok with ⟨_, _, _, hrb, _, _⟩; omega
  · cases hmk : w.modKind with
    | none => exact (hmk_ne hmk).elim
    | rm => rw [hmk] at hmk_ok; dsimp only at hmk_ok; rcases hmk_ok with ⟨_, _, _, _, _, htl⟩; rw [htl]; simp
    | mem => rw [hmk] at hmk_ok; dsimp only at hmk_ok; exact (encodeMemTail_md_lt (by omega) hmk_ok.1).2.2.1
    | memIdx => rw [hmk] at hmk_ok; dsimp only at hmk_ok; exact (encodeMemTail_md_lt (by omega) hmk_ok.1).2.2.1
    | rip => rw [hmk] at hmk_ok; dsimp only at hmk_ok; rcases hmk_ok with ⟨_, _, _, _, _, htl⟩; rw [htl]; simp
  · cases hmk : w.modKind <;> rw [hmk] at hmk_ok <;> dsimp only at hmk_ok ⊢
    · exact (hmk_ne hmk).elim
    · exact hmk_ok
    · exact hmk_ok
    · exact hmk_ok
    · exact hmk_ok
  · simpa [List.cons_append, List.nil_append] using henc

private theorem evex_one_complete {w : TabWay} (bnd : InstBind) (enc pre suf : List Nat)
    (hk : w.kind = .evex) (hplus : w.plus = false) (hmk_ne : w.modKind ≠ .none)
    (hmp_lt : w.map < 8) (hw_lt : w.wbit < 2) (hpp_lt : w.pp < 4) (hl_lt : w.lbit < 4)
    (hdig_lt : digitOkEvex w)
    (he : encodeWay w bnd = some enc) :
    let regVal := match w.digit with | some d => d | none => bnd.reg
    ∃ (rx rb : Nat) (tail : List Nat),
      immOk w.imm bnd.immBytes = true ∧
      (if w.hasK then 1 ≤ bnd.k ∧ bnd.k < 8 else bnd.k = 0) ∧
      (if w.hasV then bnd.v < 32 else bnd.v = 0) ∧
      (match w.digit with | some _ => bnd.reg = 0 | none => regLimOk w.regLim bnd.reg = true) ∧
      regVal < 32 ∧ bnd.v < 32 ∧ bnd.k < 8 ∧ rx < 2 ∧ rb < 2 ∧ 1 ≤ tail.length ∧
      (match w.modKind with
        | .none => False
        | .rm => regLimOk w.rmLim bnd.rm = true ∧
            (match w.same with | .none => True | .eqReg => bnd.rm = regVal | .neReg => bnd.rm ≠ regVal | .eqV => bnd.rm = bnd.v | .neV => bnd.rm ≠ bnd.v) ∧
            rx = bnd.rm / 16 ∧ rb = (bnd.rm / 8) % 2 ∧
            tail = [192 + (regVal % 8) * 8 + bnd.rm % 8]
        | .rip => bnd.ripBytes.length = 4 ∧ rx = 0 ∧ rb = 0 ∧
            tail = ((regVal % 8) * 8 + 5) :: bnd.ripBytes
        | .mem => encodeMemTail (regVal % 8) bnd.base bnd.disp bnd.idx false w.scale8 = some (rx, rb, tail)
        | .memIdx => encodeMemTail (regVal % 8) bnd.base bnd.disp bnd.idx true w.scale8 = some (rx, rb, tail)) ∧
      let p0 := (1 - (regVal / 8) % 2) * 128 + (1 - rx) * 64 + (1 - rb) * 32 + (1 - regVal / 16) * 16 + w.map
      let p1 := w.wbit * 128 + (15 - bnd.v % 16) * 8 + 4 + w.pp
      let p2 := w.lbit * 32 + (1 - bnd.v / 16) * 8 + bnd.k
      let b := pre ++ ([98, p0, p1, p2, w.op] ++ tail ++ bnd.immBytes) ++ suf
      enc = [98, p0, p1, p2, w.op] ++ tail ++ bnd.immBytes ∧
      (p0 % 8 = w.map ∧ 1 - p0 / 128 = (regVal / 8) % 2 ∧ 1 - p0 / 64 % 2 = rx ∧ 1 - p0 / 32 % 2 = rb ∧ 1 - p0 / 16 % 2 = regVal / 16) ∧
      (p1 / 128 = w.wbit ∧ 15 - p1 / 8 % 16 = bnd.v % 16 ∧ p1 % 4 = w.pp) ∧
      (1 - p2 / 8 % 2 = bnd.v / 16 ∧ p2 % 8 = bnd.k) ∧
      decOne b pre.length =
        (if w.lbit = 0 then
          if w.wbit ≠ 0 ∨ w.pp ≠ 1 ∨ w.map ≠ 1 ∨ bnd.k ≠ 0 ∨ tail.getD 0 0 / 64 ≠ 3 then 0
          else if w.op = 239 then packRes 76 130 4 6
          else if w.op = 114 ∧ (tail.getD 0 0 / 8) % 8 = 0 ∧ (regVal / 8) % 2 = 0 ∧ regVal / 16 = 0 ∧ b.length - pre.length ≥ 7 then packRes 77 131 4 7
          else 0
        else if w.lbit ≠ 2 then 0
        else if tail.getD 0 0 / 64 < 3 then decEvexMem b pre.length else decEvexReg b pre.length) ∧
      b.getD (pre.length + 1) 0 = p0 ∧ b.getD (pre.length + 2) 0 = p1 ∧
      b.getD (pre.length + 3) 0 = p2 ∧ b.getD (pre.length + 4) 0 = w.op ∧
      b.getD (pre.length + 5) 0 = tail.getD 0 0 ∧
      (∀ k, k < bnd.immBytes.length → b.getD (pre.length + 5 + tail.length + k) 0 = bnd.immBytes.getD k 0) ∧
      b.length - pre.length ≥ 5 + tail.length + bnd.immBytes.length := by
  rcases evex_setup hk hplus hmk_ne hdig_lt he with ⟨hi, hk_ok, hv_ok, hreg_ok, hrv_lt, hv_lt, hk_lt, rx, rb, _, tail, hrx_lt, hrb_lt, htl_len, hmk_ok, henc⟩
  have hstep := decEvex_step (pre := pre) (suf := suf) (tail := tail) (immB := bnd.immBytes)
    (rr := ((match w.digit with | some d => d | none => bnd.reg) / 8) % 2)
    (rx := rx) (rb := rb) (r2 := (match w.digit with | some d => d | none => bnd.reg) / 16)
    (mp := w.map) (wbit := w.wbit) (v := bnd.v) (pp := w.pp) (lbit := w.lbit) (k := bnd.k) (op := w.op)
    (by omega) hrx_lt hrb_lt (by omega) hmp_lt hw_lt hv_lt hpp_lt hl_lt hk_lt htl_len
  have up0 := evex_p0_unpack (rr := ((match w.digit with | some d => d | none => bnd.reg) / 8) % 2) (rx := rx) (rb := rb)
    (r2 := (match w.digit with | some d => d | none => bnd.reg) / 16) (mp := w.map) (by omega) hrx_lt hrb_lt (by omega) hmp_lt
  have up1 := evex_p1_unpack (wbit := w.wbit) (v := bnd.v) (pp := w.pp) hw_lt hv_lt hpp_lt
  have up2 := evex_p2_unpack (lbit := w.lbit) (v := bnd.v) (k := bnd.k) hl_lt hv_lt hk_lt
  refine ⟨rx, rb, tail, hi, hk_ok, hv_ok, hreg_ok, hrv_lt, hv_lt, hk_lt, hrx_lt, hrb_lt, htl_len, ?_, henc,
          ⟨up0.2.1, up0.2.2.1, up0.2.2.2.1, up0.2.2.2.2.1, up0.2.2.2.2.2⟩,
          ⟨up1.2.1, up1.2.2.1, up1.2.2.2⟩, ⟨up2.2.2.2.1, up2.2.2.2.2⟩, hstep⟩
  cases hmk : w.modKind with
  | none => rw [hmk] at hmk_ok; exact hmk_ok
  | rm => rw [hmk] at hmk_ok; dsimp only at hmk_ok; rcases hmk_ok with ⟨a, b, c, d, _, e⟩; exact ⟨a, b, c, d, e⟩
  | mem => rw [hmk] at hmk_ok; dsimp only at hmk_ok; exact hmk_ok.1
  | memIdx => rw [hmk] at hmk_ok; dsimp only at hmk_ok; exact hmk_ok.1
  | rip => rw [hmk] at hmk_ok; dsimp only at hmk_ok; rcases hmk_ok with ⟨a, _, b, c, _, d⟩; exact ⟨a, b, c, d⟩

theorem mrm_rm_eq {r3 rm3 : Nat} {tail : List Nat} (ht : tail = [192 + r3 * 8 + rm3])
    (h1 : r3 < 8) (h2 : rm3 < 8) :
    tail.getD 0 0 / 64 = 3 ∧ (tail.getD 0 0 / 8) % 8 = r3 ∧ tail.getD 0 0 % 8 = rm3 := by
  subst ht; exact mrm_rm_unpack h1 h2

theorem mrm_rip_eq {r3 : Nat} {ripB tail : List Nat} (ht : tail = (r3 * 8 + 5) :: ripB)
    (h1 : r3 < 8) :
    tail.getD 0 0 / 64 = 0 ∧ (tail.getD 0 0 / 8) % 8 = r3 ∧ tail.getD 0 0 % 8 = 5 := by
  subst ht; exact mrm_rip_unpack h1

private theorem len1_of_fix {k : Nat} {bs : List Nat} (h : bs = [k]) : bs.length = 1 := by
  subst h; rfl

private theorem get_imm0_fix {b : List Nat} {pos k : Nat} {bs : List Nat}
    (hg : ∀ i, i < bs.length → b.getD (pos + i) 0 = bs.getD i 0) (hf : bs = [k]) :
    b.getD pos 0 = k := by
  subst hf; simpa using hg 0 (by simp)

local macro "finish_evex_way" bnd:ident enc:ident pre:ident suf:ident he:ident : tactic => `(tactic| (
  dsimp only [wayAt, sw10, sw13, sw14, sw15] at *
  simp only [Nat.reduceDiv, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte] at *
  rcases evex_one_complete $bnd $enc $pre $suf rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold digitOkEvex; decide) $he with
    ⟨rx, rb, tail, hi, hk_ok, hv_ok, hreg_ok, hrv_lt, hv_lt, hk_lt, hrx_lt, hrb_lt, htl_len, hmk_ok, henc,
     ⟨up0_mp, up0_rr, up0_rx, up0_rb, up0_r2⟩, ⟨up1_w, up1_v, up1_pp⟩, ⟨up2_v, up2_k⟩, hdec, g1, g2, g3, g4, g5, g_imm, hrem⟩
  dsimp only at hi hk_ok hv_ok hreg_ok hrv_lt hmk_ok henc up0_mp up0_rr up0_rx up0_rb up0_r2 up1_w up1_v up1_pp up2_v up2_k hdec g1 g2 g3 g4 g5 g_imm hrem ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hk_ok hv_ok
  subst henc
  have himm_len := immOk_len hi
  dsimp only at himm_len
  rw [hdec]
  (try (have hreg_b := regLimOk_bounds hreg_ok))
  first
  | (rcases hmk_ok with ⟨hrm_ok, hsm_ok, hrx_eq, hrb_eq, htl⟩
     subst hrx_eq; subst hrb_eq
     have hrm_b := regLimOk_bounds hrm_ok
     have hmrm := mrm_rm_eq htl (by omega) (by omega)
     subst htl
     simp only [List.length_cons, List.length_nil] at hrem
     (try (have himm_len' := len1_of_fix himm_len))
     rw [hmrm.1, iteF (by decide), iteF (by decide), iteF (by decide)]
     unfold decEvexReg; dsimp only
     simp only [g1, g2, g3, g4, g5, up0_mp, up0_rr, up0_rx, up0_rb, up0_r2,
                up1_w, up1_v, up1_pp, up2_v, up2_k, hmrm.2.1, hmrm.2.2]
     (try (have g6 := get_imm0_fix g_imm himm_len; simp only [List.length_cons, List.length_nil] at g6; rw [g6]))
     have hv_re : ($bnd).v % 16 + ($bnd).v / 16 * 16 = ($bnd).v := by omega
     have hrm_re : ($bnd).rm % 8 + ($bnd).rm / 8 % 2 * 8 + ($bnd).rm / 16 * 16 = ($bnd).rm := by omega
     (try rw [hv_re]); (try rw [hrm_re])
     clear g1 g2 g3 g4 g5 up0_mp up0_rr up0_rx up0_rb up0_r2 up1_w up1_v up1_pp up2_v up2_k hdec hi hmrm hv_re hrm_re
     step_ite; simp only [List.length_append, List.length_cons, List.length_nil]
     solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega)))
  | (rcases hmk_ok with ⟨hrip4, hrx_eq, hrb_eq, htl⟩
     subst hrx_eq; subst hrb_eq
     have hmrm := mrm_rip_eq htl (by omega)
     subst htl
     simp only [List.length_cons, List.length_nil, hrip4] at hrem
     rw [hmrm.1]; rw [iteF (by decide), iteF (by decide), iteT (by decide)]
     unfold decEvexMem; dsimp only
     simp only [g1, g2, g3, g4, g5, up0_mp, up0_rx, up0_rb,
                up1_w, up1_v, up1_pp, up2_v, up2_k, hmrm.1, hmrm.2.2]
     have hv_re : ($bnd).v % 16 + ($bnd).v / 16 * 16 = ($bnd).v := by omega
     (try rw [hv_re])
     clear g1 g2 g3 g4 g5 up0_mp up0_rr up0_rx up0_rb up0_r2 up1_w up1_v up1_pp up2_v up2_k hdec hi hmrm hv_re
     step_ite; simp only [List.length_append, List.length_cons, List.length_nil, hrip4]
     solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega)))
  | (have hmd := encodeMemTail_md_lt (by omega) hmk_ok
     rw [iteF (by decide), iteF (by decide), iteT hmd.2.2.2.1]
     unfold decEvexMem; dsimp only
     simp only [g1, g2, g3, g4, g5, up0_mp, up0_rx, up0_rb,
                up1_w, up1_v, up1_pp, up2_v, up2_k]
     have hv_re : ($bnd).v % 16 + ($bnd).v / 16 * 16 = ($bnd).v := by omega
     (try rw [hv_re])
     (try rw [evex_mem_parse_any hmk_ok (by omega)])
     (try rw [(evex_mem_parse_any hmk_ok (by omega)).1])
     (try rw [(evex_mem_parse_any hmk_ok (by omega)).2])
     have hmd_lt := hmd.2.2.2.1
     have hmd_nrip := hmd.2.2.2.2
     clear g1 g2 g3 g4 g5 up0_mp up0_rr up0_rx up0_rb up0_r2 up1_w up1_v up1_pp up2_v up2_k hdec hi hmd hv_re hmk_ok
     step_ite; simp only [List.length_append, List.length_cons, List.length_nil]
     solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega)))))

private theorem evex_complete_l0 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 129, wayAt 130])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> (
    dsimp only [wayAt, sw10] at *
    simp only [Nat.reduceDiv, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte] at *
    rcases evex_one_complete bnd enc pre suf rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold digitOkEvex; decide) he with
      ⟨rx, rb, tail, hi, hk_ok, hv_ok, hreg_ok, hrv_lt, hv_lt, hk_lt, hrx_lt, hrb_lt, htl_len, hmk_ok, henc, _, _, _, hdec, _, _, _, _, _, _, hrem⟩
    dsimp only at hi hk_ok hv_ok hreg_ok hrv_lt hmk_ok henc hdec hrem ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hk_ok hv_ok
    subst henc
    have himm_len := immOk_len hi; dsimp only at himm_len
    rw [hdec]
    rcases hmk_ok with ⟨hrm_ok, _, hrx_eq, hrb_eq, htl⟩
    subst hrx_eq; subst hrb_eq
    have hmrm := mrm_rm_eq htl (by omega) (by omega)
    subst htl
    simp only [List.length_cons, List.length_nil] at hrem
    rw [hmrm.1]; (try rw [hmrm.2.1])
    step_ite; simp only [List.length_append, List.length_cons, List.length_nil]
    solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega)))

private theorem evex_complete_1a {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 160, wayAt 161]) (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> finish_evex_way bnd enc pre suf he

private theorem evex_complete_1b {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 162, wayAt 163]) (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> finish_evex_way bnd enc pre suf he

private theorem evex_complete_2a {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 164, wayAt 165]) (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> finish_evex_way bnd enc pre suf he

private theorem evex_complete_2b {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 166, wayAt 167]) (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> finish_evex_way bnd enc pre suf he

private theorem evex_complete_3a {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 168, wayAt 169]) (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> finish_evex_way bnd enc pre suf he

private theorem evex_complete_3b {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 170, wayAt 171]) (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> finish_evex_way bnd enc pre suf he

private theorem evex_complete_4 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 172, wayAt 173, wayAt 174, wayAt 175])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> finish_evex_way bnd enc pre suf he

private theorem evex_complete_5a {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 176, wayAt 177]) (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> finish_evex_way bnd enc pre suf he

private theorem evex_complete_5b {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 178, wayAt 179]) (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> finish_evex_way bnd enc pre suf he

private theorem evex_complete_6 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 180, wayAt 181, wayAt 182, wayAt 183])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> finish_evex_way bnd enc pre suf he

theorem evex_complete_way {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 129, wayAt 130, wayAt 160, wayAt 161, wayAt 162, wayAt 163, wayAt 164,
               wayAt 165, wayAt 166, wayAt 167, wayAt 168, wayAt 169, wayAt 170, wayAt 171,
               wayAt 172, wayAt 173, wayAt 174, wayAt 175, wayAt 176, wayAt 177, wayAt 178,
               wayAt 179, wayAt 180, wayAt 181, wayAt 182, wayAt 183])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals solve
    | (apply evex_complete_l0 _ he; simp [h])
    | (apply evex_complete_1a _ he; simp [h])
    | (apply evex_complete_1b _ he; simp [h])
    | (apply evex_complete_2a _ he; simp [h])
    | (apply evex_complete_2b _ he; simp [h])
    | (apply evex_complete_3a _ he; simp [h])
    | (apply evex_complete_3b _ he; simp [h])
    | (apply evex_complete_4 _ he; simp [h])
    | (apply evex_complete_5a _ he; simp [h])
    | (apply evex_complete_5b _ he; simp [h])
    | (apply evex_complete_6 _ he; simp [h])

/-! ## All 27 VEX ways complete (split into 4 fast groups of 6-7 ways) -/

private theorem vex_mem_parse {pre suf head tail immB : List Nat} {op reg3 base disp idx rx rb : Nat}
    (hmt : encodeMemTail reg3 base disp idx false 1 = some (rx, rb, tail)) (hreg : reg3 < 8) :
    let b := pre ++ (head ++ [op] ++ tail ++ immB) ++ suf
    parseMem b (pre.length + head.length + 1) (tail.getD 0 0) rx 0 = tail.length := by
  intro b
  have hsp : b = (pre ++ head ++ [op]) ++ tail ++ (immB ++ suf) := by simp [b, List.append_assoc]
  have hpos : pre.length + head.length + 1 = (pre ++ head ++ [op]).length := by simp [Nat.add_assoc]
  obtain ⟨mrm, rest, htail_eq, _, _, _, _, hpm1, _⟩ :=
    parseMem_complete (pre := pre ++ head ++ [op]) (suf := immB ++ suf) (mode := 0) hreg (by decide) hmt
  subst htail_eq; rw [hsp, hpos]; exact hpm1

private def digitOkVex (w : TabWay) : Prop :=
  match w.digit with | some d => d < 8 | none => w.regLim ≠ .vec32

private theorem vex_one_complete {w : TabWay} (bnd : InstBind) (enc pre suf : List Nat)
    (hk : w.kind = .vex) (hplus : w.plus = false) (hl0 : w.lbit = 0)
    (hmk_ne0 : w.modKind ≠ .none) (hmk_nei : w.modKind ≠ .memIdx) (hrm_ne : w.rmLim ≠ .vec32)
    (hmp1 : 1 ≤ w.map) (hmp3 : w.map ≤ 3) (hw_lt : w.wbit < 2) (hpp_lt : w.pp < 4)
    (hop_lt : w.op < 256) (hop_ne : w.op ≠ 119)
    (hdig_lt : digitOkVex w)
    (he : encodeWay w bnd = some enc) :
    let regVal := match w.digit with | some d => d | none => bnd.reg
    ∃ (rx rb : Nat) (tail : List Nat),
      immOk w.imm bnd.immBytes = true ∧
      (if w.hasV then bnd.v < 16 else bnd.v = 0) ∧
      (match w.digit with | some _ => bnd.reg = 0 | none => regLimOk w.regLim bnd.reg = true) ∧
      regVal < 16 ∧ bnd.v < 16 ∧ rx < 2 ∧ rb < 2 ∧ 1 ≤ tail.length ∧
      (match w.modKind with
        | .none => False | .memIdx => False
        | .rm => regLimOk w.rmLim bnd.rm = true ∧ bnd.rm < 16 ∧ rx = 0 ∧ rb = (bnd.rm / 8) % 2 ∧
            tail = [192 + (regVal % 8) * 8 + bnd.rm % 8]
        | .rip => bnd.ripBytes.length = 4 ∧ rx = 0 ∧ rb = 0 ∧
            tail = ((regVal % 8) * 8 + 5) :: bnd.ripBytes
        | .mem => encodeMemTail (regVal % 8) bnd.base bnd.disp bnd.idx false w.scale8 = some (rx, rb, tail)) ∧
      let last := (15 - bnd.v) * 8 + w.pp
      let head := if rx == 0 && rb == 0 && w.wbit == 0 && w.map == 1 then [197, (1 - (regVal / 8) % 2) * 128 + last]
                  else [196, (1 - (regVal / 8) % 2) * 128 + (1 - rx) * 64 + (1 - rb) * 32 + w.map, w.wbit * 128 + last]
      let b := pre ++ (head ++ [w.op] ++ tail ++ bnd.immBytes) ++ suf
      let pos := pre.length + head.length + 1
      let vinfo := w.op + w.map * 256 + w.pp * 1024 + w.wbit * 4096 + (regVal / 8) % 2 * 8192 + rx * 16384 + rb * 32768 + bnd.v * 65536
      enc = head ++ [w.op] ++ tail ++ bnd.immBytes ∧
      (vinfo % 256 = w.op ∧ vinfo / 256 % 4 = w.map ∧ vinfo / 1024 % 4 = w.pp ∧ vinfo / 4096 % 2 = w.wbit ∧
       vinfo / 8192 % 2 = (regVal / 8) % 2 ∧ vinfo / 16384 % 2 = rx ∧ vinfo / 32768 % 2 = rb ∧ vinfo / 65536 = bnd.v) ∧
      decOne b pre.length = (if tail.getD 0 0 / 64 < 3 then decVexMem b pre.length pos vinfo else decVexReg b pre.length pos vinfo) ∧
      pos - pre.length = head.length + 1 ∧
      b.getD pos 0 = tail.getD 0 0 ∧
      (∀ k, k < bnd.immBytes.length → b.getD (pos + tail.length + k) 0 = bnd.immBytes.getD k 0) ∧
      b.length - pos ≥ tail.length + bnd.immBytes.length := by
  rcases encodeWay_nonlit_inv (by rw [hk]; decide) he with ⟨hi, _, hv_ok, hreg_ok, _, rx, rb, _, tail, hmk_ok, henc⟩
  rw [hk] at hv_ok henc; rw [hplus, hl0] at henc; dsimp only at hv_ok henc
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero,
    show (PrefixKind.vex == PrefixKind.evex) = false from rfl] at hv_ok henc
  have hrv_lt : (match w.digit with | some d => d | none => bnd.reg) < 16 := by
    unfold digitOkVex at hdig_lt
    cases hd : w.digit <;> simp only [hd] at hreg_ok hdig_lt ⊢
    · cases hrl : w.regLim <;> rw [hrl] at hreg_ok hdig_lt <;> simp [regLimOk] at hreg_ok
      · omega
      · exact hreg_ok
      · exact (hdig_lt rfl).elim
      · omega
      · omega
      · omega
    · omega
  have hv_lt : bnd.v < 16 := by cases hhv : w.hasV <;> simp only [hhv, Bool.false_eq_true, ↓reduceIte] at hv_ok <;> omega
  have hrx_lt : rx < 2 ∧ rb < 2 ∧ 1 ≤ tail.length := by
    cases hmk : w.modKind with
    | none => exact (hmk_ne0 hmk).elim
    | rm =>
      rw [hmk] at hmk_ok; dsimp only at hmk_ok; rcases hmk_ok with ⟨hrm_ok, _, hrx, hrb, _, htl⟩
      have h16 : bnd.rm < 16 := by
        cases hrl : w.rmLim <;> rw [hrl] at hrm_ok hrm_ne <;> simp [regLimOk] at hrm_ok
        · omega
        · exact hrm_ok
        · exact (hrm_ne rfl).elim
        · omega
        · omega
        · omega
      rw [hrx, hrb, htl]; exact ⟨by omega, by omega, by simp⟩
    | mem => rw [hmk] at hmk_ok; dsimp only at hmk_ok; have hmd := encodeMemTail_md_lt (by omega) hmk_ok.1; exact ⟨hmd.1, hmd.2.1, hmd.2.2.1⟩
    | memIdx => exact (hmk_nei hmk).elim
    | rip => rw [hmk] at hmk_ok; dsimp only at hmk_ok; rcases hmk_ok with ⟨_, _, hrx, hrb, _, htl⟩; rw [hrx, hrb, htl]; exact ⟨by omega, by omega, by simp⟩
  rcases hrx_lt with ⟨hrx_lt, hrb_lt, htl_len⟩
  have hstep := decVex_step (pre := pre) (suf := suf) (tail := tail) (immB := bnd.immBytes)
    (rr := ((match w.digit with | some d => d | none => bnd.reg) / 8) % 2)
    (rx := rx) (rb := rb) (mp := w.map) (wbit := w.wbit) (v := bnd.v) (pp := w.pp) (op := w.op)
    (by omega) hrx_lt hrb_lt hmp1 hmp3 hw_lt hv_lt hpp_lt hop_lt hop_ne htl_len
  have hu := vexInfo_unpack (op := w.op) (mp := w.map) (pp := w.pp) (wbit := w.wbit)
    (rr := ((match w.digit with | some d => d | none => bnd.reg) / 8) % 2) (rx := rx) (rb := rb) (v := bnd.v)
    hop_lt (by omega) hpp_lt hw_lt (by omega) hrx_lt hrb_lt hv_lt
  rw [show bnd.v % 16 = bnd.v by omega] at henc
  refine ⟨rx, rb, tail, hi, hv_ok, hreg_ok, hrv_lt, hv_lt, hrx_lt, hrb_lt, htl_len, ?_, henc, hu, hstep⟩
  cases hmk : w.modKind with
  | none => exact (hmk_ne0 hmk).elim
  | memIdx => exact (hmk_nei hmk).elim
  | rm =>
    rw [hmk] at hmk_ok; dsimp only at hmk_ok; rcases hmk_ok with ⟨hrm_ok, _, hrx, hrb, _, htl⟩
    have h16 : bnd.rm < 16 := by
      cases hrl : w.rmLim <;> rw [hrl] at hrm_ok hrm_ne <;> simp [regLimOk] at hrm_ok
      · omega
      · exact hrm_ok
      · exact (hrm_ne rfl).elim
      · omega
      · omega
      · omega
    exact ⟨hrm_ok, h16, by omega, hrb, htl⟩
  | rip => rw [hmk] at hmk_ok; dsimp only at hmk_ok; rcases hmk_ok with ⟨a, _, b, c, _, d⟩; exact ⟨a, b, c, d⟩
  | mem => rw [hmk] at hmk_ok; dsimp only at hmk_ok; exact hmk_ok.1

local macro "finish_vex_way" bnd:ident enc:ident pre:ident suf:ident he:ident : tactic => `(tactic| (
  dsimp only [wayAt, sw9, sw10, sw11, sw12, sw13] at *
  simp only [Nat.reduceDiv, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte] at *
  rcases vex_one_complete $bnd $enc $pre $suf rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold digitOkVex; decide) $he with
    ⟨rx, rb, tail, hi, hv_ok, hreg_ok, hrv_lt, hv_lt, hrx_lt, hrb_lt, htl_len, hmk_ok, henc,
     ⟨hu_op, hu_mp, hu_pp, hu_w, hu_rr, hu_rx, hu_rb, hu_v⟩, hdec, hblen, gpos, g_imm, hrem⟩
  dsimp only at hi hv_ok hreg_ok hrv_lt hmk_ok henc hu_op hu_mp hu_pp hu_w hu_rr hu_rx hu_rb hu_v hdec hblen gpos g_imm hrem ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hv_ok
  subst henc
  have himm_len := immOk_len hi
  dsimp only at himm_len
  rw [hdec]
  (try (have hreg_b := regLimOk_bounds hreg_ok))
  first
  | (rcases hmk_ok with ⟨hrm_ok, hrm16, hrx_eq, hrb_eq, htl⟩
     subst hrx_eq; subst hrb_eq
     have hrm_b := regLimOk_bounds hrm_ok
     have hmrm := mrm_rm_eq htl (by omega) (by omega)
     subst htl
     simp only [List.length_cons, List.length_nil] at hrem
     (try (have himm_len' := len1_of_fix himm_len))
     rw [hmrm.1, iteF (by decide)]
     unfold decVexReg; dsimp only
     simp only [hblen, gpos, hu_op, hu_mp, hu_pp, hu_w, hu_rr, hu_rx, hu_v, hmrm.2.1]
     (try (have g1 := get_imm0_fix g_imm himm_len; simp only [List.length_cons, List.length_nil] at g1; rw [g1]))
     step_ite; simp only [List.length_append, List.length_cons, List.length_nil]
     solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega)))
  | (rcases hmk_ok with ⟨hrip4, hrx_eq, hrb_eq, htl⟩
     subst hrx_eq; subst hrb_eq
     have hmrm := mrm_rip_eq htl (by omega)
     subst htl
     simp only [List.length_cons, List.length_nil, hrip4] at hrem
     rw [hmrm.1, iteT (by decide)]
     unfold decVexMem; dsimp only
     simp only [hblen, gpos, hu_op, hu_mp, hu_pp, hu_w, hu_rx, hu_rb, hu_v, hmrm.1, hmrm.2.2]
     step_ite; simp only [List.length_append, List.length_cons, List.length_nil, hrip4]
     solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega)))
  | (have hmd := encodeMemTail_md_lt (by omega) hmk_ok
     rw [iteT hmd.2.2.2.1]
     unfold decVexMem; dsimp only
     simp only [hblen, gpos, hu_op, hu_mp, hu_pp, hu_w, hu_rx, hu_rb, hu_v]
     rw [vex_mem_parse hmk_ok (by omega)]
     step_ite; simp only [List.length_append, List.length_cons, List.length_nil]
     solve | rfl | (congr 1; (try rw [himm_len]); (try simp); (try omega)))))

private theorem vex_complete_1 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 109, wayAt 110, wayAt 112, wayAt 113, wayAt 115, wayAt 117])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> finish_vex_way bnd enc pre suf he

private theorem vex_complete_2 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 120, wayAt 121, wayAt 122, wayAt 124, wayAt 126, wayAt 128, wayAt 132])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> finish_vex_way bnd enc pre suf he

private theorem vex_complete_3 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 134, wayAt 136, wayAt 138, wayAt 140, wayAt 142, wayAt 144, wayAt 146])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> finish_vex_way bnd enc pre suf he

private theorem vex_complete_4 {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 148, wayAt 150, wayAt 151, wayAt 153, wayAt 154, wayAt 155])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> finish_vex_way bnd enc pre suf he

private theorem vex_complete_vzu {bnd : InstBind} {enc pre suf : List Nat}
    (he : encodeWay (wayAt 159) bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes (wayAt 159).rowId (wayAt 159).wayId (wayAt 159).need enc.length := by
  rcases encodeWay_nonlit_inv (by decide) he with ⟨hi, _, hv_ok, hreg_ok, _, rx, rb, _, tail, hmk_ok, henc⟩
  dsimp only [wayAt, sw13] at hi hv_ok hreg_ok hmk_ok henc ⊢
  simp only [Nat.reduceDiv, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte] at hi hv_ok hreg_ok hmk_ok henc ⊢
  have himm_len := immOk_len hi
  have hreg_b := regLimOk_bounds hreg_ok
  rcases hmk_ok with ⟨rfl, rfl, _, rfl, _⟩
  simp only [hv_ok, hreg_b, Nat.zero_div, Nat.zero_mod, Nat.sub_zero, Nat.zero_mul, Nat.add_zero,
    List.append_nil, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.cons_append, List.nil_append] at henc
  subst henc
  rw [decOne_vex_eq (Or.inr (by simp)) (by simp)]
  unfold decVex; dsimp only
  rw [getD_pre_lit0 (by simp), getD_pre_lit (k := 1) (by simp), getD_pre_lit (k := 2) (by simp)]
  simp only [List.length_append, List.length_cons, List.getElem_cons_zero, List.getElem_cons_succ, Nat.reduceAdd, himm_len]
  step_ite; rfl

theorem vex_complete_way {w : TabWay} {bnd : InstBind} {enc pre suf : List Nat}
    (hw : w ∈ [wayAt 109, wayAt 110, wayAt 112, wayAt 113, wayAt 115, wayAt 117,
               wayAt 120, wayAt 121, wayAt 122, wayAt 124, wayAt 126, wayAt 128,
               wayAt 132, wayAt 134, wayAt 136, wayAt 138, wayAt 140, wayAt 142,
               wayAt 144, wayAt 146, wayAt 148, wayAt 150, wayAt 151, wayAt 153,
               wayAt 154, wayAt 155, wayAt 159])
    (he : encodeWay w bnd = some enc) :
    decOne (pre ++ enc ++ suf) pre.length = packRes w.rowId w.wayId w.need enc.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals solve
    | (apply vex_complete_1 _ he; simp [h])
    | (apply vex_complete_2 _ he; simp [h])
    | (apply vex_complete_3 _ he; simp [h])
    | (apply vex_complete_4 _ he; simp [h])
    | (subst h; exact vex_complete_vzu he)

end X86Tab
