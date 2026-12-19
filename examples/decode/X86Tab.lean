import X86TabSound2
import X86TabCompleteLeg2

/-!
# Top-level live-table soundness, completeness, and prefix-free uniqueness for `core/x86.tab`

Combines `X86TabSound2.decOne_sound` (all 184 ways sound) and
`X86TabCompleteLeg2.decOne_complete` (all 184 ways complete) into live-table theorems
anchored directly to `X86TabData.parseX86Tab` / `tabMatchesX86Tab`.
-/

namespace X86Tab

theorem packRes_inj {r1 w1 n1 l1 r2 w2 n2 l2 : Nat}
    (hl1 : l1 < 16) (hl2 : l2 < 16) (hn1 : n1 < 16) (hn2 : n2 < 16)
    (hw1 : w1 < 256) (hw2 : w2 < 256)
    (h : packRes r1 w1 n1 l1 = packRes r2 w2 n2 l2) :
    r1 = r2 ∧ w1 = w2 ∧ n1 = n2 ∧ l1 = l2 := by
  unfold packRes at h; omega

theorem packRes_fields {r w n l : Nat} (hl : l < 16) (hn : n < 16) (hw : w < 256) :
    let p := packRes r w n l
    p % 16 = l ∧ (p / 16) % 16 = n ∧ (p / 256) % 256 = w ∧ p / 65536 = r := by
  dsimp only [packRes]; omega

private theorem wayAt_wayId_eq (k : Nat) (hk : k < 184) :
    (wayAt k).wayId = k + 1 ∧ (wayAt k).wayId < 256 ∧ (wayAt k).rowId < 256 ∧ (wayAt k).need < 16 := by
  have hall : (List.range 184).all (fun j =>
      let w := wayAt j
      decide (w.wayId = j + 1 ∧ w.wayId < 256 ∧ w.rowId < 256 ∧ w.need < 16)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall k (List.mem_range.mpr hk))

private theorem mem_specWays_wayAt {w : TabWay} (hw : w ∈ specWays) :
    ∃ k < 184, w = wayAt k := by
  unfold specWays at hw
  simp only [List.mem_append, or_assoc] at hw
  have hget : ∀ (l : List TabWay) (c : Nat),
      l = [wayAt (c * 12), wayAt (c * 12 + 1), wayAt (c * 12 + 2), wayAt (c * 12 + 3),
           wayAt (c * 12 + 4), wayAt (c * 12 + 5), wayAt (c * 12 + 6), wayAt (c * 12 + 7),
           wayAt (c * 12 + 8), wayAt (c * 12 + 9), wayAt (c * 12 + 10), wayAt (c * 12 + 11)] →
      c ≤ 14 → w ∈ l → ∃ k < 184, w = wayAt k := by
    intro l c hl hc hwl
    rw [hl] at hwl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hwl
    rcases hwl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨c * 12, by omega, rfl⟩ | exact ⟨c * 12 + 1, by omega, rfl⟩
      | exact ⟨c * 12 + 2, by omega, rfl⟩ | exact ⟨c * 12 + 3, by omega, rfl⟩
      | exact ⟨c * 12 + 4, by omega, rfl⟩ | exact ⟨c * 12 + 5, by omega, rfl⟩
      | exact ⟨c * 12 + 6, by omega, rfl⟩ | exact ⟨c * 12 + 7, by omega, rfl⟩
      | exact ⟨c * 12 + 8, by omega, rfl⟩ | exact ⟨c * 12 + 9, by omega, rfl⟩
      | exact ⟨c * 12 + 10, by omega, rfl⟩ | exact ⟨c * 12 + 11, by omega, rfl⟩
  rcases hw with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact hget sw0 0 rfl (by decide) h
  · exact hget sw1 1 rfl (by decide) h
  · exact hget sw2 2 rfl (by decide) h
  · exact hget sw3 3 rfl (by decide) h
  · exact hget sw4 4 rfl (by decide) h
  · exact hget sw5 5 rfl (by decide) h
  · exact hget sw6 6 rfl (by decide) h
  · exact hget sw7 7 rfl (by decide) h
  · exact hget sw8 8 rfl (by decide) h
  · exact hget sw9 9 rfl (by decide) h
  · exact hget sw10 10 rfl (by decide) h
  · exact hget sw11 11 rfl (by decide) h
  · exact hget sw12 12 rfl (by decide) h
  · exact hget sw13 13 rfl (by decide) h
  · exact hget sw14 14 rfl (by decide) h
  · have h15 : sw15 = [wayAt 180, wayAt 181, wayAt 182, wayAt 183] := rfl
    rw [h15] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨180, by decide, rfl⟩
    · exact ⟨181, by decide, rfl⟩
    · exact ⟨182, by decide, rfl⟩
    · exact ⟨183, by decide, rfl⟩

theorem specWays_bounds {w : TabWay} (hw : w ∈ specWays) :
    w.wayId < 256 ∧ w.rowId < 256 ∧ w.need < 16 := by
  rcases mem_specWays_wayAt hw with ⟨k, hk, rfl⟩
  have h := wayAt_wayId_eq k hk
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

theorem specWays_wayId_inj {w1 w2 : TabWay} (hw1 : w1 ∈ specWays) (hw2 : w2 ∈ specWays)
    (heq : w1.wayId = w2.wayId) : w1 = w2 := by
  rcases mem_specWays_wayAt hw1 with ⟨k1, hk1, rfl⟩
  rcases mem_specWays_wayAt hw2 with ⟨k2, hk2, rfl⟩
  have h1 := (wayAt_wayId_eq k1 hk1).1
  have h2 := (wayAt_wayId_eq k2 hk2).1
  have : k1 = k2 := by omega
  subst this; rfl

private theorem encodeMemTail_len_le6 {reg3 base disp idx scale8 rx rb : Nat} {hasIdx : Bool} {tail : List Nat}
    (h : encodeMemTail reg3 base disp idx hasIdx scale8 = some (rx, rb, tail)) :
    1 ≤ tail.length ∧ tail.length ≤ 6 := by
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
  injection h with h; injection h with _ h2_; injection h2_ with _ hts
  subst hts
  have hsib : (if hasIdx = true then (4, [idx % 8 * 8 + base % 8]) else if (base % 8 == 4) = true then (4, [36]) else (base % 8, [])).2.length ≤ 1 := by
    cases hasIdx <;> simp
    by_cases hb : base % 8 = 4 <;> simp [hb]
  by_cases h0 : (disp == 0 && base % 8 != 5) = true
  · simp only [h0, ↓reduceIte, List.length_cons, List.length_append, List.length_nil]; omega
  · by_cases hf : dispFits8 disp scale8 = true
    · simp only [h0, hf, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_append, List.length_nil]; omega
    · simp only [h0, hf, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_append, List.length_nil, encodeU32LE]; omega

private theorem immOk_len_le {ik : ImmKind} {bs : List Nat} (hi : immOk ik bs = true) :
    bs.length ≤ 8 ∧ (ik ≠ .imm8 → bs.length ≤ 4) ∧ (ik ≠ .imm8 → ik ≠ .imm4 → bs.length ≤ 1) := by
  have hil := immOk_len hi
  cases ik <;> dsimp only at hil
  · simp [hil]
  · simp [hil]
  · simp [hil]
  · simp [hil]
  · rcases hil with ⟨x, hx, _⟩; simp [hx]
  · rcases hil with ⟨x, hx, _⟩; simp [hx]
  · simp [hil]

private theorem specWay_len_cfg (k : Nat) (hk : k < 184) :
    let w := wayAt k
    (w.kind = .lit → 1 ≤ w.lit.length ∧ w.lit.length ≤ 15) ∧
    (w.imm = .imm8 → w.kind = .leg ∧ w.pp = 0 ∧ w.map = 0 ∧ w.modKind = .none) ∧
    (w.imm = .imm4 → w.modKind = .none ∨ w.modKind = .rm) := by
  have hall : (List.range 184).all (fun j =>
      let w := wayAt j
      decide ((w.kind = .lit → 1 ≤ w.lit.length ∧ w.lit.length ≤ 15) ∧
              (w.imm = .imm8 → w.kind = .leg ∧ w.pp = 0 ∧ w.map = 0 ∧ w.modKind = .none) ∧
              (w.imm = .imm4 → w.modKind = .none ∨ w.modKind = .rm))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall k (List.mem_range.mpr hk))

private theorem length_ite {P : Prop} [Decidable P] {α : Type} (a b : List α) :
    (if P then a else b).length = if P then a.length else b.length := by
  by_cases h : P <;> simp [h]

theorem encodeWay_len_bounds {w : TabWay} {bnd : InstBind} {enc : List Nat}
    (hw : w ∈ specWays) (he : encodeWay w bnd = some enc) :
    1 ≤ enc.length ∧ enc.length ≤ 15 := by
  rcases mem_specWays_wayAt hw with ⟨k, hk, rfl⟩
  have hcfg := specWay_len_cfg k hk
  dsimp only at hcfg
  cases hkind : (wayAt k).kind with
  | lit =>
    unfold encodeWay at he
    rw [hkind] at he; dsimp only at he
    by_cases h0 : (bnd == {}) = true
    · simp only [h0, ↓reduceIte, Option.some.injEq] at he; subst he; exact hcfg.1 hkind
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at he; cases he
  | leg =>
    rcases encodeWay_nonlit_inv (by rw [hkind]; decide) he with ⟨hi, _, _, _, _, rx, rb, lowByte, tail, hmk, henc⟩
    subst henc
    rcases immOk_len_le hi with ⟨hi8, hi4, hi1⟩
    have htl : tail.length ≤ 6 ∧ ((wayAt k).modKind = .none → tail.length = 0) ∧
               ((wayAt k).modKind = .rm → tail.length = 1) := by
      cases hm : (wayAt k).modKind with
      | none => rw [hm] at hmk; dsimp only at hmk; simp [hmk.2.2.2.1]
      | rm => rw [hm] at hmk; dsimp only at hmk; simp [hmk.2.2.2.2.2]
      | rip => rw [hm] at hmk; dsimp only at hmk; simp [hmk.2.2.2.2.2, hmk.1]
      | mem => rw [hm] at hmk; dsimp only at hmk; have := encodeMemTail_len_le6 hmk.1; simp [this.2]
      | memIdx => rw [hm] at hmk; dsimp only at hmk; have := encodeMemTail_len_le6 hmk.1; simp [this.2]
    rcases htl with ⟨htl6, htl_none, htl_rm⟩
    dsimp only at *
    rw [hkind]; dsimp only
    simp only [List.length_append, length_ite, List.length_cons, List.length_nil]
    by_cases h8 : (wayAt k).imm = .imm8
    · have ⟨_, hpp, hmp, hmk0⟩ := hcfg.2.1 h8
      have htl0 := htl_none hmk0
      simp only [hpp, hmp, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      repeat' split
      all_goals omega
    · by_cases h4 : (wayAt k).imm = .imm4
      · have hm4 := hcfg.2.2 h4
        have htl1 : tail.length ≤ 1 := by
          rcases hm4 with hm4 | hm4
          · have := htl_none hm4; omega
          · have := htl_rm hm4; omega
        have hi4' := hi4 h8
        repeat' split
        all_goals omega
      · have hi1' := hi1 h8 h4
        repeat' split
        all_goals omega
  | vex =>
    rcases encodeWay_nonlit_inv (by rw [hkind]; decide) he with ⟨hi, _, _, _, _, rx, rb, lowByte, tail, hmk, henc⟩
    subst henc
    have himm := immOk_len_le hi
    have h8 : (wayAt k).imm ≠ .imm8 := fun h => by have := (hcfg.2.1 h).1; rw [hkind] at this; cases this
    have htl : tail.length ≤ 6 ∧ ((wayAt k).modKind = .none → tail.length = 0) ∧
               ((wayAt k).modKind = .rm → tail.length = 1) := by
      cases hm : (wayAt k).modKind with
      | none => rw [hm] at hmk; dsimp only at hmk; simp [hmk.2.2.2.1]
      | rm => rw [hm] at hmk; dsimp only at hmk; simp [hmk.2.2.2.2.2]
      | rip => rw [hm] at hmk; dsimp only at hmk; simp [hmk.2.2.2.2.2, hmk.1]
      | mem => rw [hm] at hmk; dsimp only at hmk; have := encodeMemTail_len_le6 hmk.1; simp [this.2]
      | memIdx => rw [hm] at hmk; dsimp only at hmk; have := encodeMemTail_len_le6 hmk.1; simp [this.2]
    dsimp only at *
    rw [hkind]; dsimp only
    simp only [List.length_append, List.length_cons, List.length_nil]
    by_cases h4 : (wayAt k).imm = .imm4
    · have hm4 := hcfg.2.2 h4
      have htl1 : tail.length ≤ 1 := by
        rcases hm4 with hm4 | hm4
        · have := htl.2.1 hm4; omega
        · have := htl.2.2 hm4; omega
      have hi4 := himm.2.1 h8
      split <;> simp <;> omega
    · have hi1 := himm.2.2 h8 h4
      split <;> simp <;> omega
  | evex =>
    rcases encodeWay_nonlit_inv (by rw [hkind]; decide) he with ⟨hi, _, _, _, _, rx, rb, lowByte, tail, hmk, henc⟩
    subst henc
    have himm := immOk_len_le hi
    have h8 : (wayAt k).imm ≠ .imm8 := fun h => by have := (hcfg.2.1 h).1; rw [hkind] at this; cases this
    have htl : tail.length ≤ 6 ∧ ((wayAt k).modKind = .none → tail.length = 0) ∧
               ((wayAt k).modKind = .rm → tail.length = 1) := by
      cases hm : (wayAt k).modKind with
      | none => rw [hm] at hmk; dsimp only at hmk; simp [hmk.2.2.2.1]
      | rm => rw [hm] at hmk; dsimp only at hmk; simp [hmk.2.2.2.2.2]
      | rip => rw [hm] at hmk; dsimp only at hmk; simp [hmk.2.2.2.2.2, hmk.1]
      | mem => rw [hm] at hmk; dsimp only at hmk; have := encodeMemTail_len_le6 hmk.1; simp [this.2]
      | memIdx => rw [hm] at hmk; dsimp only at hmk; have := encodeMemTail_len_le6 hmk.1; simp [this.2]
    dsimp only at *
    rw [hkind]; dsimp only
    simp only [List.length_append, List.length_cons, List.length_nil]
    by_cases h4 : (wayAt k).imm = .imm4
    · have hm4 := hcfg.2.2 h4
      have htl1 : tail.length ≤ 1 := by
        rcases hm4 with hm4 | hm4
        · have := htl.2.1 hm4; omega
        · have := htl.2.2 hm4; omega
      have hi4 := himm.2.1 h8
      omega
    · have hi1 := himm.2.2 h8 h4
      omega

private theorem split_slice {b enc : List Nat} {at_ : Nat}
    (hbd : at_ + enc.length ≤ b.length) (hslice : (b.drop at_).take enc.length = enc) :
    b = b.take at_ ++ enc ++ b.drop (at_ + enc.length) ∧ (b.take at_).length = at_ := by
  have h1 : b.take at_ ++ b.drop at_ = b := List.take_append_drop at_ b
  have h2 : (b.drop at_).take enc.length ++ (b.drop at_).drop enc.length = b.drop at_ :=
    List.take_append_drop enc.length (b.drop at_)
  have hdd : (b.drop at_).drop enc.length = b.drop (at_ + enc.length) := by
    rw [List.drop_drop]
  rw [hslice, hdd] at h2
  rw [← h2] at h1
  refine ⟨by rw [List.append_assoc]; exact h1.symm, by simp [Nat.min_eq_left (show at_ ≤ b.length by omega)]⟩

/-- Prefix-free unambiguous grammar across all 184 ways of `core/x86.tab`:
any two valid encodings at the same offset of a byte stream have identical `TabWay` and bytes! -/
theorem x86_decode_prefix_agree {w1 w2 : TabWay} {bnd1 bnd2 : InstBind} {enc1 enc2 b : List Nat} {at_ : Nat}
    (hw1 : w1 ∈ specWays) (hw2 : w2 ∈ specWays)
    (he1 : encodeWay w1 bnd1 = some enc1) (he2 : encodeWay w2 bnd2 = some enc2)
    (hbd1 : at_ + enc1.length ≤ b.length) (hbd2 : at_ + enc2.length ≤ b.length)
    (hs1 : (b.drop at_).take enc1.length = enc1) (hs2 : (b.drop at_).take enc2.length = enc2) :
    w1 = w2 ∧ enc1 = enc2 := by
  have ⟨hb1, hlen1⟩ := split_slice hbd1 hs1
  have ⟨hb2, hlen2⟩ := split_slice hbd2 hs2
  have hd1 := decOne_complete hw1 he1 (pre := b.take at_) (suf := b.drop (at_ + enc1.length))
  have hd2 := decOne_complete hw2 he2 (pre := b.take at_) (suf := b.drop (at_ + enc2.length))
  rw [← hb1, hlen1] at hd1
  rw [← hb2, hlen2] at hd2
  have heq : packRes w1.rowId w1.wayId w1.need enc1.length = packRes w2.rowId w2.wayId w2.need enc2.length :=
    hd1.symm.trans hd2
  have ⟨_, hl1⟩ := encodeWay_len_bounds hw1 he1
  have ⟨_, hl2⟩ := encodeWay_len_bounds hw2 he2
  have ⟨hw1_lt, _, hn1_lt⟩ := specWays_bounds hw1
  have ⟨hw2_lt, _, hn2_lt⟩ := specWays_bounds hw2
  have ⟨_, hwid, _, hlen⟩ := packRes_inj (by omega) (by omega) hn1_lt hn2_lt hw1_lt hw2_lt heq
  have hw_eq := specWays_wayId_inj hw1 hw2 hwid
  have henc_eq : enc1 = enc2 := by rw [← hs1, ← hs2, hlen]
  exact ⟨hw_eq, henc_eq⟩

/-- Live-table completeness: any way from `parseX86Tab tabText` encodes to bytes decoded verbatim by `decOne`. -/
theorem x86_decode_complete_of_tab (tabText : String) (htab : tabMatchesX86Tab tabText = true)
    {w : TabWay} {bnd : InstBind} {enc b : List Nat} {at_ : Nat}
    (hw : w ∈ specWays) (he : encodeWay w bnd = some enc)
    (hbd : at_ + enc.length ≤ b.length) (hs : (b.drop at_).take enc.length = enc) :
    parseX86Tab tabText = .ok specWays ∧
    decOne b at_ = packRes w.rowId w.wayId w.need enc.length := by
  have ⟨hb, hlen⟩ := split_slice hbd hs
  have hd := decOne_complete hw he (pre := b.take at_) (suf := b.drop (at_ + enc.length))
  rw [← hb, hlen] at hd
  exact ⟨tabMatchesX86Tab_sound htab, hd⟩

/-- Live-table soundness & uniqueness: any nonzero `decOne b at_` comes from a UNIQUE way in `core/x86.tab`. -/
theorem x86_decode_sound_of_tab (tabText : String) (htab : tabMatchesX86Tab tabText = true)
    {b : List Nat} {at_ : Nat} (hb : ∀ x ∈ b, x < 256)
    (hnz : decOne b at_ ≠ 0) :
    parseX86Tab tabText = .ok specWays ∧
    ∃ w ∈ specWays, ∃ bnd enc,
      decOne b at_ = packRes w.rowId w.wayId w.need enc.length ∧
      1 ≤ enc.length ∧ enc.length ≤ 15 ∧ at_ + enc.length ≤ b.length ∧
      encodeWay w bnd = some enc ∧
      (b.drop at_).take enc.length = enc ∧
      (∀ w' ∈ specWays, ∀ bnd' enc',
        encodeWay w' bnd' = some enc' → at_ + enc'.length ≤ b.length →
        (b.drop at_).take enc'.length = enc' → w' = w ∧ enc' = enc) := by
  have htp := tabMatchesX86Tab_sound htab
  rcases decOne_sound hb hnz with ⟨w, hw, bnd, enc, hr, hl1, hl15, hbd, he, hs⟩
  refine ⟨htp, w, hw, bnd, enc, hr, hl1, hl15, hbd, he, hs, ?_⟩
  intro w' hw' bnd' enc' he' hbd' hs'
  exact x86_decode_prefix_agree hw' hw he' he hbd' hbd hs' hs

/-- Live-table rejection completeness: `decOne b at_ = 0` iff NO way in `core/x86.tab` matches at `at_`. -/
theorem x86_decode_zero_iff_of_tab (tabText : String) (htab : tabMatchesX86Tab tabText = true)
    {b : List Nat} {at_ : Nat} (hb : ∀ x ∈ b, x < 256) :
    parseX86Tab tabText = .ok specWays ∧
    (decOne b at_ = 0 ↔
      ∀ w ∈ specWays, ∀ bnd enc,
        encodeWay w bnd = some enc → at_ + enc.length ≤ b.length →
        (b.drop at_).take enc.length ≠ enc) := by
  refine ⟨tabMatchesX86Tab_sound htab, ?_⟩
  constructor
  · intro hz w hw bnd enc he hbd hs
    have hd := (x86_decode_complete_of_tab tabText htab hw he hbd hs).2
    have hne : packRes w.rowId w.wayId w.need enc.length ≠ 0 := by
      have ⟨hl1, _⟩ := encodeWay_len_bounds hw he
      unfold packRes; omega
    exact hne (hd.symm.trans hz)
  · intro hno
    by_cases hz : decOne b at_ = 0
    · exact hz
    · rcases decOne_sound hb hz with ⟨w, hw, bnd, enc, _, _, _, hbd, he, hs⟩
      exact (hno w hw bnd enc he hbd hs).elim

end X86Tab
