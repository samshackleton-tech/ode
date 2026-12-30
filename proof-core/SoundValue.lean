import SoundVec
import SoundMade
/-!
# Soundness: the number that bytes are

Part of a number, words, bytes of a value. `Got` says that a number was found and is right, and every rule that reads has a
lemma that ends in it.
-/
namespace Ode
open Arithmetic

variable {ctx : Ctx} {s0 : State}

/-! ## Part of a number -/

theorem highRow_sound {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) {x : Row} (h : isWord32Row s (Lin.word x) = true) :
    ev ρ (Lin.high x) = ev ρ x / W32i := by
  have ⟨h0, h1⟩ := isWord32Row_sound H h
  have e := ev_high ρ x
  unfold W32i at h1 e ⊢
  omega

/-- Of a number below 2^64 the bytes `k` to `k + size - 1`, where those asked about are among the lowest `n`. -/
theorem partOf_sound {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {x : Row} {X : Nat} (hb : bounded s.nvars x)
    (e : ev ρ x = X) (lt : X < 256 ^ 8) {k n size : Nat} (fits : k + size ≤ n) :
    Got ctx s0 ρ s st (X / 256 ^ k % 256 ^ size) (partOf s x k n size) := by
  have pos : ∀ j : Nat, (0 : Int) < ((256 ^ j : Nat) : Int) := fun j => by have : 0 < 256 ^ j := Nat.pow_pos (by decide); omega
  obtain ⟨ρ1, c1, q, b1⟩ := symQuot_sound H wf hb (pos k) (by rw [e]; exact Int.natCast_nonneg _)
  unfold partOf
  generalize symQuot s x ((256 ^ k : Nat) : Int) = r at c1 q b1 ⊢
  obtain ⟨x', s'⟩ := r
  dsimp only at c1 q b1 ⊢
  have e1 : ev ρ1 x' = (X / 256 ^ k : Nat) := by rw [q, e]; rfl
  split
  · next h => exact ⟨ρ1, c1, b1, by rw [e1, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, h.1]; exact lt))]⟩
  · obtain ⟨ρ2, c2, r, b2⟩ := symLow_sound c1.holds c1.wf b1 (pos size) (by rw [e1]; exact Int.natCast_nonneg _)
    exact ⟨ρ2, c1.then c2, b2, by rw [r, e1]; rfl⟩

theorem valOfTerm_terms (s : Sym) (id : Nat) : (valOfTerm s id).2.terms = s.terms := by
  unfold valOfTerm
  dsimp only
  split
  · split <;> rfl
  · split <;> rfl

/-- Bytes of words. -/
theorem partOfWords_sound {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {ids : List Nat} (hi : ∀ i ∈ ids, i < s.terms.length)
    {k size : Nat} {r : Row × Sym} (h : partOfWords s ids k size = some r) {mem : Nat → Byte} {a : Nat}
    (so : ∀ j, j < size → ∀ i, ids[(k + j) / 4]? = some i → (mem (a + j)).val = den (inpOf ctx s0) ρ s.terms i / 256 ^ ((k + j) % 4) % 256) :
    Got ctx s0 ρ s st (load mem a size) r := by
  have small : ∀ i, den (inpOf ctx s0) ρ s.terms i < 256 ^ 4 := fun i => den_lt wf.words.table (inpOf_lt ctx s0) wf.words.rotrs i
  unfold partOfWords at h
  split at h
  · cases h
  · next id hid =>
    have t1 := valOfTerm_terms s id
    cases hv : valOfTerm s id with
    | mk r0 s1 =>
    rw [hv] at h t1; dsimp only at h t1
    obtain ⟨ρ1, c1, b0, e0, _, _⟩ := valOfTerm_sound H wf (hi id (List.mem_of_getElem? hid)) hv
    split at h
    · next hc =>
      obtain ⟨hk, rfl⟩ := hc
      obtain ⟨id1, h1, h⟩ := Option.map_eq_some_iff.mp h
      have l1 := hi id1 (List.mem_of_getElem? h1)
      cases hv1 : valOfTerm s1 id1 with
      | mk r1 s2 =>
      rw [hv1] at h; dsimp only at h; subst h
      obtain ⟨ρ2, c2, b1, e1, _, _⟩ := valOfTerm_sound c1.holds c1.wf (t1 ▸ l1) hv1
      have same : den (inpOf ctx s0) ρ1 s1.terms id1 = den (inpOf ctx s0) ρ s.terms id1 := by
        rw [t1]; exact (den_agree wf.words.table (fun j rr hrr => ev_agree (wf.words.atoms j rr hrr) c1.agree) l1).symm
      have m0 : load mem a 4 = den (inpOf ctx s0) ρ s.terms id := by
        rw [load_bytes mem 4 a (den (inpOf ctx s0) ρ s.terms id) fun j hj => ?_, Nat.mod_eq_of_lt (small id)]
        have := so j (by omega) id (by rw [show (k + j) / 4 = k / 4 by omega]; exact hid)
        rwa [show (k + j) % 4 = j by omega] at this
      have m1 : load mem (a + 4) 4 = den (inpOf ctx s0) ρ s.terms id1 := by
        rw [load_bytes mem 4 (a + 4) (den (inpOf ctx s0) ρ s.terms id1) fun j hj => ?_, Nat.mod_eq_of_lt (small id1)]
        have := so (4 + j) (by omega) id1 (by rw [show (k + (4 + j)) / 4 = k / 4 + 1 by omega]; exact h1)
        rwa [show (k + (4 + j)) % 4 = j by omega, ← Nat.add_assoc] at this
      refine ⟨ρ2, c1.then c2, bounded_add (bounded_mono c2.mono b0) (bounded_scale _ b1), ?_⟩
      dsimp only
      rw [ev_add, ev_scale, ← ev_agree b0 c2.agree, e0, e1, same, load_add mem 4 a 4, m0, m1, Int.natCast_add, Int.natCast_mul]; rfl
    · split at h
      · next hc =>
        injection h with h; subst h
        have : load mem a size = den (inpOf ctx s0) ρ s.terms id / 256 ^ (k % 4) % 256 ^ size := load_bytes _ _ _ _ fun j hj => by
          rw [so j hj id (by rw [show (k + j) / 4 = k / 4 by omega]; exact hid), show (k + j) % 4 = k % 4 + j by omega, Nat.pow_add, Nat.div_div_eq_div_mul]
        obtain ⟨ρ2, c2, b2, e2⟩ := partOf_sound c1.holds c1.wf b0 e0 (Nat.lt_trans (small id) (by decide)) (k := k % 4) (n := 4) (size := size) hc
        exact ⟨ρ2, c1.then c2, b2, by rw [this]; exact e2⟩
      · cases h

/-! ## Bytes of a value -/

theorem readMutBytes_sound {p : Program} (E : Setting ctx p s0) {mem : Nat → Byte} {mv : SVal} {st : State} : ∀ (size : Nat) {s : Sym} {o : Row} {r : Row × Sym}
    {items rest : Items} {ρ : Nat → Int} {a : Nat},
    readMutBytes ctx s mv o size items = .ok (r, rest) → Holds ctx s0 ρ s st → WF ctx s → mv.bounded s.nvars → bounded s.nvars o → mv.valid ctx s0 ρ →
    (∀ bs, semv ctx s0 ρ mv = .bytes bs → ∀ j : Nat, j < size → ∀ i : Nat, (i : Int) = ev ρ o + j → ∀ c, bs[i]? = some c → (mem (a + j)).val = c) →
    Got ctx s0 ρ s st (load mem a size) r
  | 0, s, o, r, items, rest, ρ, a, h, H, wf, _, _, _, _ => by
    simp only [readMutBytes] at h; have := V.pure_ok h; injection this with h1 _; subst h1
    exact ⟨ρ, Carried.here H wf, bounded_const _ _, by simp [load]⟩
  | n + 1, s, o, r, items, rest, ρ, a, h, H, wf, hbm, hbo, hval, so => by
    simp only [readMutBytes] at h
    obtain ⟨⟨b, s1⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨⟨hi, s2⟩, _, h2, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with h3 _; subst h3
    obtain ⟨bs, hs, i0, ρ1, c1, bb, c, hc, eb⟩ := readMutByte_sound E h1 H wf hbm hbo hval
    have m0 := so bs hs 0 (Nat.succ_pos _) (ev ρ o).toNat (by omega) c hc
    have eo : ev ρ1 (Lin.add o (Lin.const 1)) = ev ρ o + 1 := by rw [ev_add, ev_const, ← ev_agree hbo c1.agree]
    obtain ⟨ρ2, c2, bh, eh⟩ := readMutBytes_sound E n (a := a + 1) h2 c1.holds c1.wf (SVal.bounded_mono c1.mono hbm)
      (bounded_add (bounded_mono c1.mono hbo) (bounded_const _ _)) ((SVal.valid_agree hbm c1.agree).mp hval) fun bs' hs' j hj i hi c' hc' => by
        rw [← semv_agree hbm c1.agree] at hs'
        have := so bs' hs' (j + 1) (by omega) i (by rw [eo] at hi; omega) c' hc'
        rwa [show a + (j + 1) = a + 1 + j by omega] at this
    refine ⟨ρ2, c1.then c2, bounded_add (bounded_mono c2.mono bb) (bounded_scale _ bh), ?_⟩
    dsimp only at eh ⊢
    rw [ev_add, ev_scale, ← ev_agree bb c2.agree, eb, eh]
    simp only [load]
    rw [Nat.add_zero] at m0
    rw [m0]; omega

/-- Two loads that both read the bytes `bs` from `o` on give the same number. -/
private theorem load_same_bytes {mem mem' : Nat → Byte} {bs : List Nat} {a a' o : Nat} (size : Nat) (hlen : o + size ≤ bs.length)
    (so : ∀ j, j < size → ∀ c, bs[o + j]? = some c → (mem (a + j)).val = c)
    (so' : ∀ j, j < size → ∀ c, bs[o + j]? = some c → (mem' (a' + j)).val = c) : load mem a size = load mem' a' size :=
  (load_eq_loadN_bytes size hlen so).trans (load_eq_loadN_bytes size hlen so').symm

theorem readMutSpan_sound {p : Program} (E : Setting ctx p s0) {mem : Nat → Byte} {st : State} :
    ∀ {mv : SVal} {size : Nat} {s : Sym} {o : Row} {r : Row × Sym} {items rest : Items} {ρ : Nat → Int} {a : Nat},
    readMutSpan ctx s mv o size items = .ok (r, rest) → Holds ctx s0 ρ s st → WF ctx s → mv.bounded s.nvars → bounded s.nvars o → mv.valid ctx s0 ρ →
    (∀ bs, semv ctx s0 ρ mv = .bytes bs → ∀ j : Nat, j < size → ∀ i : Nat, (i : Int) = ev ρ o + j → ∀ c, bs[i]? = some c → (mem (a + j)).val = c) →
    Got ctx s0 ρ s st (load mem a size) r
  | .region r0, size, s, o, res, items, rest, ρ, a, h, H, wf, hbm, hbo, hval, so => by
    simp only [readMutSpan] at h
    split at h
    · obtain ⟨ρ', c, bv, base, len, hr, g1, g2, hev⟩ := readSpan_sound E h H wf hbo
      rw [← ev_agree hbo c.agree] at g1 g2 hev
      have hsem : semv ctx s0 ρ (.region r0) = .bytes (runBytes s0 base len) := by simp [semv, hr]
      have hld : load mem a size = load s0.mem (s0.reg base + (ev ρ o).toNat) size :=
        load_same_bytes (o := (ev ρ o).toNat) size (by simp [runBytes]; omega) (fun j hj c' hc' => so _ hsem j hj _ (by omega) c' hc') fun j hj c' hc => by
          unfold runBytes at hc; rw [List.getElem?_map, List.getElem?_range (by omega)] at hc
          injection hc with hc
          rw [Nat.add_assoc]; exact hc
      exact ⟨ρ', c, bv, by rw [hld]; exact hev⟩
    · exact readMutBytes_sound E size h H wf hbm hbo hval so
  | .slice r0 off len, size, s, o, res, items, rest, ρ, a, h, H, wf, hbm, hbo, hval, so => by
    simp only [readMutSpan] at h
    split at h
    · obtain ⟨_, _, e1, h⟩ := V.bind_ok h
      obtain ⟨_, _, e2, h⟩ := V.bind_ok h
      obtain ⟨_, _, e3, h⟩ := V.bind_ok h
      have g1 := entail_sound e1 ρ H.facts; have g2 := entail_sound e2 ρ H.facts; have g3 := entail_sound e3 ρ H.facts
      simp only [ev_sub, ev_add, ev_const] at g3
      have hbo' := bounded_add hbm.1 hbo
      obtain ⟨ρ', c, bv, base, rl, hr, _, _, hev⟩ := readSpan_sound E h H wf hbo'
      rw [← ev_agree hbo' c.agree, ev_add] at hev
      have hsem : semv ctx s0 ρ (.slice r0 off len) = .bytes (sliceBytes s0.mem (s0.reg base) (ev ρ off).toNat (ev ρ len).toNat) := by simp [semv, hr]
      have hld : load mem a size = load s0.mem (s0.reg base + (ev ρ off + ev ρ o).toNat) size :=
        load_same_bytes (o := (ev ρ o).toNat) size (by simp [sliceBytes]; omega) (fun j hj c' hc' => so _ hsem j hj _ (by omega) c' hc') fun j hj c' hc => by
          unfold sliceBytes at hc; rw [List.getElem?_map, List.getElem?_range (by omega)] at hc
          injection hc with hc
          rw [show s0.reg base + (ev ρ off + ev ρ o).toNat + j = s0.reg base + (ev ρ off).toNat + ((ev ρ o).toNat + j) by omega]; exact hc
      exact ⟨ρ', c, bv, by rw [hld]; exact hev⟩
    · exact readMutBytes_sound E size h H wf hbm hbo hval so
  | .inRun k, size, s, o, res, items, rest, ρ, a, h, H, wf, hbm, hbo, hval, so => by
    simp only [readMutSpan] at h
    split at h
    · obtain ⟨ρ', c, bv, nm, base, n, ho, g1, g2, hev⟩ := readInRunSpan_sound E h H wf hbo
      rw [← ev_agree hbo c.agree] at g1 g2 hev
      have hsem : semv ctx s0 ρ (.inRun k) = .bytes ((List.range n).map fun j => (s0.mem (s0.reg base + j)).val) := by simp [semv, ho]
      have hld : load mem a size = load s0.mem (s0.reg base + (ev ρ o).toNat) size :=
        load_same_bytes (o := (ev ρ o).toNat) size (by simp; omega) (fun j hj c' hc' => so _ hsem j hj _ (by omega) c' hc') fun j hj c' hc => by
          rw [List.getElem?_map, List.getElem?_range (by omega)] at hc
          injection hc with hc
          rw [Nat.add_assoc]; exact hc
      exact ⟨ρ', c, bv, by rw [hld]; exact hev⟩
    · exact readMutBytes_sound E size h H wf hbm hbo hval so
  | .mutCall len f args, size, s, o, res, items, rest, ρ, a, h, H, wf, hbm, hbo, hval, so => by
    simp only [readMutSpan] at h
    split at h
    · obtain ⟨bs, hl, hltb, hsem⟩ := SVal.mut_bytes (mv := .mutCall len f args) rfl hval
      have hs : SpanSource ctx s0 ρ (.mutCall len f args) len (fun k => bs.getD k 0) :=
        ⟨bs, rfl, hval, hsem, hl, hltb, rfl⟩
      obtain ⟨ρ', c, bv, g1, g2, _, hev⟩ := readBaseSpan_sound h H wf hbm hbo hs (ev_const _ _)
      rw [← ev_agree hbo c.agree] at g1 g2 hev
      have hld := load_eq_loadN_bytes (mem := mem) (bs := bs) (a := a) (o := (ev ρ o).toNat) size (by omega) fun j hj c' hc' =>
        so bs hsem j hj ((ev ρ o).toNat + j) (by omega) c' hc'
      exact ⟨ρ', c, bv, by rw [hld]; exact hev⟩
    · exact readMutBytes_sound E size h H wf hbm hbo hval so
  | .put base pv vv, size, s, o, res, items, rest, ρ, a, h, H, wf, hbm, hbo, hval, so => by
    simp only [readMutSpan] at h
    split at h
    · next hs1 =>
      simp only [beq_iff_eq] at hs1; subst hs1
      obtain ⟨bs, hsem, o0, ρ', c, bv, z, hz, eb⟩ := readMutByte_sound E h H wf hbm hbo hval
      have m0 := so bs hsem 0 (Nat.zero_lt_succ 0) (ev ρ o).toNat (by omega) z hz
      rw [Nat.add_zero] at m0
      exact ⟨ρ', c, bv, by simp only [load, Nat.mul_zero, Nat.add_zero, m0, eb]⟩
    · split at h
      · next hdisj =>
        simp only [SVal.valid] at hval
        cases hlen : mutValLen ctx base with
        | none => rw [hlen] at hval; exact hval.2.elim
        | some n =>
        rw [hlen] at hval
        obtain ⟨hvbase, hp0, hplt, hvv0, hvvlt⟩ := hval
        obtain ⟨bs0, hlen0, _, hsem0⟩ := SVal.mut_bytes hlen hvbase
        have hsem : semv ctx s0 ρ (.put base pv vv) = .bytes (bs0.set (ev ρ pv).toNat (ev ρ vv).toNat) := by
          simp only [semv, hsem0, Val.bytes]; congr 1; rw [List.map_set, Int.toNat_of_nonneg hvv0]
        simp only [Bool.or_eq_true] at hdisj
        have hne : ∀ j : Nat, j < size → ∀ i : Nat, (i : Int) = ev ρ o + j → i ≠ (ev ρ pv).toNat := by
          intro j hj i hi
          rcases hdisj with hd | hd
          · have g := plain_sound hd ρ H.facts; simp only [ev_sub, ev_add, ev_const] at g; omega
          · have g := plain_sound hd ρ H.facts; simp only [ev_sub, ev_add, ev_const] at g; omega
        exact readMutSpan_sound E h H wf hbm.1 hbo hvbase fun bs' hs' j hj i hi c' hc' => by
          have := Val.bytes_inj (hsem0.symm.trans hs'); subst this
          exact so _ hsem j hj i hi c' (by rw [List.getElem?_set_ne (hne j hj i hi).symm]; exact hc')
      · exact readMutBytes_sound E size h H wf hbm hbo hval so
  | .lin _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _
  | .bool _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _
  | .made _ _ _ _ _ _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _
  | .words _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _
  | .items _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by
    simp only [readMutSpan] at h; exact (refuse_ok h).elim

private theorem readMutBytes_bounds {p : Program} (E : Setting ctx p s0) : ∀ {v : SVal} (size : Nat) {ρ : Nat → Int} {s : Sym} {st : State} {o : Row} {x : Row × Sym} {items rest : Items},
    readMutBytes ctx s v o size items = .ok (x, rest) → Holds ctx s0 ρ s st → WF ctx s → 0 < size →
    v.bounded s.nvars → bounded s.nvars o → v.valid ctx s0 ρ →
    ∃ bs, semv ctx s0 ρ v = .bytes bs ∧ 0 ≤ ev ρ o ∧ (ev ρ o).toNat + size ≤ bs.length := by
  intro v size
  induction size with
  | zero => intro _ _ _ _ _ _ _ _ _ _ pos; omega
  | succ size ih =>
    intro ρ s st o x items rest h H wf _ bv bo valid
    unfold readMutBytes at h
    obtain ⟨⟨_, s1⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨⟨_, s2⟩, _, h2, _⟩ := V.bind_ok h
    obtain ⟨bs, hs, o0, ρ1, c1, _, _, hz, _⟩ := readMutByte_sound E h1 H wf bv bo valid
    cases size with
    | zero => exact ⟨bs, hs, o0, by have := (List.getElem?_eq_some_iff.mp hz).1; omega⟩
    | succ size' =>
      obtain ⟨bs2, hs2, _, hlen2⟩ := ih h2 c1.holds c1.wf (Nat.succ_pos _)
        (SVal.bounded_mono c1.mono bv) (bounded_add (bounded_mono c1.mono bo) (bounded_const _ _)) ((SVal.valid_agree bv c1.agree).mp valid)
      rw [← semv_agree bv c1.agree, hs] at hs2
      have := Val.bytes_inj hs2; subst this
      rw [ev_add, ev_const, ← ev_agree bo c1.agree] at hlen2
      exact ⟨bs, hs, o0, by omega⟩

theorem readMutSpan_bounds {p : Program} (E : Setting ctx p s0) :
    ∀ {v : SVal} {size : Nat} {ρ : Nat → Int} {s : Sym} {st : State} {o : Row} {x : Row × Sym} {items rest : Items},
    readMutSpan ctx s v o size items = .ok (x, rest) → Holds ctx s0 ρ s st → WF ctx s → 0 < size →
    v.bounded s.nvars → bounded s.nvars o → v.valid ctx s0 ρ →
    ∃ bs, semv ctx s0 ρ v = .bytes bs ∧ 0 ≤ ev ρ o ∧ (ev ρ o).toNat + size ≤ bs.length
  | .region r0, size, ρ, s, st, o, x, items, rest, h, H, wf, pos, bv, bo, valid => by
    simp only [readMutSpan] at h
    split at h
    · obtain ⟨ρ', c, _, base, len, hr, g1, g2, _⟩ := readSpan_sound E h H wf bo
      rw [← ev_agree bo c.agree] at g1 g2
      exact ⟨runBytes s0 base len, by simp [semv, hr], g1, by simp [runBytes]; omega⟩
    · exact readMutBytes_bounds E size h H wf pos bv bo valid
  | .slice r0 off len, size, ρ, s, st, o, x, items, rest, h, H, wf, pos, bv, bo, valid => by
    simp only [readMutSpan] at h
    split at h
    · obtain ⟨_, _, e1, h⟩ := V.bind_ok h
      obtain ⟨_, _, e2, h⟩ := V.bind_ok h
      obtain ⟨_, _, e3, h⟩ := V.bind_ok h
      have g1 := entail_sound e1 ρ H.facts; have g2 := entail_sound e2 ρ H.facts; have g3 := entail_sound e3 ρ H.facts
      simp only [ev_sub, ev_add, ev_const] at g3
      obtain ⟨_, _, _, base, _, hr, _, _, _⟩ := readSpan_sound E h H wf (bounded_add bv.1 bo)
      exact ⟨sliceBytes s0.mem (s0.reg base) (ev ρ off).toNat (ev ρ len).toNat, by simp [semv, hr], g2, by simp [sliceBytes]; omega⟩
    · exact readMutBytes_bounds E size h H wf pos bv bo valid
  | .inRun k, size, ρ, s, st, o, x, items, rest, h, H, wf, pos, bv, bo, valid => by
    simp only [readMutSpan] at h
    split at h
    · obtain ⟨ρ', c, _, nm, base, n, ho, g1, g2, _⟩ := readInRunSpan_sound E h H wf bo
      rw [← ev_agree bo c.agree] at g1 g2
      exact ⟨(List.range n).map fun j => (s0.mem (s0.reg base + j)).val, by simp [semv, ho], g1, by simp; omega⟩
    · exact readMutBytes_bounds E size h H wf pos bv bo valid
  | .mutCall len f args, size, ρ, s, st, o, x, items, rest, h, H, wf, pos, bv, bo, valid => by
    simp only [readMutSpan] at h
    split at h
    · obtain ⟨bs, hl, hltb, hsem⟩ := SVal.mut_bytes (mv := .mutCall len f args) rfl valid
      have hs : SpanSource ctx s0 ρ (.mutCall len f args) len (fun k => bs.getD k 0) :=
        ⟨bs, rfl, valid, hsem, hl, hltb, rfl⟩
      obtain ⟨ρ', c, _, g1, g2, _, _⟩ := readBaseSpan_sound h H wf bv bo hs (ev_const _ _)
      rw [← ev_agree bo c.agree] at g1 g2
      exact ⟨bs, hsem, g1, by omega⟩
    · exact readMutBytes_bounds E size h H wf pos bv bo valid
  | .put base pv vv, size, ρ, s, st, o, x, items, rest, h, H, wf, pos, bv, bo, valid => by
    simp only [readMutSpan] at h
    split at h
    · next hs1 =>
      simp only [beq_iff_eq] at hs1; subst hs1
      obtain ⟨bs, hsem, o0, _, _, _, _, hz, _⟩ := readMutByte_sound E h H wf bv bo valid
      exact ⟨bs, hsem, o0, by have := (List.getElem?_eq_some_iff.mp hz).1; omega⟩
    · split at h
      · simp only [SVal.valid] at valid
        cases hlen : mutValLen ctx base with
        | none => rw [hlen] at valid; exact valid.2.elim
        | some n =>
        rw [hlen] at valid
        obtain ⟨hvbase, _, _, hvv0, _⟩ := valid
        obtain ⟨bs0, hlen0, _, hsem0⟩ := SVal.mut_bytes hlen hvbase
        obtain ⟨bs1, hs1, o0, hle1⟩ := readMutSpan_bounds E h H wf pos bv.1 bo hvbase
        have := Val.bytes_inj (hsem0.symm.trans hs1); subst this
        refine ⟨bs0.set (ev ρ pv).toNat (ev ρ vv).toNat, ?_, o0, by simpa using hle1⟩
        simp only [semv, hsem0, Val.bytes]; congr 1; rw [List.map_set, Int.toNat_of_nonneg hvv0]
      · exact readMutBytes_bounds E size h H wf pos bv bo valid
  | .lin _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _
  | .bool _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _
  | .made _ _ _ _ _ _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _
  | .words _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _
  | .items _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by
    simp only [readMutSpan] at h; exact (refuse_ok h).elim

end Ode
