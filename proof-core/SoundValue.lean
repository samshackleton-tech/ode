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
  have e : (rowOfTerm s id).2.terms = s.terms := by unfold rowOfTerm; dsimp only; split; · rfl
                                                    · split <;> rfl
  unfold valOfTerm; dsimp only; split <;> exact e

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

/-- What a read of `size` bytes of an array from `o` on gives: they are within the array, and the number is theirs, the lowest first. -/
def ReadOf (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (s : Sym) (st : State) (v : SVal) (o : Row) (size : Nat) (r : Row × Sym) : Prop :=
  ∃ bs, semv ctx s0 ρ v = .bytes bs ∧ 0 ≤ ev ρ o ∧ (ev ρ o).toNat + size ≤ bs.length ∧ Got ctx s0 ρ s st (loadN (fun k => bs.getD k 0) (ev ρ o).toNat size) r

/-- Where memory holds those bytes from `a` on, it is the number that stands there. -/
theorem ReadOf.load {ρ : Nat → Int} {s : Sym} {st : State} {v : SVal} {o : Row} {size a : Nat} {r : Row × Sym} {mem : Nat → Byte} (h : ReadOf ctx s0 ρ s st v o size r)
    (so : ∀ bs, semv ctx s0 ρ v = .bytes bs → ∀ j : Nat, j < size → ∀ i : Nat, (i : Int) = ev ρ o + j → ∀ c, bs[i]? = some c → (mem (a + j)).val = c) :
    Got ctx s0 ρ s st (load mem a size) r := by
  obtain ⟨bs, hs, o0, le, got⟩ := h
  rw [load_eq_loadN_bytes size le fun j hj c hc => so bs hs j hj _ (by omega) c hc]; exact got

theorem ReadOf.byte {ρ : Nat → Int} {s s' : Sym} {st : State} {v : SVal} {o b : Row} (h : ReadOf ctx s0 ρ s st v o 1 (b, s')) :
    ∃ bs z, semv ctx s0 ρ v = .bytes bs ∧ 0 ≤ ev ρ o ∧ bs[(ev ρ o).toNat]? = some z ∧ ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars b ∧ ev ρ' b = (z : Int) := by
  obtain ⟨bs, hs, o0, le, ρ', c, bb, e⟩ := h
  have lt : (ev ρ o).toNat < bs.length := by omega
  exact ⟨bs, bs[(ev ρ o).toNat], hs, o0, List.getElem?_eq_getElem lt, ρ', c, bb, by
    rw [e]; simp only [loadN, Nat.mul_zero, Nat.add_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]⟩

/-- A state that knows more is as good. -/
theorem ReadOf.after {ρ : Nat → Int} {s s1 : Sym} {st : State} {v : SVal} {o : Row} {size : Nat} {r : Row × Sym} (h : ReadOf ctx s0 ρ s1 st v o size r)
    (c : Carried ctx s0 ρ s ρ s1 st) : ReadOf ctx s0 ρ s st v o size r :=
  let ⟨bs, hs, o0, le, ρ', c', b, e⟩ := h; ⟨bs, hs, o0, le, ρ', c.then c', b, e⟩

/-- An array with a place replaced. -/
theorem semv_put {ρ : Nat → Int} {base : SVal} {p v : Row} (valid : (SVal.put base p v).valid ctx s0 ρ) :
    ∃ bs, semv ctx s0 ρ base = .bytes bs ∧ semv ctx s0 ρ (.put base p v) = .bytes (bs.set (ev ρ p).toNat (ev ρ v).toNat) ∧
      base.valid ctx s0 ρ ∧ 0 ≤ ev ρ p ∧ (ev ρ p).toNat < bs.length ∧ 0 ≤ ev ρ v := by
  simp only [SVal.valid] at valid
  cases hlen : mutValLen ctx base with
  | none => rw [hlen] at valid; exact valid.2.elim
  | some n =>
    rw [hlen] at valid
    obtain ⟨vb, p0, pn, v0, _⟩ := valid
    obtain ⟨bs, hl, _, hs⟩ := SVal.mut_bytes hlen vb
    exact ⟨bs, hs, by simp only [semv, hs, Val.bytes]; congr 1; rw [List.map_set, Int.toNat_of_nonneg v0], vb, p0, by omega, v0⟩

/-- Bytes that a replaced place is not among are those of the array beneath. -/
theorem ReadOf.under {ρ : Nat → Int} {s : Sym} {st : State} {base : SVal} {p v o : Row} {size : Nat} {r : Row × Sym} (h : ReadOf ctx s0 ρ s st base o size r)
    (valid : (SVal.put base p v).valid ctx s0 ρ) (apart : ev ρ o + size ≤ ev ρ p ∨ ev ρ p < ev ρ o) : ReadOf ctx s0 ρ s st (.put base p v) o size r := by
  obtain ⟨bs, hs, o0, le, got⟩ := h
  obtain ⟨bs', hs', whole, _, p0, _, _⟩ := semv_put valid
  have := Val.bytes_inj (hs.symm.trans hs'); subst this
  refine ⟨_, whole, o0, by rw [List.length_set]; exact le, ?_⟩
  rw [loadN_congr (g := fun k => bs.getD k 0) size fun j hj => by
    simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_set_ne (by omega)]]
  exact got

theorem readStanding_sound {p : Program} (E : Setting ctx p s0) {st : State} {v : SVal} {size : Nat} {s : Sym} {o : Row} {assumed : Bool} {r : Row × Sym} {items rest : Items} {ρ : Nat → Int}
    (h : readStanding ctx s v o size assumed items = .ok (r, rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (bv : v.bounded s.nvars) (bo : bounded s.nvars o) (valid : v.valid ctx s0 ρ)
    (hass : assumed = true → ∃ bs, semv ctx s0 ρ v = .bytes bs ∧ 0 ≤ ev ρ o ∧ ev ρ o + (size : Int) ≤ (bs.length : Int)) :
    ReadOf ctx s0 ρ s st v o size r := by
  unfold readStanding at h
  obtain ⟨x, s'⟩ := r
  cases v with
  | region r0 =>
    obtain ⟨ρ', c, b, base, len, hr, g1, g2, e⟩ := readSpan_sound E h H wf bo (fun ha b' l' hr' => by
      obtain ⟨bs, hbs, ho0, hle⟩ := hass ha
      simp only [semv, hr'] at hbs
      have := Val.bytes_inj hbs; subst this
      simpa [runBytes] using And.intro ho0 hle)
    rw [← ev_agree bo c.agree] at g1 g2 e
    have le : (ev ρ o).toNat + size ≤ (runBytes s0 base len).length := by simp [runBytes]; omega
    refine ⟨runBytes s0 base len, by simp only [semv, hr], g1, le, ρ', c, b, ?_⟩
    rw [e, load_eq_loadN_bytes (bs := runBytes s0 base len) (o := (ev ρ o).toNat) size le fun j hj c' hc => ?_]
    unfold runBytes at hc; rw [List.getElem?_map, List.getElem?_range (by omega)] at hc
    injection hc with hc; rw [Nat.add_assoc]; exact hc
  | slice r0 off len =>
    obtain ⟨_, _, e1, h⟩ := V.bind_ok h; obtain ⟨_, _, e2, h⟩ := V.bind_ok h; obtain ⟨_, _, e3, h⟩ := V.bind_ok h
    have g1 := entail_sound e1 ρ H.facts; have g2 := entail_sound e2 ρ H.facts; have g3 := entail_sound e3 ρ H.facts
    simp only [ev_sub, ev_add, ev_const] at g3
    have bo' := bounded_add bv.1 bo
    obtain ⟨ρ', c, b, base, rl, hr, _, _, e⟩ := readSpan_sound E h H wf bo' (fun ha => by cases ha)
    rw [← ev_agree bo' c.agree, ev_add] at e
    have le : (ev ρ o).toNat + size ≤ (sliceBytes s0.mem (s0.reg base) (ev ρ off).toNat (ev ρ len).toNat).length := by simp [sliceBytes]; omega
    refine ⟨_, by simp only [semv, hr], g2, le, ρ', c, b, ?_⟩
    rw [e, load_eq_loadN_bytes (bs := sliceBytes s0.mem (s0.reg base) (ev ρ off).toNat (ev ρ len).toNat) (o := (ev ρ o).toNat) size le fun j hj c' hc => ?_]
    unfold sliceBytes at hc; rw [List.getElem?_map, List.getElem?_range (by omega)] at hc
    injection hc with hc
    rw [show s0.reg base + (ev ρ off + ev ρ o).toNat + j = s0.reg base + (ev ρ off).toNat + ((ev ρ o).toNat + j) by omega]; exact hc
  | inSlice k off len =>
    obtain ⟨_, _, e1, h⟩ := V.bind_ok h; obtain ⟨_, _, e2, h⟩ := V.bind_ok h; obtain ⟨_, _, e3, h⟩ := V.bind_ok h
    have g1 := entail_sound e1 ρ H.facts; have g2 := entail_sound e2 ρ H.facts; have g3 := entail_sound e3 ρ H.facts
    simp only [ev_sub, ev_add, ev_const] at g3
    have bo' := bounded_add bv.1 bo
    obtain ⟨ρ', c, b, nm, base, rl, ho, _, _, e⟩ := readInRunSpan_sound E h H wf bo' (fun ha => by cases ha)
    rw [← ev_agree bo' c.agree, ev_add] at e
    have le : (ev ρ o).toNat + size ≤ (sliceBytes s0.mem (s0.reg base) (ev ρ off).toNat (ev ρ len).toNat).length := by simp [sliceBytes]; omega
    refine ⟨_, by simp only [semv, ho], g2, le, ρ', c, b, ?_⟩
    rw [e, load_eq_loadN_bytes (bs := sliceBytes s0.mem (s0.reg base) (ev ρ off).toNat (ev ρ len).toNat) (o := (ev ρ o).toNat) size le fun j hj c' hc => ?_]
    unfold sliceBytes at hc; rw [List.getElem?_map, List.getElem?_range (by omega)] at hc
    injection hc with hc
    rw [show s0.reg base + (ev ρ off + ev ρ o).toNat + j = s0.reg base + (ev ρ off).toNat + ((ev ρ o).toNat + j) by omega]; exact hc
  | inRun k =>
    obtain ⟨ρ', c, b, nm, base, n, ho, g1, g2, e⟩ := readInRunSpan_sound E h H wf bo (fun ha nm' base' n' ho' => by
      obtain ⟨bs, hbs, ho0, hle⟩ := hass ha
      simp only [semv, ho'] at hbs
      have := Val.bytes_inj hbs; subst this
      simpa using And.intro ho0 hle)
    rw [← ev_agree bo c.agree] at g1 g2 e
    have le : (ev ρ o).toNat + size ≤ ((List.range (n.val s0)).map fun j => (s0.mem (s0.reg base + j)).val).length := by simp; omega
    refine ⟨_, by simp only [semv, ho], g1, le, ρ', c, b, ?_⟩
    rw [e, load_eq_loadN_bytes (bs := (List.range (n.val s0)).map fun j => (s0.mem (s0.reg base + j)).val) (o := (ev ρ o).toNat) size le fun j hj c' hc => ?_]
    rw [List.getElem?_map, List.getElem?_range (by omega)] at hc
    injection hc with hc; rw [Nat.add_assoc]; exact hc
  | mutCall len f args =>
    obtain ⟨bs, hl, small, hs⟩ := SVal.mut_bytes (mv := .mutCall len f args) rfl valid
    obtain ⟨ρ', c, b, g1, g2, _, e⟩ := readBaseSpan_sound h H wf bv bo (bounded_const _ _) (f := fun k => bs.getD k 0) ⟨bs, rfl, valid, hs, hl, small, rfl⟩ (ev_const _ _) (fun ha => by
      obtain ⟨bs', hbs', ho0, hle⟩ := hass ha
      have := Val.bytes_inj (hs.symm.trans hbs'); subst this
      exact ⟨ho0, by rw [← hl]; exact hle⟩)
    rw [← ev_agree bo c.agree] at g1 g2 e
    exact ⟨bs, hs, g1, by omega, ρ', c, b, e⟩
  | _ => exact (refuse_ok h).elim

end Ode
