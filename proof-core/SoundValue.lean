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
  · rfl
  · split <;> rfl

/-- Bytes of words. -/
theorem partOfWords_sound {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {ids : List Nat} (hi : ∀ i ∈ ids, i < s.terms.length)
    {k size : Nat} {r : Row × Sym} (h : partOfWords s ids k size = some r) {mem : Nat → Byte} {a : Nat}
    (so : ∀ j, j < size → ∀ i, ids[(k + j) / 4]? = some i → (mem (a + j)).val = den (inpOf ctx s0) ρ s.terms i / 256 ^ ((k + j) % 4) % 256) :
    Got ctx s0 ρ s st (load mem a size) r := by
  have small : ∀ i, den (inpOf ctx s0) ρ s.terms i < 256 ^ 4 := fun i => den_lt wf.words.table (inpOf_lt_vec ctx s0) wf.words.rotrs i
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

theorem seqByteVal_eq {ρ : Nat → Int} {f : String} {args : List (Option SVal)} {k b : Nat}
    (h : CallValue ctx s0 ρ (elemCall f args (Lin.const (k : Int))) (.int b)) :
    seqByteVal ctx.defs f (semvArgs ctx s0 ρ args) k = b := by
  have hevaled : (args.map (fun a => a.getD (.lin (Lin.const (k : Int))))).map (semv ctx s0 ρ) =
      (semvArgs ctx s0 ρ args).map (·.getD (.int k)) := by
    rw [semvArgs_eq, List.map_map, List.map_map]
    refine List.map_congr_left fun oa _ => by cases oa <;> simp [semv]
  unfold CallValue at h
  cases hfd : findDef ctx.defs f with
  | none => rw [hfd] at h; cases h
  | some d =>
    simp only [hfd, hevaled] at h
    have hex : ∃ b' : Nat, Value ctx.defs (d.params.zip ((semvArgs ctx s0 ρ args).map (·.getD (.int k)))) d.body (.int b') := ⟨b, h⟩
    have hseq : seqByteVal ctx.defs f (semvArgs ctx s0 ρ args) k = hex.choose := by
      unfold seqByteVal; simp only [hfd, hex, ↓reduceDIte]
    have heq := Value.unique hex.choose_spec h
    injection heq with heq
    omega

/-- Element `q` of a list that a definition gives: the use of the definition is a number of so many bytes, and those are the bytes of the list there. -/
theorem SVal.elem {ρ : Nat → Int} {len : Nat} {f : String} {args : List (Option SVal)} {eb : Nat} (hv : (SVal.seq len f args eb).valid ctx s0 ρ)
    {idx : Row} {q : Nat} (hq : ev ρ idx = q) (lt : q < len) :
    ∃ b : Nat, b < 256 ^ eb ∧ CallValue ctx s0 ρ (elemCall f args idx) (.int b) ∧
      ∀ bs, semv ctx s0 ρ (.seq len f args eb) = .bytes bs → ∀ j, j < eb → bs[eb * q + j]? = some (b / 256 ^ j % 256) := by
  simp only [SVal.valid] at hv
  obtain ⟨b, hb, val⟩ := hv.2.2 q lt
  have call : ∀ {idx : Row}, ev ρ idx = q → CallValue ctx s0 ρ (elemCall f args idx) (.int b) := fun {idx} hq => by
    unfold CallValue
    have : (elemCall f args idx).args.map (semv ctx s0 ρ) = args.map fun a => match a with | some v => semv ctx s0 ρ v | none => .int q := by
      rw [List.map_map]; refine List.map_congr_left fun a _ => ?_; cases a
      · show semv ctx s0 ρ (.lin idx) = _; simp only [semv, hq]
      · rfl
    rw [this]; exact val
  refine ⟨b, by rwa [Nat.pow_mul] at hb, call hq, fun bs hs j hj => ?_⟩
  have e := seqByteVal_eq (call (idx := Lin.const q) (ev_const ..))
  simp only [semv] at hs
  have := Val.bytes_inj hs; subst this
  have lt' : eb * q + j < len * eb := by
    have : eb * (q + 1) ≤ eb * len := Nat.mul_le_mul_left _ lt
    rw [Nat.mul_succ, Nat.mul_comm eb len] at this; omega
  rw [List.getElem?_map, List.getElem?_range lt', Option.map_some, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, e]

theorem holdBytes_sound {len : Nat} {f : String} {args : List (Option SVal)} {mem : Nat → Byte} {st : State} : ∀ (n : Nat) {s : Sym} {idx : Row} {ρ : Nat → Int} {q a : Nat},
    Holds ctx s0 ρ s st → WF ctx s → (SVal.seq len f args 1).valid ctx s0 ρ → SVal.boundedArgs s.nvars args → bounded s.nvars idx → ev ρ idx = q → q + n ≤ len →
    (∀ bs, semv ctx s0 ρ (.seq len f args 1) = .bytes bs → ∀ j, j < n → ∀ c, bs[q + j]? = some c → (mem (a + j)).val = c) →
    Got ctx s0 ρ s st (load mem a n) (holdBytes f args idx s n)
  | 0, s, idx, ρ, q, a, H, wf, _, _, _, _, _, _ => ⟨ρ, Carried.here H wf, bounded_const _ _, by simp [holdBytes, load]⟩
  | n + 1, s, idx, ρ, q, a, H, wf, hv, ha, hi, eq, le, so => by
    obtain ⟨b, lt, val, bytes⟩ := SVal.elem hv eq (by omega)
    have va : SVal.validArgs ctx s0 ρ args := by simp only [SVal.valid] at hv; exact hv.2.1
    obtain ⟨ρ1, c1, b1, e1⟩ := holdCallRow_sound H wf (elemCall_bounded ha hi) (elemCall_valid va) val (hi := some 256) fun x hx => by injection hx with hx; subst hx; exact lt
    simp only [holdBytes]
    generalize holdCallRow s (elemCall f args idx) (some 256) = r at c1 b1 e1 ⊢
    obtain ⟨r0, s1⟩ := r
    dsimp only at c1 b1 e1 ⊢
    have sb : (SVal.seq len f args 1).bounded s.nvars := ha
    obtain ⟨ρ2, c2, b2, e2⟩ := holdBytes_sound n (idx := Lin.add idx (Lin.const 1)) (q := q + 1) (a := a + 1) c1.holds c1.wf ((SVal.valid_agree sb c1.agree).mp hv)
      (SVal.boundedArgs_mono c1.mono ha) (bounded_add (bounded_mono c1.mono hi) (bounded_const _ _)) (by rw [ev_add, ev_const, ← ev_agree hi c1.agree, eq]; rfl) (by omega)
      fun bs hs j hj c hc => by
        rw [← semv_agree sb c1.agree] at hs
        have := so bs hs (j + 1) (by omega) c (by rw [show q + (j + 1) = q + 1 + j by omega]; exact hc)
        rwa [show a + (j + 1) = a + 1 + j by omega] at this
    generalize holdBytes f args (Lin.add idx (Lin.const 1)) s1 n = r at c2 b2 e2 ⊢
    obtain ⟨r1, s2⟩ := r
    dsimp only at c2 b2 e2 ⊢
    refine ⟨ρ2, c1.then c2, bounded_add (bounded_mono c2.mono b1) (bounded_scale _ b2), ?_⟩
    obtain ⟨bs, hs⟩ : ∃ bs, semv ctx s0 ρ (.seq len f args 1) = .bytes bs := ⟨_, by simp only [semv]; rfl⟩
    have m0 := so bs hs 0 (Nat.succ_pos _) _ (by have := bytes bs hs 0 (by decide); rwa [Nat.one_mul] at this)
    rw [Nat.add_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by simpa using lt)] at m0
    rw [ev_add, ev_scale, ← ev_agree b1 c2.agree, e1, e2]
    simp only [load]
    rw [m0]; omega

theorem readValue_sound {p : Program} (E : Setting ctx p s0) {mem : Nat → Byte} {v : SVal} {st : State} {size : Nat} {s : Sym} {k : Row} {r : Row × Sym}
    {items rest : Items} {ρ : Nat → Int} {a : Nat}
    (h : readValue ctx s v k size items = .ok (r, rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : v.bounded s.nvars) (hk : bounded s.nvars k) (hv : v.valid ctx s0 ρ)
    (so : ∀ bs, semv ctx s0 ρ v = .bytes bs → ∀ j : Nat, j < size → ∀ i : Nat, (i : Int) = ev ρ k + j → ∀ c, bs[i]? = some c → (mem (a + j)).val = c) :
    Got ctx s0 ρ s st (load mem a size) r := by
  unfold readValue at h
  vsplit at h
  · next len f args eb =>
    obtain ⟨_, _, e1, h⟩ := V.bind_ok h
    obtain ⟨_, _, e2, h⟩ := V.bind_ok h
    have p1 := entail_sound e1 ρ H.facts
    have p2 := entail_sound e2 ρ H.facts
    rw [ev_sub, ev_const] at p2
    have c0 : Carried ctx s0 ρ s ρ { s with facts := k :: Lin.sub (Lin.const ((len * eb : Nat) - (size : Int))) k :: s.facts } st :=
      carried_addFacts (Carried.here H wf) (rows := [_, _])
        (fun f m => by rcases List.mem_cons.mp m with rfl | m; · exact p1
                       · rw [List.mem_singleton.mp m, holds_iff, ev_sub, ev_const]; exact p2)
        (fun f m => by rcases List.mem_cons.mp m with rfl | m; · exact hk
                       · rw [List.mem_singleton.mp m]; exact bounded_sub (bounded_const _ _) hk)
    dsimp only at h
    vsplit at h
    · next h1 =>
      subst h1
      have := V.pure_ok h; injection this with h1 _; subst h1
      exact c0.got (holdBytes_sound size (q := (ev ρ k).toNat) c0.holds c0.wf hv hb hk (by omega) (by omega)
        fun bs hs j hj c hc => so bs hs j hj _ (by omega) c hc)
    · vsplit at h
      · next hc =>
        obtain ⟨rfl, hr⟩ := hc
        have := V.pure_ok h; injection this with h1 _; subst h1
        have va : SVal.validArgs ctx s0 ρ args := by simp only [SVal.valid] at hv; exact hv.2.1
        have pos : 0 < eb := by simp only [SVal.valid] at hv; omega
        have split := ev_splitMod ρ k (eb : Int)
        rw [ev_isConst hr, Int.add_zero] at split
        have q0 : 0 ≤ ev ρ (Lin.splitMod k (eb : Int)).1 := by
          rw [split] at p1; exact Int.nonneg_of_mul_nonneg_right p1 (by omega)
        obtain ⟨q, eq⟩ : ∃ q : Nat, ev ρ (Lin.splitMod k (eb : Int)).1 = q := ⟨_, (Int.toNat_of_nonneg q0).symm⟩
        rw [eq, ← Int.natCast_mul] at split
        have lt : q < len := by
          have : eb * q + eb ≤ len * eb := by omega
          rw [← Nat.mul_succ, Nat.mul_comm len eb] at this
          exact Nat.le_of_mul_le_mul_left this pos
        obtain ⟨b, small, val, bytes⟩ := SVal.elem hv eq lt
        obtain ⟨bs, hs⟩ : ∃ bs, semv ctx s0 ρ (.seq len f args eb) = .bytes bs := ⟨_, by simp only [semv]; rfl⟩
        have : load mem a eb = b := by
          rw [load_bytes mem eb a b fun j hj => so bs hs j hj _ (by rw [split]; omega) _ (bytes bs hs j hj), Nat.mod_eq_of_lt small]
        rw [this]
        have bq : bounded s.nvars (Lin.splitMod k (eb : Int)).1 := Nat.le_trans (strip_length _) (by rw [List.length_map]; exact hk)
        exact c0.got (holdCallRow_sound c0.holds c0.wf (elemCall_bounded hb bq) (elemCall_valid va) val (hi := some (256 ^ eb)) fun x hx => by injection hx with hx; subst hx; exact small)
      · exact (refuse_ok h).elim
  · exact readMutBytes_sound E size h H wf hb hk hv so

end Ode
