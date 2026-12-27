import SoundValue
/-!
# Soundness: words, on symbols

What the evaluator reads where words stand, and what it makes of an operation on words. Each lemma ends in `GotWord`: a row was
found, and it is the number of the word meant.
-/
namespace Ode
open Arithmetic

variable {ctx : Ctx} {s0 : State}

def GotWord (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (s : Sym) (st : State) (w : Nat) (r : Row × Sym) : Prop := w < W32 ∧ Got ctx s0 ρ s st w r

/-! ## The words that bytes in memory are -/

/-- The value `v` is the `n` bytes that stand in this memory from `a` on. -/
def BytesAt (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (v : SVal) (mem : Nat → Byte) (a n : Nat) : Prop :=
  semv ctx s0 ρ v = .bytes ((List.range n).map fun k => (mem (a + k)).val)

/-- The words of such bytes, where they are so many times four. -/
theorem BytesAt.words {ρ : Nat → Int} {v : SVal} {mem : Nat → Byte} {a n : Nat} (h : BytesAt ctx s0 ρ v mem a (4 * n)) :
    (∃ l ws, semv ctx s0 ρ v = .list l ∧ toWords l = some ws) ∧
    builtin "words" [semv ctx s0 ρ v] = some (semv ctx s0 ρ (.words v)) ∧
    semv ctx s0 ρ (.words v) = .list ((List.range n).map fun i => .word (load mem (a + 4 * i) 4)) := by
  have w := toWords_mem mem n a
  have e : semv ctx s0 ρ v = .list ((List.range (4 * n)).map fun k => Val.int ((mem (a + k)).val : Nat)) := by
    rw [h, Val.bytes, List.map_map]; rfl
  have m : semv ctx s0 ρ (.words v) = .list ((List.range n).map fun i => .word (load mem (a + 4 * i) 4)) := by
    simp only [semv, e, w, Option.getD_some]
  exact ⟨⟨_, _, e, w⟩, by rw [m, e]; simp [builtin, w], m⟩

/-- Bytes whose words are spoken of are so many times four. -/
theorem BytesAt.fours {ρ : Nat → Int} {v : SVal} {mem : Nat → Byte} {a n : Nat} (h : BytesAt ctx s0 ρ v mem a n) (valid : (SVal.words v).valid ctx s0 ρ) : ∃ m, n = 4 * m := by
  obtain ⟨_, l, ws, e, w⟩ := valid
  rw [h, Val.bytes] at e; injection e with e
  have := toWords_length w
  rw [← e] at this
  exact ⟨ws.length, by simpa using this⟩

/-- A run of bytes given to read, or a part of one: where it stands, and its length as a row. -/
theorem bytesAt_region {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) {r base : Nat} {len : RegionLen}
    (hreg : ctx.contract.regions[r]? = some (base, len)) : BytesAt ctx s0 ρ (.region r) s0.mem (s0.reg base) (len.val s0) ∧ ev ρ len.row = (len.val s0 : Int) :=
  ⟨by simp only [BytesAt, semv, hreg, runBytes], RegionLen.ev_row H.entry len (regions_lt (List.mem_of_getElem? hreg)).2⟩

theorem bytesAt_slice {ρ : Nat → Int} {r base : Nat} {len : RegionLen} {off n : Row} (hreg : ctx.contract.regions[r]? = some (base, len)) :
    BytesAt ctx s0 ρ (.slice r off n) s0.mem (s0.reg base + (ev ρ off).toNat) (ev ρ n).toNat := by
  simp only [BytesAt, semv, hreg, sliceBytes]

/-- A memory in which the bytes of an array stand, and from where on: its own at entry, for one that the function was given. -/
noncomputable def home (ctx : Ctx) (s0 : State) (ρ : Nat → Int) : SVal → (Nat → Byte) × Nat
  | .region r => (s0.mem, s0.reg ((ctx.contract.regions[r]?).elim 0 (·.1)))
  | .inRun w => (s0.mem, s0.reg ((ctx.contract.outs[w]?).elim 0 (·.2.1)))
  | v => (fun k => Fin.ofNat 256 (match semv ctx s0 ρ v with | .list l => (match l[k]? with | some (.int b) => b.toNat | _ => 0) | _ => 0), 0)

theorem home_at {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) {v : SVal} {len : Row} (hl : arrayLen ctx v = some len)
    (valid : v.valid ctx s0 ρ) : BytesAt ctx s0 ρ v (home ctx s0 ρ v).1 (home ctx s0 ρ v).2 (ev ρ len).toNat := by
  -- of any other array than one that the function was given
  have other : ∀ {v : SVal} {bs : List Nat}, semv ctx s0 ρ v = .bytes bs → (∀ b ∈ bs, b < 256) →
      BytesAt ctx s0 ρ v (fun k => Fin.ofNat 256 (match semv ctx s0 ρ v with | .list l => (match l[k]? with | some (.int b) => b.toNat | _ => 0) | _ => 0)) 0 bs.length := by
    intro v bs e small
    unfold BytesAt
    rw [e]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have := small _ (List.getElem_mem h1)
    simp [Val.bytes, List.getElem?_eq_getElem h1, Nat.mod_eq_of_lt this]
  cases v with
  | region r =>
    obtain ⟨⟨base, l⟩, hreg, rfl⟩ := Option.map_eq_some_iff.mp hl
    obtain ⟨at_, e⟩ := bytesAt_region H hreg
    simpa only [home, hreg, Option.elim, e, Int.toNat_natCast] using at_
  | inRun w =>
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hl
    obtain ⟨⟨_, base, n'⟩, ho, rfl⟩ := Option.map_eq_some_iff.mp hn
    simp only [BytesAt, home, semv, ho, Option.elim, ev_const, Int.toNat_natCast]
  | slice r off n =>
    obtain ⟨⟨base, l⟩, hreg, rfl⟩ := Option.map_eq_some_iff.mp hl
    have := other (bytesAt_slice (ρ := ρ) (off := off) (n := n) hreg) fun b hb => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; exact (s0.mem _).isLt
    simpa only [home, List.length_map, List.length_range] using this
  | _ =>
    simp only [arrayLen, Option.map_eq_some_iff] at hl
    obtain ⟨n, hn, rfl⟩ := hl
    obtain ⟨bs, rfl, small, e⟩ := SVal.mut_bytes hn valid
    simpa only [home, ev_const, Int.toNat_natCast] using other e small

/-! ## A word of an array -/

/-- These bytes are of one word, which is within the array, and the array is as it was at entry. -/
theorem givenWord_spec {ρ : Nat → Int} {v : SVal} {o : Row} {size base k r : Nat} (h : givenWord ctx v o size = some (base, k, r)) :
    ev ρ o = (4 * k + r : Nat) ∧ r + size ≤ 4 ∧ ∃ n, 4 * k + 4 ≤ n ∧ semv ctx s0 ρ v = .bytes ((List.range n).map fun j => (s0.mem (s0.reg base + j)).val) := by
  unfold givenWord at h
  dsimp only at h
  split at h
  next base' n c hh hn hc =>
    split at h
    next hw =>
      injection h with h; injection h with e1 h; injection h with e2 e3; subst e1 e2 e3
      obtain ⟨c4, cn⟩ := hw
      obtain ⟨i, hi, hc⟩ := Option.bind_eq_some_iff.mp hc
      have ei : i = (c : Int) := by
        unfold Int.toNat? at hc
        split at hc
        · injection hc with hc; subst hc; rfl
        · cases hc
      refine ⟨by rw [ev_isConst (ρ := ρ) hi, ei]; omega, c4, n, cn, ?_⟩
      cases v with
      | region r =>
        obtain ⟨⟨b, l⟩, hreg, hh⟩ := Option.bind_eq_some_iff.mp hh
        dsimp only at hh
        split at hh <;> cases hh
        simp only [mutValLen, hreg] at hn
        cases l with
        | reg _ => cases hn
        | const m => injection hn with hn; subst hn; simp only [semv, hreg, runBytes, RegionLen.val]
      | inRun w =>
        obtain ⟨⟨_, b, m⟩, ho, hh⟩ := Option.bind_eq_some_iff.mp hh
        dsimp only at hh
        split at hh <;> cases hh
        simp only [mutValLen, ho, Option.map_some, Option.some.injEq] at hn
        subst hn
        simp only [semv, ho]
      | _ => cases hh
    next => cases h
  next => cases h

/-- Some bytes of a word that the function was given, read as a part of the unknown for it. -/
theorem wordPart_sound {s : Sym} {st : State} {base k r size : Nat} {x : Row × Sym} {items rest : Items} {ρ : Nat → Int}
    (h : (do let (id, s) ← withTab s (intern (.input base k)); pure (partOf (valOfTerm s id).2 (valOfTerm s id).1 r 4 size) : V (Row × Sym)) items = .ok (x, rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hr : r + size ≤ 4) : Got ctx s0 ρ s st (load s0.mem (s0.reg base + (4 * k + r)) size) x := by
  obtain ⟨⟨id, s1⟩, _, h1, h⟩ := V.bind_ok h
  have := V.pure_ok h1; injection this with e _; injection e with e1 e2; subst e1 e2
  have := V.pure_ok h; injection this with e _; subst e
  have S := input_step (inp := inpOf ctx s0) (ρ := ρ) (nv := s.nvars) (t := s.tab) (j := base) (k := k)
    ⟨wf.words.table, wf.words.atoms, wf.words.rotrs⟩
  have c1 := Carried.terms H wf S.ext S.ok
  obtain ⟨ρ2, c2, b, e, _, _⟩ := valOfTerm_sound (r := (valOfTerm _ _).1) (s' := (valOfTerm _ _).2) c1.holds c1.wf S.lt rfl
  have small : load s0.mem (s0.reg base + 4 * k) 4 < 256 ^ 4 := load_lt_pow256 _ _ _
  have word : ev ρ2 (valOfTerm { s with tab := (intern (.input base k) s.tab).2 } (intern (.input base k) s.tab).1).1 = (load s0.mem (s0.reg base + 4 * k) 4 : Nat) := by
    rw [e]
    show ((den (inpOf ctx s0) ρ (intern (.input base k) s.tab).2.list _ : Nat) : Int) = _
    rw [S.den, inpOf]
  obtain ⟨ρ3, c3, b3, e3⟩ := partOf_sound c2.holds c2.wf b word (Nat.lt_trans small (by decide)) (k := r) (n := 4) (size := size) hr
  refine ⟨ρ3, (c1.then c2).then c3, b3, ?_⟩
  rw [e3, load_bytes s0.mem size (s0.reg base + (4 * k + r)) (load s0.mem (s0.reg base + 4 * k) 4 / 256 ^ r) fun j hj => ?_]
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, load_byteAt_gen 4 _ (r + j) s0.mem (by omega), Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]

/-- Some bytes of an array, one after the other, as a number: where `mem` holds them from `a` on, the number that stands there. -/
theorem readArray_sound {p : Program} (E : Setting ctx p s0) {mem : Nat → Byte} {v : SVal} {st : State} {s : Sym} {o : Row} {size : Nat} {x : Row × Sym} {items rest : Items}
    {ρ : Nat → Int} {a : Nat} (h : readArray ctx s v o size items = .ok (x, rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (bv : v.bounded s.nvars) (bo : bounded s.nvars o)
    (valid : v.valid ctx s0 ρ)
    (so : ∀ bs, semv ctx s0 ρ v = .bytes bs → ∀ j : Nat, j < size → ∀ i : Nat, (i : Int) = ev ρ o + j → ∀ c, bs[i]? = some c → (mem (a + j)).val = c) :
    Got ctx s0 ρ s st (load mem a size) x := by
  unfold readArray at h
  cases hg : givenWord ctx v o size with
  | none => simp only [hg] at h; exact readMutBytes_sound E size h H wf bv bo valid so
  | some bk =>
    obtain ⟨base, k, r⟩ := bk
    simp only [hg] at h
    obtain ⟨eo, hr, n, hn, hv⟩ := givenWord_spec (s0 := s0) (ρ := ρ) hg
    have same : load mem a size = load s0.mem (s0.reg base + (4 * k + r)) size := by
      rw [load_bytes mem size a (load s0.mem (s0.reg base + (4 * k + r)) size) fun j hj => ?_, Nat.mod_eq_of_lt (load_lt_pow256 _ _ _)]
      rw [so _ hv j hj (4 * k + r + j) (by omega) (s0.mem (s0.reg base + (4 * k + r) + j)).val (by
        rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, ← Nat.add_assoc (s0.reg base)]), load_byteAt_gen size _ j s0.mem hj]
    rw [same]
    exact wordPart_sound h H wf hr

/-- One byte of an array: it is within that, and the number is what it is. -/
theorem readArray_byte {p : Program} (E : Setting ctx p s0) {v : SVal} {st : State} {s s' : Sym} {o b : Row} {items rest : Items} {ρ : Nat → Int}
    (h : readArray ctx s v o 1 items = .ok ((b, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (bv : v.bounded s.nvars) (bo : bounded s.nvars o) (valid : v.valid ctx s0 ρ) :
    ∃ bs z, semv ctx s0 ρ v = .bytes bs ∧ 0 ≤ ev ρ o ∧ bs[(ev ρ o).toNat]? = some z ∧ ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars b ∧ ev ρ' b = (z : Int) := by
  unfold readArray at h
  cases hg : givenWord ctx v o 1 with
  | none =>
    simp only [hg, readMutBytes] at h
    obtain ⟨⟨x, s1⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨⟨y, s2⟩, _, h2, h⟩ := V.bind_ok h
    have := V.pure_ok h2; injection this with e _; injection e with e1 e2; subst e1 e2
    have := V.pure_ok h; injection this with e _; injection e with e1 e2; subst e1 e2
    obtain ⟨bs, hs, i0, ρ1, c1, bb, z, hz, eb⟩ := readMutByte_sound E h1 H wf bv bo valid
    exact ⟨bs, z, hs, i0, hz, ρ1, c1, bounded_add bb (bounded_scale _ (bounded_const _ _)), by rw [ev_add, ev_scale, ev_const, eb]; omega⟩
  | some bk =>
    obtain ⟨base, k, r⟩ := bk
    simp only [hg] at h
    obtain ⟨eo, hr, n, hn, hv⟩ := givenWord_spec (s0 := s0) (ρ := ρ) hg
    obtain ⟨ρ', c, b', e⟩ := wordPart_sound h H wf hr
    refine ⟨_, _, hv, by omega, by rw [eo, Int.toNat_natCast, List.getElem?_map, List.getElem?_range (by omega)]; rfl, ρ', c, b', ?_⟩
    rw [e]; simp only [load, Nat.mul_zero, Nat.add_zero]

theorem readWord_sound {p : Program} (E : Setting ctx p s0) {s : Sym} {v : SVal} {i : Row} {x : Row × Sym} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : readWord ctx s v i items = .ok (x, rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (bv : v.bounded s.nvars) (bi : bounded s.nvars i)
    (valid : (SVal.words v).valid ctx s0 ρ) :
    0 ≤ ev ρ i ∧ ∃ w ws, GotWord ctx s0 ρ s st w x ∧ semv ctx s0 ρ (.words v) = .list ws ∧ ws[(ev ρ i).toNat]? = some (.word w) := by
  unfold readWord at h
  obtain ⟨_, _, h0, h⟩ := V.bind_ok h
  obtain ⟨_, _, h1, h⟩ := V.bind_ok h
  obtain ⟨_, _, h2, h⟩ := V.bind_ok h
  have o0 := entail_sound h0 ρ H.facts
  have i0 := entail_sound h1 ρ H.facts
  have i1 := entail_sound h2 ρ H.facts
  cases hl : arrayLen ctx v with
  | none => simp only [hl, Option.getD_none, ev_sub, ev_const, ev_scale] at i1; omega
  | some len =>
  simp only [hl, Option.getD_some, ev_sub, ev_const, ev_scale] at i1
  -- the array, and where these bytes stand in it
  obtain ⟨l, hr, br, vr, bo, at_⟩ : ∃ l, arrayLen ctx v.partOf.1 = some l ∧ v.partOf.1.bounded s.nvars ∧ v.partOf.1.valid ctx s0 ρ ∧ bounded s.nvars v.partOf.2 ∧
      BytesAt ctx s0 ρ v (home ctx s0 ρ v.partOf.1).1 ((home ctx s0 ρ v.partOf.1).2 + (ev ρ v.partOf.2).toNat) (ev ρ len).toNat := by
    have whole := home_at H hl valid.1
    cases v with
    | slice r off n =>
      obtain ⟨⟨base, l⟩, hreg, rfl⟩ := Option.map_eq_some_iff.mp hl
      exact ⟨l.row, by simp only [SVal.partOf, arrayLen, hreg, Option.map_some], trivial, trivial, bv.1, by simpa only [SVal.partOf, home, hreg, Option.elim] using bytesAt_slice hreg⟩
    | _ => exact ⟨len, hl, bv, valid.1, bounded_const _ _, by simpa only [SVal.partOf, ev_const, Int.toNat_zero, Nat.add_zero] using whole⟩
  obtain ⟨m, hm⟩ := at_.fours valid
  rw [hm] at at_
  have got := readArray_sound E (mem := (home ctx s0 ρ v.partOf.1).1) (a := (home ctx s0 ρ v.partOf.1).2 + (ev ρ v.partOf.2).toNat + 4 * (ev ρ i).toNat) h H wf br
    (bounded_add bo (bounded_scale _ bi)) vr fun bs hs j _ i' hi c hc => by
      have e := Val.bytes_inj (hs.symm.trans (home_at H hr vr)); subst e
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ hc)
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      rw [ev_add, ev_scale] at hi
      rw [List.getElem_range, show (home ctx s0 ρ v.partOf.1).2 + (ev ρ v.partOf.2).toNat + 4 * (ev ρ i).toNat + j = (home ctx s0 ρ v.partOf.1).2 + i' by omega]
  refine ⟨i0, _, _, ⟨load_lt _ _ 4, got⟩, at_.words.2.2, ?_⟩
  rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some]

/-! ## Operations -/

theorem low_word {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {x : Row} (bx : bounded s.nvars x) (x0 : 0 ≤ ev ρ x)
    {w : Nat} (e : (ev ρ x).toNat % W32 = w) : GotWord ctx s0 ρ s st w (symLow s x W32i) := by
  obtain ⟨ρ', c, v, b⟩ := symLow_sound H wf bx (by decide : (0 : Int) < W32i) x0
  have lt : w < W32 := by rw [← e]; exact Nat.mod_lt _ (by decide)
  exact ⟨lt, ρ', c, b, by rw [v, ← e]; unfold W32i W32; omega⟩

theorem wordOp_sound {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {op : String} {a b : Row} {x y : Nat}
    (ba : bounded s.nvars a) (bb : bounded s.nvars b) (ea : ev ρ a = x) (eb : ev ρ b = y) (hx : x < W32) (hy : y < W32)
    {r : Row × Sym} {items rest : Items} (h : wordOp s op a b items = .ok (r, rest)) :
    ∃ w, GotWord ctx s0 ρ s st w r ∧ wordop op x y = some (.word w) := by
  have small : ∀ {z : Nat}, z < W32 → z < M64 := fun h => Nat.lt_trans h (by decide)
  have hax : EV.sem ρ s.nvars x (.lin a) := ⟨small hx, ea.symm, ba⟩
  have hby : EV.sem ρ s.nvars y (.lin b) := ⟨small hy, eb.symm, bb⟩
  -- bit by bit
  have bits : ∀ {m : V (EV × Sym)} {z : Nat} {it : Items}, z < W32 →
      (∀ v s' it' r', m it' = .ok ((v, s'), r') → ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EV.sem ρ' s'.nvars z v) →
      (do match ← m with
          | (.lin r, s) => pure (r, s)
          | _ => refuse "an operation of words that gives no number" : V (Row × Sym)) it = .ok (r, rest) → GotWord ctx s0 ρ s st z r := by
    intro m z it lt hm h
    obtain ⟨⟨v, s'⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨ρ', c, sem⟩ := hm _ _ _ _ h1
    cases v with
    | lin q =>
      have := V.pure_ok h; injection this with e _; subst e
      exact ⟨lt, ρ', c, sem.2.2, sem.2.1.symm⟩
    | _ => exact (refuse_ok h).elim
  unfold wordOp at h
  dsimp only at h
  split at h
  · next hop =>
    have := V.pure_ok h; injection this with e _; subst e
    refine ⟨_, low_word H wf (bounded_add ba bb) (by rw [ev_add]; omega) rfl, ?_⟩
    rw [ev_add, ea, eb]; simp only [wordop, hop, if_true]
    congr 2
  split at h
  · next h1 hop =>
    have := V.pure_ok h; injection this with e _; subst e
    refine ⟨_, low_word H wf (bounded_sub (bounded_add ba (bounded_const _ _)) bb) (by rw [ev_sub, ev_add, ev_const, ea, eb]; unfold W32 at hx hy; unfold W32i; omega) rfl, ?_⟩
    rw [ev_sub, ev_add, ev_const, ea, eb]; simp only [wordop, h1, hop, if_true, Bool.false_eq_true, if_false]
    congr 2
    unfold W32 at hx hy ⊢; unfold W32i; omega
  split at h
  · next h1 h2 hop =>
    have times : ∀ {k : Int} {c : Row} {z q : Nat}, bounded s.nvars c → ev ρ c = z → k = q → GotWord ctx s0 ρ s st (q * z % W32) (symLow s (Lin.scale k c) W32i) :=
      fun {k c z q} bc ec ek => low_word H wf (bounded_scale _ bc) (by rw [ev_scale, ec, ek]; exact Int.natCast_nonneg (q * z)) (by
        rw [ev_scale, ec, ek, show ((q : Int) * (z : Int)) = ((q * z : Nat) : Int) by simp, Int.toNat_natCast])
    simp only [wordop, h1, h2, hop, if_true, Bool.false_eq_true, if_false]
    vsplit at h
    · next k hk =>
      have := V.pure_ok h; injection this with e _; subst e
      exact ⟨_, times bb eb (by rw [← ea, ev_isConst hk]), rfl⟩
    · next k _ hk =>
      have := V.pure_ok h; injection this with e _; subst e
      exact ⟨_, times ba ea (by rw [← eb, ev_isConst hk]), by rw [Nat.mul_comm]⟩
    · exact (refuse_ok h).elim
  split at h
  · next h1 h2 h3 hop =>
    simp only [wordop, h1, h2, h3, hop, if_true, Bool.false_eq_true, if_false]
    exact ⟨_, bits (Nat.xor_lt_two_pow (n := 32) hx hy) (fun v s' it' r' e => by
      obtain ⟨ρ', c, _, sem⟩ := symXor_sound e H wf x y hax hby; exact ⟨ρ', c, sem⟩) h, rfl⟩
  split at h
  · next h1 h2 h3 h4 hop =>
    simp only [wordop, h1, h2, h3, h4, hop, if_true, Bool.false_eq_true, if_false]
    have lt : x &&& y < W32 := Nat.lt_of_le_of_lt Nat.and_le_left hx
    exact ⟨_, bits lt (fun v s' it' r' e => by
      obtain ⟨ρ', c, sem⟩ := symAnd_sound (fun _ hc => by cases hc) (fun _ hc => by cases hc) e H wf x y hax hby
      rw [Nat.mod_eq_of_lt (small lt)] at sem; exact ⟨ρ', c, sem⟩) h, rfl⟩
  split at h
  · next h1 h2 h3 h4 h5 hop =>
    simp only [wordop, h1, h2, h3, h4, h5, hop, if_true, Bool.false_eq_true, if_false]
    exact ⟨_, bits (Nat.or_lt_two_pow (n := 32) hx hy) (fun v s' it' r' e => by
      obtain ⟨ρ', c, _, sem⟩ := symOr_sound e H wf x y hax hby; exact ⟨ρ', c, sem⟩) h, rfl⟩
  exact (refuse_ok h).elim

theorem wordTurn_sound {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {op : String} (hop : (op == ">>" || op == ">>>") = true)
    {a n : Row} {x : Nat} (ba : bounded s.nvars a) (ea : ev ρ a = x) (hx : x < W32)
    {r : Row × Sym} {items rest : Items} (h : wordTurn s op a n items = .ok (r, rest)) :
    ∃ w, GotWord ctx s0 ρ s st w r ∧ binop op (.word x) (.int (ev ρ n)) = some (.word w) := by
  unfold wordTurn at h
  vsplit at h
  · exact (refuse_ok h).elim
  · next n k hk =>
    rw [ev_isConst hk]
    split at h
    · exact (refuse_ok h).elim
    · next hr =>
      have k0 : 0 ≤ k := by omega
      split at h
      · next h1 =>
        have hop : op = ">>" := by simpa using h1
        subst hop
        split at h
        · exact (refuse_ok h).elim
        · next h32 =>
          have := V.pure_ok h; injection this with e _; subst e
          have e2 : ((2 : Int) ^ k.toNat) = ((2 ^ k.toNat : Nat) : Int) := by simp
          have pos : (0 : Int) < (2 : Int) ^ k.toNat := by rw [e2]; exact Int.natCast_pos.mpr (Nat.two_pow_pos _)
          obtain ⟨ρ', c, v, b⟩ := symQuot_sound H wf ba pos (by rw [ea]; exact Int.natCast_nonneg _)
          have lt : x / 2 ^ k.toNat < W32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
          refine ⟨x / 2 ^ k.toNat, ⟨lt, ρ', c, b, by rw [v, ea, e2]; exact (Int.natCast_ediv x _).symm⟩, ?_⟩
          have : (">>" == ">>>") = false := by decide
          simp only [binop, this, Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
          rw [if_pos ⟨k0, by omega⟩, Nat.shiftRight_eq_div_pow]
      · next h1 =>
        have hop : op = ">>>" := by simp only [h1, Bool.false_or, beq_iff_eq] at hop; exact hop
        subst hop
        have hn : k.toNat ≤ 32 := by omega
        have lt := rotr_lt hx hn
        have ex : (ev ρ a % W32i).toNat = x := by rw [ea]; unfold W32i; unfold W32 at hx; omega
        refine ⟨Ode.rotr x k.toNat, ⟨lt, ?_⟩, by simp only [binop, beq_self_eq_true, if_true]; rw [if_pos ⟨k0, by omega⟩]⟩
        vsplit at h
        · next v hv =>
          have := V.pure_ok h; injection this with e _; subst e
          obtain ⟨kn, m, hkn⟩ := List.exists_of_findSome?_eq_some hv
          split at hkn
          · next v' x' n' =>
            split at hkn
            · next hc =>
              injection hkn with hkn; subst hkn
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              obtain ⟨rfl, hp⟩ := hc
              have hk := H.known _ m
              simp only [Known.holds] at hk
              rw [plainEq_sound hp ρ H.facts, ex] at hk
              exact ⟨ρ, Carried.here H wf, bounded_var (wf.known _ m).1, by rw [ev_var]; exact hk⟩
            · cases hkn
          · cases hkn
        · have := V.pure_ok h; injection this with e _; subst e
          have em : x % W32 = x := Nat.mod_eq_of_lt hx
          obtain ⟨c, v⟩ := symRotr_sound (n := k.toNat) H wf ea.symm ba (by rw [em]; exact lt)
          rw [em] at c v
          exact ⟨_, c, bounded_var (Nat.lt_succ_self _), v.symm⟩

/-! ## None of this touches memory, registers or flags -/

theorem readArray_shape {s : Sym} {v : SVal} {o : Row} {size : Nat} {x : Row × Sym} {items rest : Items} (h : readArray ctx s v o size items = .ok (x, rest)) :
    x.2.shape = s.shape := by
  unfold readArray at h
  cases hg : givenWord ctx v o size <;> simp only [hg] at h
  · exact readMutBytes_shape size h
  · obtain ⟨_, _, h1, h⟩ := V.bind_ok h
    cases V.pure_ok h1; cases V.pure_ok h; exact (partOf_shape ..).trans (valOfTerm_shape _ _)

theorem readWord_shape {s : Sym} {v : SVal} {i : Row} {x : Row × Sym} {items rest : Items} (h : readWord ctx s v i items = .ok (x, rest)) :
    x.2.shape = s.shape := by
  unfold readWord at h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
  exact readArray_shape h

theorem wordOp_shape {s : Sym} {op : String} {a b : Row} {x : Row × Sym} {items rest : Items} (h : wordOp s op a b items = .ok (x, rest)) :
    x.2.shape = s.shape := by
  have bits : ∀ {m : V (EV × Sym)} {it : Items}, (∀ v s' it' r', m it' = .ok ((v, s'), r') → s'.shape = s.shape) →
      (do match ← m with
          | (.lin r, s) => pure (r, s)
          | _ => refuse "an operation of words that gives no number" : V (Row × Sym)) it = .ok (x, rest) → x.2.shape = s.shape := by
    intro m it hm h
    obtain ⟨⟨v, s'⟩, _, h1, h⟩ := V.bind_ok h
    cases v with
    | lin q => cases V.pure_ok h; exact hm _ _ _ _ h1
    | _ => exact (refuse_ok h).elim
  unfold wordOp at h
  dsimp only at h
  split at h; · cases V.pure_ok h; exact symLow_shape _ _ _
  split at h; · cases V.pure_ok h; exact symLow_shape _ _ _
  split at h
  · vsplit at h
    · cases V.pure_ok h; exact symLow_shape _ _ _
    · cases V.pure_ok h; exact symLow_shape _ _ _
    · exact (refuse_ok h).elim
  split at h; · exact bits (fun _ _ _ _ e => symXor_shape e) h
  split at h; · exact bits (fun _ _ _ _ e => symAnd_shape e) h
  split at h; · exact bits (fun _ _ _ _ e => symOr_shape e) h
  exact (refuse_ok h).elim

theorem wordTurn_shape {s : Sym} {op : String} {a n : Row} {x : Row × Sym} {items rest : Items} (h : wordTurn s op a n items = .ok (x, rest)) :
    x.2.shape = s.shape := by
  unfold wordTurn at h
  vsplit at h
  · exact (refuse_ok h).elim
  split at h; · exact (refuse_ok h).elim
  split at h
  · split at h
    · exact (refuse_ok h).elim
    · cases V.pure_ok h; exact symQuot_shape _ _ _
  · vsplit at h <;> (cases V.pure_ok h; rfl)

/-! ## What the operations of the specification make of them -/

/-- The word that a value stands for beside a word: it is one, or it is a number and stands for the word of its low 32 bits. -/
def Val.asWord : Val → Nat → Prop
  | .word w, a => w = a
  | .int n, a => 0 ≤ n ∧ n.toNat % W32 = a
  | _, _ => False

theorem binop_word {op : String} {x y : Val} {a b : Nat} (hx : x.asWord a) (hy : y.asWord b) (one : (∃ w, x = .word w) ∨ ∃ w, y = .word w)
    (h1 : op ≠ ">>") (h2 : op ≠ ">>>") : binop op x y = wordop op a b := by
  have e1 : (op == ">>") = false := by simpa using h1
  have e2 : (op == ">>>") = false := by simpa using h2
  cases x <;> cases y <;> simp only [Val.asWord] at hx hy
  · rcases one with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · obtain ⟨h0, rfl⟩ := hx; subst hy; simp only [binop, h0, if_true]
  · obtain ⟨h0, rfl⟩ := hy; subst hx; simp only [binop, e1, e2, h0, if_true, Bool.false_eq_true, if_false]
  · subst hx hy; rfl

end Ode
