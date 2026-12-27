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

theorem map_range_succ {α : Type} (f : Nat → α) (n : Nat) :
    (List.range (n + 1)).map f = f 0 :: (List.range n).map (fun i => f (i + 1)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl

theorem map_range_add4 {α : Type} (f : Nat → α) (n : Nat) :
    (List.range (n + 4)).map f = f 0 :: f 1 :: f 2 :: f 3 :: (List.range n).map (fun i => f (i + 4)) := by
  rw [show n + 4 = n + 1 + 1 + 1 + 1 from rfl, map_range_succ, map_range_succ, map_range_succ, map_range_succ]

theorem toWords_mem (mem : Nat → Byte) : ∀ (count a : Nat),
    toWords ((List.range (4 * count)).map fun k => Val.int ((mem (a + k)).val : Nat)) =
      some ((List.range count).map fun i => Val.word (load mem (a + 4 * i) 4))
  | 0, _ => rfl
  | count + 1, a => by
    have b := fun k => (mem k).isLt
    have b0 := b (a + 0); have b1 := b (a + 1); have b2 := b (a + 2); have b3 := b (a + 3)
    rw [show 4 * (count + 1) = 4 * count + 4 from rfl, map_range_add4, map_range_succ]
    simp only [toWords]
    rw [if_pos ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
      show (fun i => Val.int ((mem (a + (i + 4))).val : Nat)) = fun k => Val.int ((mem (a + 4 + k)).val : Nat) from
        funext fun i => by rw [show a + (i + 4) = a + 4 + i by omega],
      toWords_mem mem count (a + 4)]
    simp only [Option.map_some, Option.some.injEq, List.cons.injEq, Val.word.injEq, Int.toNat_natCast]
    refine ⟨?_, List.map_congr_left fun i _ => by rw [show a + 4 + 4 * i = a + 4 * (i + 1) by omega]⟩
    simp only [load, Nat.mul_zero, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at b0 ⊢
    omega

theorem toWords_length : ∀ {l ws : List Val}, toWords l = some ws → l.length = 4 * ws.length
  | [], _, h => by simp only [toWords, Option.some.injEq] at h; subst h; rfl
  | v0 :: rest0, ws, h => by
    unfold toWords at h
    split at h
    · next hl => cases hl
    · next a b c d rest hl =>
      injection hl with e1 e2; subst e1 e2
      split at h
      · cases hw : toWords rest with
        | none => simp [hw] at h
        | some ws' =>
          simp only [hw, Option.map_some, Option.some.injEq] at h; subst h
          have := toWords_length hw
          simp only [List.length_cons]; omega
      · cases h
    · cases h

/-- The bytes of the words that bytes are, are those bytes. -/
theorem ofWords_toWords : ∀ {l ws : List Val}, toWords l = some ws → ofWords ws = some l
  | [], _, h => by simp only [toWords, Option.some.injEq] at h; subst h; rfl
  | v0 :: rest0, ws, h => by
    unfold toWords at h
    split at h
    · next hl => cases hl
    · next a b c d rest hl =>
      injection hl with e1 e2; subst e1 e2
      split at h
      · next hr =>
        cases hw : toWords rest with
        | none => simp [hw] at h
        | some ws' =>
          simp only [hw, Option.map_some, Option.some.injEq] at h; subst h
          simp only [ofWords, ofWords_toWords hw, Option.map_some]
          rw [if_pos (by unfold W32; omega)]
          simp only [Option.some.injEq, List.cons.injEq, Val.int.injEq, and_true]
          omega
      · cases h
    · cases h

/-- The value `v` is the `n` bytes that stand in memory at entry from `a` on. -/
def BytesAt (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (v : SVal) (a n : Nat) : Prop :=
  semv ctx s0 ρ v = .bytes ((List.range n).map fun k => (s0.mem (a + k)).val)

/-- The words of such bytes, where they are so many times four. -/
theorem BytesAt.words {ρ : Nat → Int} {v : SVal} {a n : Nat} (h : BytesAt ctx s0 ρ v a (4 * n)) :
    (∃ l ws, semv ctx s0 ρ v = .list l ∧ toWords l = some ws) ∧
    builtin "words" [semv ctx s0 ρ v] = some (semv ctx s0 ρ (.words v)) ∧
    semv ctx s0 ρ (.words v) = .list ((List.range n).map fun i => .word (load s0.mem (a + 4 * i) 4)) := by
  have w := toWords_mem s0.mem n a
  have e : semv ctx s0 ρ v = .list ((List.range (4 * n)).map fun k => Val.int ((s0.mem (a + k)).val : Nat)) := by
    rw [h, Val.bytes, List.map_map]; rfl
  have m : semv ctx s0 ρ (.words v) = .list ((List.range n).map fun i => .word (load s0.mem (a + 4 * i) 4)) := by
    simp only [semv, e, w, Option.getD_some]
  exact ⟨⟨_, _, e, w⟩, by rw [m, e]; simp [builtin, w], m⟩

/-- Bytes whose words are spoken of are so many times four. -/
theorem BytesAt.fours {ρ : Nat → Int} {v : SVal} {a n : Nat} (h : BytesAt ctx s0 ρ v a n) (valid : (SVal.words v).valid ctx s0 ρ) : ∃ m, n = 4 * m := by
  obtain ⟨_, l, ws, e, w⟩ := valid
  rw [h, Val.bytes] at e; injection e with e
  have := toWords_length w
  rw [← e] at this
  exact ⟨ws.length, by simpa using this⟩

/-! ## A word that stands in a run given to read -/

theorem readFour_sound {p : Program} (E : Setting ctx p s0) {s : Sym} {r : Nat} {o : Row} {x : Row × Sym} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : readFour ctx s r o items = .ok (x, rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (bo : bounded s.nvars o) (o0 : 0 ≤ ev ρ o) :
    ∃ base len, ctx.contract.regions[r]? = some (base, len) ∧ Got ctx s0 ρ s st (load s0.mem (s0.reg base + (ev ρ o).toNat) 4) x := by
  have bytes : ∀ {items}, readBytes ctx s r o 4 items = .ok (x, rest) →
      ∃ base len, ctx.contract.regions[r]? = some (base, len) ∧ Got ctx s0 ρ s st (load s0.mem (s0.reg base + (ev ρ o).toNat) 4) x := fun h => by
    cases hreg : ctx.contract.regions[r]? with
    | none =>
      simp only [readBytes, readByte, hreg] at h
      obtain ⟨_, _, h, _⟩ := V.bind_ok h
      exact (refuse_ok h).elim
    | some bl =>
      obtain ⟨ρ', c, b, _, e, _⟩ := readBytes_sound E hreg 4 h H wf bo
      exact ⟨bl.1, bl.2, rfl, ρ', c, b, by rw [e (by decide), ← ev_agree bo c.agree]⟩
  unfold readFour at h
  vsplit at h
  · next base len c hreg hc =>
    split at h
    · next hw =>
      obtain ⟨⟨id, s1⟩, _, h1, h⟩ := V.bind_ok h
      have := V.pure_ok h1; injection this with e _; injection e with e1 e2; subst e1 e2
      have := V.pure_ok h; injection this with e _; subst e
      have S := input_step (inp := inpOf ctx s0) (ρ := ρ) (nv := s.nvars) (t := s.tab) (j := base) (k := (c / 4).toNat)
        ⟨wf.words.table, wf.words.atoms, wf.words.rotrs⟩
      have c1 := Carried.terms H wf S.ext S.ok
      obtain ⟨ρ2, c2, b, e, _, _⟩ := valOfTerm_sound (r := (valOfTerm _ _).1) (s' := (valOfTerm _ _).2) c1.holds c1.wf S.lt rfl
      refine ⟨base, len, hreg, ρ2, c1.then c2, b, ?_⟩
      have hc4 : c % 4 = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hw; exact hw.2
      have ec := ev_isConst (ρ := ρ) hc
      rw [e]
      show ((den (inpOf ctx s0) ρ (intern (.input base (c / 4).toNat) s.tab).2.list _ : Nat) : Int) = _
      rw [S.den, inpOf, show s0.reg base + 4 * (c / 4).toNat = s0.reg base + (ev ρ o).toNat by omega]
    · exact bytes h
  · exact bytes h

/-- A run of bytes given to read, or a part of one: where it stands, and its length as a row. -/
theorem bytesAt_region {p : Program} (_ : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) {r base : Nat} {len : RegionLen}
    (hreg : ctx.contract.regions[r]? = some (base, len)) : BytesAt ctx s0 ρ (.region r) (s0.reg base) (len.val s0) ∧ ev ρ len.row = (len.val s0 : Int) :=
  ⟨by simp only [BytesAt, semv, hreg, runBytes], RegionLen.ev_row H.entry len (regions_lt (List.mem_of_getElem? hreg)).2⟩

theorem bytesAt_slice {ρ : Nat → Int} {r base : Nat} {len : RegionLen} {off n : Row} (hreg : ctx.contract.regions[r]? = some (base, len)) :
    BytesAt ctx s0 ρ (.slice r off n) (s0.reg base + (ev ρ off).toNat) (ev ρ n).toNat := by
  simp only [BytesAt, semv, hreg, sliceBytes]

theorem readWord_sound {p : Program} (E : Setting ctx p s0) {s : Sym} {v : SVal} {i : Row} {x : Row × Sym} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : readWord ctx s v i items = .ok (x, rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (bv : v.bounded s.nvars) (bi : bounded s.nvars i)
    (valid : (SVal.words v).valid ctx s0 ρ) :
    0 ≤ ev ρ i ∧ ∃ w ws, GotWord ctx s0 ρ s st w x ∧ semv ctx s0 ρ (.words v) = .list ws ∧ ws[(ev ρ i).toNat]? = some (.word w) := by
  -- of bytes that stand at `a`, where a row says how many they are
  have said : ∀ {r : Nat} {off len : Row} {a n : Nat} {it : Items}, bounded s.nvars off →
      (∀ base l, ctx.contract.regions[r]? = some (base, l) → a = s0.reg base + (ev ρ off).toNat) → 0 ≤ ev ρ off →
      BytesAt ctx s0 ρ v a n → ev ρ len ≤ n →
      (do entail s.facts i
          entail s.facts (Lin.sub (Lin.sub len (Lin.const 4)) (Lin.scale 4 i))
          readFour ctx s r (Lin.add off (Lin.scale 4 i))) it = .ok (x, rest) →
      0 ≤ ev ρ i ∧ ∃ w ws, GotWord ctx s0 ρ s st w x ∧ semv ctx s0 ρ (.words v) = .list ws ∧ ws[(ev ρ i).toNat]? = some (.word w) := by
    intro r off len a n it bo ha o0 at_ hn h
    obtain ⟨_, _, h1, h⟩ := V.bind_ok h
    obtain ⟨_, _, h2, h⟩ := V.bind_ok h
    have i0 := entail_sound h1 ρ H.facts
    have i1 := entail_sound h2 ρ H.facts
    simp only [ev_sub, ev_const, ev_scale] at i1
    obtain ⟨m, rfl⟩ := at_.fours valid
    obtain ⟨base, l, hreg, got⟩ := readFour_sound E h H wf (bounded_add bo (bounded_scale _ bi)) (by rw [ev_add, ev_scale]; omega)
    refine ⟨i0, _, _, ⟨load_lt _ _ 4, got⟩, at_.words.2.2, ?_⟩
    rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, ha base l hreg]
    rw [show (ev ρ (Lin.add off (Lin.scale 4 i))).toNat = (ev ρ off).toNat + 4 * (ev ρ i).toNat by rw [ev_add, ev_scale]; omega, Nat.add_assoc]
  cases v with
  | region k =>
    cases hreg : ctx.contract.regions[k]? with
    | none =>
      simp only [readWord, hreg] at h
      obtain ⟨_, _, h, _⟩ := V.bind_ok h
      exact (refuse_ok h).elim
    | some bl =>
      obtain ⟨base, l⟩ := bl
      simp only [readWord, hreg] at h
      obtain ⟨_, _, h1, h⟩ := V.bind_ok h
      have := V.pure_ok h1; injection this with e _; subst e
      obtain ⟨at_, el⟩ := bytesAt_region E H hreg
      obtain ⟨_, _, h0, h⟩ := V.bind_ok h
      exact said (bounded_const _ _) (fun b' l' h' => by rw [hreg] at h'; injection h' with h'; injection h' with e _; rw [e, ev_const]; rfl)
        (by rw [ev_const]; exact Int.le_refl _) at_ (Int.le_of_eq el) h
  | slice k off' len' =>
    simp only [readWord] at h
    obtain ⟨_, _, h1, h⟩ := V.bind_ok h
    have := V.pure_ok h1; injection this with e _; subst e
    obtain ⟨_, _, h0, h⟩ := V.bind_ok h
    have o0 := entail_sound h0 ρ H.facts
    cases hreg : ctx.contract.regions[k]? with
    | none =>
      obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
      simp only [readFour, readBytes, readByte, hreg] at h
      obtain ⟨_, _, h, _⟩ := V.bind_ok h
      exact (refuse_ok h).elim
    | some bl =>
      obtain ⟨base, l⟩ := bl
      by_cases l0 : 0 ≤ ev ρ len'
      · exact said bv.1 (fun b' l' h' => by rw [hreg] at h'; injection h' with h'; injection h' with e _; rw [e]) o0 (bytesAt_slice hreg) (Int.le_of_eq (Int.toNat_of_nonneg l0).symm) h
      · obtain ⟨_, _, h1, h⟩ := V.bind_ok h; obtain ⟨_, _, h2, h⟩ := V.bind_ok h
        have i0 := entail_sound h1 ρ H.facts
        have i1 := entail_sound h2 ρ H.facts
        simp only [ev_sub, ev_const, ev_scale] at i1
        omega
  | _ =>
    simp only [readWord] at h
    obtain ⟨_, _, h, _⟩ := V.bind_ok h
    exact (refuse_ok h).elim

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

theorem readFour_shape {s : Sym} {r : Nat} {o : Row} {x : Row × Sym} {items rest : Items} (h : readFour ctx s r o items = .ok (x, rest)) :
    x.2.shape = s.shape := by
  unfold readFour at h
  vsplit at h
  · split at h
    · obtain ⟨_, _, h1, h⟩ := V.bind_ok h
      cases V.pure_ok h1; cases V.pure_ok h; exact valOfTerm_shape _ _
    · exact readBytes_shape 4 h
  · exact readBytes_shape 4 h

theorem readWord_shape {s : Sym} {v : SVal} {i : Row} {x : Row × Sym} {items rest : Items} (h : readWord ctx s v i items = .ok (x, rest)) :
    x.2.shape = s.shape := by
  cases v with
  | region k =>
    cases hreg : ctx.contract.regions[k]? <;> simp only [readWord, hreg] at h
    · obtain ⟨_, _, h, _⟩ := V.bind_ok h; exact (refuse_ok h).elim
    · obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
      exact readFour_shape h
  | slice _ _ _ =>
    simp only [readWord] at h
    obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
    exact readFour_shape h
  | _ => simp only [readWord] at h; obtain ⟨_, _, h, _⟩ := V.bind_ok h; exact (refuse_ok h).elim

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
