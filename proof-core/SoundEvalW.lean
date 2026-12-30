import SoundValue
/-!
# Soundness: words, on symbols

What the evaluator reads where words stand, and what it makes of an operation on words. Each lemma ends in `GotWord`: a row was
found, and it is the number of the word meant.
-/
namespace Ode
open Arithmetic

variable {ctx : Ctx} {s0 : State}

/-! ## The words that bytes in memory are -/

/-- The value `v` is the `n` bytes that stand in this memory from `a` on. -/
def BytesAt (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (v : SVal) (mem : Nat → Byte) (a n : Nat) : Prop :=
  semv ctx s0 ρ v = .bytes ((List.range n).map fun k => (mem (a + k)).val)

/-- The words of such bytes, where they are so many times four. -/
theorem BytesAt.words {ρ : Nat → Int} {v : SVal} {mem : Nat → Byte} {a n : Nat} (h : BytesAt ctx s0 ρ v mem a (4 * n)) :
    (∃ l ws, semv ctx s0 ρ v = .list l ∧ toWords l = some ws) ∧
    builtin "words" [semv ctx s0 ρ v] = some (semv ctx s0 ρ (.words v)) ∧
    semv ctx s0 ρ (.words v) = .list ((List.range n).map fun i => .int (load mem (a + 4 * i) 4 : Nat)) := by
  have w := toWords_mem mem n a
  have e : semv ctx s0 ρ v = .list ((List.range (4 * n)).map fun k => Val.int ((mem (a + k)).val : Nat)) := by
    rw [h, Val.bytes, List.map_map]; rfl
  have m : semv ctx s0 ρ (.words v) = .list ((List.range n).map fun i => .int (load mem (a + 4 * i) 4 : Nat)) := by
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

/-! ## Operations -/

theorem knownBelow_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) {r : Row} {lim : Int}
    (h : knownBelow s r lim = true) : 0 ≤ ev ρ r ∧ ev ρ r < lim := by
  unfold knownBelow at h
  split at h
  · obtain ⟨hdot, hok⟩ := collectBounds_sound (cs := r.coeff) H.facts
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    have hlt : ev ρ r < lim := by
      cases hu : upperSum (collectBounds s.facts r.coeff) with
      | none => simp [hu] at h
      | some u =>
        have h1 : r.constant + u < lim := by simpa [hu] using h.1
        have h2 := upperSum_sound hok hu
        rw [hdot] at h2; simp only [ev]; omega
    refine ⟨?_, hlt⟩
    rcases h.2 with (hl | hp) | ht
    · cases hlo : lowerSum (collectBounds s.facts r.coeff) with
      | none => simp [hlo] at hl
      | some l =>
        have h1 : 0 ≤ r.constant + l := by simpa [hlo] using hl
        have h2 := lowerSum_sound hok hlo
        rw [hdot] at h2; simp only [ev]; omega
    · exact plain_sound hp ρ H.facts
    · exact (tightenRow_holds_iff r ρ).mp (plain_sound ht ρ H.facts)
  · simp only [Bool.and_eq_true] at h
    have g0 := plain_sound h.1 ρ H.facts
    have g1 := plain_sound h.2 ρ H.facts
    simp only [ev_sub, ev_const] at g1
    omega

theorem nonneg_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) {r : Row} {items rest : Items} (h : nonneg s r items = .ok ((), rest)) :
    0 ≤ ev ρ r := by
  unfold nonneg at h
  split at h
  · next hw =>
    rcases Bool.or_eq_true _ _ |>.mp hw with hw | hb
    · exact (isWord32_sound H hw).1
    · exact atOnce_sound hb H.facts
  · exact holds_iff.mp (entail_sound h ρ H.facts)

theorem low_mod {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {x : Row} (bx : bounded s.nvars x) (x0 : 0 ≤ ev ρ x)
    {m : Nat} (hm : 0 < m) {w : Nat} (e : (ev ρ x).toNat % m = w) : Got ctx s0 ρ s st w (symLow s x (m : Int)) := by
  obtain ⟨ρ', c, v, b⟩ := symLow_sound H wf bx (Int.natCast_pos.mpr hm) x0
  refine ⟨ρ', c, b, ?_⟩
  rw [v, ← e, Int.natCast_emod, Int.toNat_of_nonneg x0]

theorem isU64_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) {r : Row} {items rest : Items} (h : isU64 s r items = .ok ((), rest)) :
    0 ≤ ev ρ r ∧ ev ρ r < M64 := by
  unfold isU64 at h
  split at h
  · next hw =>
    rcases Bool.or_eq_true _ _ |>.mp hw with hw | hb
    · have := isWord32_sound H hw; unfold W32i at this; unfold M64; omega
    · exact knownBelow_sound H hb
  · obtain ⟨_, _, h1, h2⟩ := V.bind_ok h
    have g0 := entail_sound h1 ρ H.facts
    have g1 := entail_sound h2 ρ H.facts
    simp only [ev_sub, ev_const] at g1
    unfold M64 at *; omega

theorem modOp_sound {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {op : String} {a b : Row}
    (ba : bounded s.nvars a) (bb : bounded s.nvars b)
    {r : Row × Sym} {items rest : Items} (h : modOp s op a b items = .ok (r, rest)) :
    ∃ w : Nat, Got ctx s0 ρ s st w r ∧ binop op (.int (ev ρ a)) (.int (ev ρ b)) = some (.int w) := by
  unfold modOp at h
  obtain ⟨_, _, hna, h1⟩ := V.bind_ok h
  obtain ⟨_, _, hnb, h2⟩ := V.bind_ok h1
  clear h h1; have h := h2; clear h2
  have a0 : 0 ≤ ev ρ a := nonneg_sound H hna
  have b0 : 0 ≤ ev ρ b := nonneg_sound H hnb
  have hW32 : (W32 : Int) = W32i := rfl
  dsimp only at h
  split at h
  · next hop =>
    have hop' : op = "+32" := by simpa using hop
    subst hop'
    have := V.pure_ok h; injection this with e _; subst e
    refine ⟨((ev ρ a).toNat + (ev ρ b).toNat) % W32, ?_, ?_⟩
    · rw [← hW32]; exact low_mod H wf (bounded_add ba bb) (by rw [ev_add]; omega) (by decide) (by rw [ev_add, Int.toNat_add a0 b0])
    · unfold binop; simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [ite_eq_left ⟨a0, b0⟩]
  split at h
  · next h1 hop =>
    have hop' : op = "-32" := by simpa using hop
    subst hop'
    have := V.pure_ok h; injection this with e _; subst e
    obtain ⟨ρ1, c1, ha1, ba1⟩ := symLow_sound H wf ba (by decide : (0 : Int) < W32i) a0
    have bb1 := bounded_mono c1.mono bb
    have eb1 : ev ρ1 b = ev ρ b := (ev_agree bb c1.agree).symm
    obtain ⟨ρ2, c2, hb2, bb2⟩ := symLow_sound c1.holds c1.wf bb1 (by decide : (0 : Int) < W32i) (by rw [eb1]; exact b0)
    have ba2 := bounded_mono c2.mono ba1
    have ea2 : ev ρ2 (symLow s a W32i).1 = ev ρ a % W32i := (ev_agree ba1 c2.agree).symm.trans ha1
    have hdiff0 : 0 ≤ ev ρ2 (Lin.sub (Lin.add (symLow s a W32i).1 (Lin.const W32i)) (symLow (symLow s a W32i).2 b W32i).1) := by
      rw [ev_sub, ev_add, ev_const, ea2, hb2, eb1]; unfold W32i; omega
    obtain ⟨ρ3, c3, hr3, br3⟩ := symLow_sound c2.holds c2.wf (bounded_sub (bounded_add ba2 (bounded_const _ _)) bb2) (by decide : (0 : Int) < W32i) hdiff0
    refine ⟨((ev ρ a).toNat + (W32 - 1) * (ev ρ b).toNat) % W32, ⟨ρ3, (c1.then c2).then c3, br3, ?_⟩, ?_⟩
    · rw [hr3, ev_sub, ev_add, ev_const, ea2, hb2, eb1]; unfold W32 W32i; omega
    · unfold binop; simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [ite_eq_left ⟨a0, b0⟩]
  split at h
  · next h1 h2 hop =>
    have hop' : op = "*32" := by simpa using hop
    subst hop'
    have times : ∀ {k : Int} {c : Row} {z q : Nat}, bounded s.nvars c → ev ρ c = z → k = q → Got ctx s0 ρ s st (q * z % W32) (symLow s (Lin.scale k c) W32i) :=
      fun {k c z q} bc ec ek => by
        rw [← hW32]
        exact low_mod H wf (bounded_scale _ bc) (by rw [ev_scale, ec, ek]; exact Int.natCast_nonneg (q * z)) (by decide) (by
          rw [ev_scale, ec, ek, show ((q : Int) * (z : Int)) = ((q * z : Nat) : Int) by simp, Int.toNat_natCast])
    vsplit at h
    · next k hk =>
      have := V.pure_ok h; injection this with e _; subst e
      refine ⟨(ev ρ a).toNat * (ev ρ b).toNat % W32, times bb (Int.toNat_of_nonneg b0).symm (by rw [← ev_isConst hk, Int.toNat_of_nonneg a0]), ?_⟩
      unfold binop; simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [ite_eq_left ⟨a0, b0⟩]
    · next k _ hk =>
      have := V.pure_ok h; injection this with e _; subst e
      refine ⟨(ev ρ a).toNat * (ev ρ b).toNat % W32, by rw [Nat.mul_comm]; exact times ba (Int.toNat_of_nonneg a0).symm (by rw [← ev_isConst hk, Int.toNat_of_nonneg b0]), ?_⟩
      unfold binop; simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [ite_eq_left ⟨a0, b0⟩]
    · obtain ⟨_, _, ha, h⟩ := V.bind_ok h
      obtain ⟨_, _, hb, h⟩ := V.bind_ok h
      have ⟨_, a1⟩ := isU64_sound H ha
      have ⟨_, b1⟩ := isU64_sound H hb
      have := V.pure_ok h; injection this with e _; subst e
      obtain ⟨ρ1, c1, _, e1, bp⟩ := symMul64Known_sound H wf (ev ρ a).toNat (ev ρ b).toNat ⟨by omega, by omega, ba⟩ ⟨by omega, by omega, bb⟩
      have p0 : 0 ≤ ev ρ1 (symMul64Known s a b).1 := by rw [← e1]; exact Int.natCast_nonneg _
      obtain ⟨ρ2, c2, bl, el⟩ := low_mod c1.holds c1.wf bp p0 (by decide : 0 < W32) (w := (ev ρ a).toNat * (ev ρ b).toNat % W32) (by
        rw [← e1, Int.toNat_natCast]; exact Nat.mod_mod_of_dvd _ (by decide))
      refine ⟨_, ⟨ρ2, c1.then c2, bl, el⟩, ?_⟩
      unfold binop; simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [ite_eq_left ⟨a0, b0⟩]
  split at h
  · next h1 h2 h3 hop =>
    have hop' : op = "+64" := by simpa using hop
    subst hop'
    have := V.pure_ok h; injection this with e _; subst e
    refine ⟨((ev ρ a).toNat + (ev ρ b).toNat) % M64, ?_, ?_⟩
    · exact low_mod H wf (bounded_add ba bb) (by rw [ev_add]; omega) (by decide) (by rw [ev_add, Int.toNat_add a0 b0])
    · unfold binop; simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [ite_eq_left ⟨a0, b0⟩]
  split at h
  · next h1 h2 h3 h4 hop =>
    have hop' : op = "-64" := by simpa using hop
    subst hop'
    split at h
    · next hr =>
      have := V.pure_ok h; injection this with e _; subst e
      have ⟨r0, r1⟩ := inRangeFast_sound H hr
      refine ⟨((ev ρ a).toNat + (M64 - 1) * (ev ρ b).toNat) % M64, ⟨ρ, Carried.here H wf, bounded_sub ba bb, ?_⟩, ?_⟩
      · rw [ev_sub] at r0 r1 ⊢; unfold M64 at *; omega
      · unfold binop; simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [ite_eq_left ⟨a0, b0⟩]
    have := V.pure_ok h; injection this with e _; subst e
    obtain ⟨ρ1, c1, ha1, ba1⟩ := symLow_sound H wf ba (by decide : (0 : Int) < M64) a0
    have bb1 := bounded_mono c1.mono bb
    have eb1 : ev ρ1 b = ev ρ b := (ev_agree bb c1.agree).symm
    obtain ⟨ρ2, c2, hb2, bb2⟩ := symLow_sound c1.holds c1.wf bb1 (by decide : (0 : Int) < M64) (by rw [eb1]; exact b0)
    have ba2 := bounded_mono c2.mono ba1
    have ea2 : ev ρ2 (symLow s a M64).1 = ev ρ a % M64 := (ev_agree ba1 c2.agree).symm.trans ha1
    have hdiff0 : 0 ≤ ev ρ2 (Lin.sub (Lin.add (symLow s a M64).1 (Lin.const M64)) (symLow (symLow s a M64).2 b M64).1) := by
      rw [ev_sub, ev_add, ev_const, ea2, hb2, eb1]; unfold M64; omega
    obtain ⟨ρ3, c3, hr3, br3⟩ := symLow_sound c2.holds c2.wf (bounded_sub (bounded_add ba2 (bounded_const _ _)) bb2) (by decide : (0 : Int) < M64) hdiff0
    refine ⟨((ev ρ a).toNat + (M64 - 1) * (ev ρ b).toNat) % M64, ⟨ρ3, (c1.then c2).then c3, br3, ?_⟩, ?_⟩
    · rw [hr3, ev_sub, ev_add, ev_const, ea2, hb2, eb1]; unfold M64; omega
    · unfold binop; simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [ite_eq_left ⟨a0, b0⟩]
  exact (refuse_ok h).elim

theorem wordTurn_sound {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {op : String} (hop : (op == ">>32" || op == ">>>32") = true)
    {a n : Row} (ba : bounded s.nvars a)
    {r : Row × Sym} {items rest : Items} (h : wordTurn s op a n items = .ok (r, rest)) :
    ∃ w : Nat, Got ctx s0 ρ s st w r ∧ binop op (.int (ev ρ a)) (.int (ev ρ n)) = some (.int w) := by
  unfold wordTurn at h
  obtain ⟨_, _, hna, h1⟩ := V.bind_ok h
  clear h; have h := h1; clear h1
  have a0 : 0 ≤ ev ρ a := nonneg_sound H hna
  have ea : ev ρ a = ((ev ρ a).toNat : Int) := (Int.toNat_of_nonneg a0).symm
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
        have hop : op = ">>32" := by simpa using h1
        subst hop
        split at h
        · exact (refuse_ok h).elim
        · next h32 =>
          have := V.pure_ok h; injection this with e _; subst e
          have e2 : ((2 : Int) ^ k.toNat) = ((2 ^ k.toNat : Nat) : Int) := by simp
          have pos : (0 : Int) < (2 : Int) ^ k.toNat := by rw [e2]; exact Int.natCast_pos.mpr (Nat.two_pow_pos _)
          obtain ⟨ρ', c, v, b⟩ := symQuot_sound H wf ba pos a0
          refine ⟨(ev ρ a).toNat / 2 ^ k.toNat, ⟨ρ', c, b, by rw [v, ea, e2]; exact (Int.natCast_ediv _ _).symm⟩, ?_⟩
          unfold binop; simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]
          rw [ite_eq_left ⟨a0, k0, by omega⟩, Nat.shiftRight_eq_div_pow]
      · next h1 =>
        have hop : op = ">>>32" := by simp only [h1, Bool.false_or, beq_iff_eq] at hop; exact hop
        subst hop
        obtain ⟨_, _, hlt, h2⟩ := V.bind_ok h
        clear h; have h := h2; clear h2
        have alt : ev ρ a < W32 := by
          unfold checkWord32 at hlt
          split at hlt
          · next h32 =>
            rcases Bool.or_eq_true _ _ |>.mp h32 with h32 | hb
            · have hbd := isWord32Row_sound H h32
              unfold W32 W32i at *; omega
            · have hbd := (knownBelow_sound H hb).2
              unfold W32 W32i at *; omega
          · have hle := holds_iff.mp (entail_sound hlt ρ H.facts)
            rw [ev_sub, ev_const] at hle; unfold W32 W32i at *; omega
        have hx : (ev ρ a).toNat < W32 := by omega
        have hn : k.toNat ≤ 32 := by omega
        have lt := rotr_lt hx hn
        have ex : (ev ρ a % W32i).toNat = (ev ρ a).toNat := by rw [ea]; unfold W32i; unfold W32 at hx; omega
        refine ⟨Ode.rotr (ev ρ a).toNat k.toNat, ?_, ?_⟩
        · split at h
          · next hz =>
            have := V.pure_ok h; injection this with e _; subst e
            refine ⟨ρ, Carried.here H wf, ba, ?_⟩
            rcases hz with rfl | rfl
            · simp only [Int.toNat_zero, Ode.rotr, Nat.pow_zero, Nat.div_one, Nat.mod_one, Nat.zero_mul, Nat.add_zero]; exact ea
            · have hlt' : (ev ρ a).toNat < 2 ^ 32 := by unfold W32 at hx; exact hx
              have ht : (32 : Int).toNat = 32 := rfl
              rw [ht, Ode.rotr, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.div_eq_of_lt hlt', Nat.mod_eq_of_lt hlt', Nat.zero_add]; exact ea
          · vsplit at h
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
                  have hk' := H.known _ m
                  simp only [Known.holds] at hk'
                  rw [plainEq_sound hp ρ H.facts, ex] at hk'
                  exact ⟨ρ, Carried.here H wf, bounded_var (wf.known _ m).1, by rw [ev_var]; exact hk'⟩
                · cases hkn
              · cases hkn
            · have := V.pure_ok h; injection this with e _; subst e
              have em : (ev ρ a).toNat % W32 = (ev ρ a).toNat := Nat.mod_eq_of_lt hx
              obtain ⟨c, v⟩ := symRotr_sound (n := k.toNat) H wf ea.symm ba (by rw [em]; exact lt)
              rw [em] at c v
              exact ⟨_, c, bounded_var (Nat.lt_succ_self _), v.symm⟩
        · unfold binop; simp only [beq_iff_eq, String.reduceEq, ↓reduceIte]
          rw [ite_eq_left ⟨a0, alt, k0, by omega⟩]

/-! ## None of this touches memory, registers or flags -/

theorem modOp_shape {s : Sym} {op : String} {a b : Row} {x : Row × Sym} {items rest : Items} (h : modOp s op a b items = .ok (x, rest)) :
    x.2.shape = s.shape := by
  unfold modOp at h
  obtain ⟨_, _, _, h1⟩ := V.bind_ok h
  obtain ⟨_, _, _, h2⟩ := V.bind_ok h1
  clear h h1; have h := h2; clear h2
  dsimp only at h
  split at h; · cases V.pure_ok h; exact symLow_shape _ _ _
  split at h; · cases V.pure_ok h; exact (symLow_shape _ _ _).trans ((symLow_shape _ _ _).trans (symLow_shape _ _ _))
  split at h
  · vsplit at h
    · cases V.pure_ok h; exact symLow_shape _ _ _
    · cases V.pure_ok h; exact symLow_shape _ _ _
    · obtain ⟨_, _, _, h⟩ := V.bind_ok h
      obtain ⟨_, _, _, h⟩ := V.bind_ok h
      cases V.pure_ok h; exact (symLow_shape _ _ _).trans (symMul64Known_shape _ _ _)
  split at h; · cases V.pure_ok h; exact symLow_shape _ _ _
  split at h
  · split at h
    · cases V.pure_ok h; rfl
    · cases V.pure_ok h; exact (symLow_shape _ _ _).trans ((symLow_shape _ _ _).trans (symLow_shape _ _ _))
  exact (refuse_ok h).elim

theorem wordTurn_shape {s : Sym} {op : String} {a n : Row} {x : Row × Sym} {items rest : Items} (h : wordTurn s op a n items = .ok (x, rest)) :
    x.2.shape = s.shape := by
  unfold wordTurn at h
  obtain ⟨_, _, _, h1⟩ := V.bind_ok h
  clear h; have h := h1; clear h1
  vsplit at h
  · exact (refuse_ok h).elim
  split at h; · exact (refuse_ok h).elim
  split at h
  · split at h
    · exact (refuse_ok h).elim
    · cases V.pure_ok h; exact symQuot_shape _ _ _
  · obtain ⟨_, _, _, h2⟩ := V.bind_ok h
    clear h; have h := h2; clear h2
    split at h
    · cases V.pure_ok h; rfl
    · vsplit at h <;> (cases V.pure_ok h; rfl)

end Ode
