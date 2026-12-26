/-
The marks, of the verifier: what `Sym.q` says is not marked is not marked in the machine.

The rules of the verifier (what a statement does to values) are shown of `execStmt`, which changes no
mark: the machine brings the marks up to date after a statement (`noted`). So what is shown here stands
beside what is shown of the rules, and does not go through them.
-/
import SoundLoop
import Trace

namespace Ode
open Arithmetic

/-- What the verifier knows of the marks is so of the machine's state: each register it has as not marked
is not marked; a flag it has as not marked is not marked; every byte of memory outside the frame and
the runs given to write is marked as it was at entry; and of each register whose lowest byte it has as not
marked, the register is not marked or its lowest byte is not. (Of the frame and of the runs given to write: `MemMarksOk`.) -/
structure MarksOk (ctx : Ctx) (s0 : State) (q : SMarks) (st : State) : Prop where
  reg : ∀ r ∈ q.regq, st.marks.reg r = false
  zf : q.zq = true → st.marks.zf = false
  cf : q.cq = true → st.marks.cf = false
  stable : ∀ a, ctx.contract.inFrame s0 a = false → ctx.contract.inOut s0 a = false → st.marks.mem a = s0.marks.mem a
  low : ∀ r ∈ q.lowq, (st.marks.reg r && st.marks.low r) = false

theorem MarksOk.fields {ctx : Ctx} {s0 : State} {q : SMarks} {st st' : State} (M : MarksOk ctx s0 q st)
    (h : st'.marks = st.marks) : MarksOk ctx s0 q st' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [h]
  · exact M.reg
  · exact M.zf
  · exact M.cf
  · exact M.stable
  · exact M.low

theorem anyMarked_none {m : Nat → Bool} : ∀ (n a : Nat), (∀ x, a ≤ x → x < a + n → m x = false) → anyMarked m a n = false
  | 0, _, _ => rfl
  | n + 1, a, h => by
    simp only [anyMarked, h a (Nat.le_refl _) (by omega), Bool.false_or]
    exact anyMarked_none n (a + 1) fun x h1 h2 => h x (by omega) (by omega)

/-! ## Expressions made of nothing marked -/

mutual
  theorem clean_sound {bind : Bind} {q : List Nat} {st : State} (hq : ∀ r ∈ q, st.marks.reg r = false) :
      ∀ (e : Expr), cleanExpr bind q e = true → exprMark bind st e = false ∧ addrsQuiet bind st e = true
    | .number _, _ => ⟨rfl, rfl⟩
    | .lane _ _, h => by simp [cleanExpr] at h
    | .name n, h => by
      refine ⟨?_, rfl⟩
      simp only [cleanExpr, Bool.or_eq_true] at h
      simp only [exprMark]
      split
      · rfl
      next hn =>
        rcases h with h | h
        · exact absurd h hn
        · cases hr : regOf bind n with
          | none => simp [hr] at h
          | some r =>
            simp only [hr, flagMark_none_of_regOf hr] at h ⊢
            exact hq r (List.contains_iff_mem.mp h)
    | .call f args, h => by
      simp only [cleanExpr, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      obtain ⟨e1, e2⟩ := cleanAll_sound hq args h.2
      refine ⟨?_, by simp only [addrsQuiet, e2, h.1, Option.isNone_none, Bool.true_or, Bool.and_true]⟩
      cases hl : lowOnly bind f args with
      | none => simp only [exprMark, hl, e1, h.1, Bool.false_or]
      | some r =>
        -- the lowest byte of a register that is not marked
        obtain ⟨_, n, ha, hn, hr⟩ := lowOnly_some hl
        subst ha
        simp only [exprMarks, exprMark, hn, hr, flagMark_none_of_regOf hr, Bool.or_false, Bool.false_eq_true, if_false] at e1
        simp only [exprMark, hl, e1, Bool.false_and]
  theorem cleanAll_sound {bind : Bind} {q : List Nat} {st : State} (hq : ∀ r ∈ q, st.marks.reg r = false) :
      ∀ (es : List Expr), cleanAll bind q es = true → exprMarks bind st es = false ∧ addrsQuietAll bind st es = true
    | [], _ => ⟨rfl, rfl⟩
    | e :: es, h => by
      simp only [cleanAll, Bool.and_eq_true] at h
      obtain ⟨a1, a2⟩ := clean_sound hq e h.1
      obtain ⟨b1, b2⟩ := cleanAll_sound hq es h.2
      exact ⟨by simp only [exprMarks, a1, b1, Bool.or_false], by simp only [addrsQuietAll, a2, b2, Bool.and_true]⟩
end

mutual
  theorem quietS_sound {bind : Bind} {q : List Nat} {st : State} (hq : ∀ r ∈ q, st.marks.reg r = false) :
      ∀ (e : Expr), quietExprS bind q e = true → addrsQuiet bind st e = true
    | .number _, _ => rfl
    | .lane _ _, _ => rfl
    | .name _, _ => rfl
    | .call f args, h => by
      simp only [quietExprS, Bool.and_eq_true, Bool.or_eq_true] at h
      have e1 := quietAllS_sound hq args h.1
      rcases h.2 with hw | hc
      · simp only [addrsQuiet, e1, hw, Bool.true_or, Bool.and_true]
      · simp only [addrsQuiet, e1, (cleanAll_sound hq args hc).1, Bool.not_false, Bool.or_true, Bool.and_true]
  theorem quietAllS_sound {bind : Bind} {q : List Nat} {st : State} (hq : ∀ r ∈ q, st.marks.reg r = false) :
      ∀ (es : List Expr), quietAllS bind q es = true → addrsQuietAll bind st es = true
    | [], _ => rfl
    | e :: es, h => by
      simp only [quietAllS, Bool.and_eq_true] at h
      simp only [addrsQuietAll, quietS_sound hq e h.1, quietAllS_sound hq es h.2, Bool.and_true]
end

/-! ## A load of memory given to read only -/

theorem notFrame {ctx : Ctx} {s0 : State} {a : Nat} (h : a < s0.reg RSP - ctx.contract.stackAt s0 ∨ s0.reg RSP ≤ a) :
    ctx.contract.inFrame s0 a = false := by
  simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- A part of an address that is a register or a number: what it is worth in the machine is what its row
is worth. (And `on16` of a register that is a multiple of 16 from where the stack pointer was at entry, on
AArch64: the caller has seen to it that the stack pointer was a multiple of 16 there, so the processor does
not fault, and the value is the register's.) -/
theorem plainRow_value {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {bind : Bind} {e : Expr} {x : Row} (h : plainRow ctx bind s e = some x) :
    ∃ v, value Perm.all bind st e = some v ∧ (v : Int) = ev ρ x ∧ v < M64 ∧ bounded s.nvars x := by
  unfold plainRow at h
  split at h
  next n =>
    split at h
    next hn => injection h with h; subst h; exact ⟨n, rfl, by simp, by unfold M64; omega, bounded_const _ _⟩
    next => cases h
  next n =>
    split at h
    next hn =>
      cases hb : (bind.lookup n).bind readInt with
      | none => simp [hb] at h
      | some i =>
        simp only [hb, Option.map] at h
        injection h with h; subst h
        have h0 : 0 ≤ i % (M64 : Int) := Int.emod_nonneg _ (by rw [M64_cast]; decide)
        have h1 : i % (M64 : Int) < M64 := Int.emod_lt_of_pos _ (by rw [M64_cast]; decide)
        refine ⟨(i % (M64 : Int)).toNat, by simp only [value, hn, if_true, hb, Option.map], by simp only [ev_const]; omega, by omega, bounded_const _ _⟩
    next hn =>
      cases hr : ctx.regOf bind n with
      | none => simp [hr] at h
      | some r =>
        simp only [hr, Option.map] at h
        injection h with h; subst h
        obtain ⟨hr', lt⟩ := Ctx.regOf_some hr
        exact ⟨st.reg r, by simp only [value, hn, hr', flagVal_none_regOf hr', Option.map]; rfl, H.reg r lt, H.small r, wf.reg r lt⟩
  next f n =>
    split at h
    next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      obtain ⟨fe, hn⟩ := hc
      subst fe
      cases hr : ctx.regOf bind n with
      | none => simp [hr] at h
      | some r =>
        simp only [hr, Option.bind] at h
        cases hk : Lin.isConst (Lin.sub (s.reg r) (Lin.var RSP)) with
        | none => simp [hk] at h
        | some c =>
          simp only [hk] at h
          split at h
          next hcond =>
            injection h with h; subst h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨hr', lt⟩ := Ctx.regOf_some hr
            have e := ev_isConst (ρ := ρ) hk
            rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at e
            have al := E.aligned hcond.1
            have hv := H.reg r lt
            have hz : st.reg r % 16 = 0 := by omega
            have hm : memSize "on16" = none := by decide
            refine ⟨st.reg r, ?_, hv, H.small r, wf.reg r lt⟩
            simp [value, values, hn, hr', flagVal_none_regOf hr', hm, prim, hz]
          next => cases h
    next => cases h
  next => cases h

/-- A load the verifier takes as one of memory given to read only: its bytes are not marked. -/
theorem hasBytes_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ ρ1 : Nat → Int}
    {s s1 : Sym} {st st1 : State} (M : MarksOk ctx s0 s.q st) (C : Carried ctx s0 ρ s ρ1 s1 st1)
    {r base : Nat} {len : RegionLen} (hreg : ctx.contract.regions[r]? = some (base, len))
    (hnh : ctx.contract.hiddenAt base = false) :
    ∀ (n : Nat) {o : Row}, hasBytes r o s1.bytes n = true → 0 < n →
      0 ≤ ev ρ1 o ∧ ev ρ1 o < len.val s0 ∧
      anyMarked st.marks.mem (s0.reg base + (ev ρ1 o).toNat) n = false
  | 0, _, _, hpos => by omega
  | n + 1, o, h, _ => by
    simp only [hasBytes, Bool.and_eq_true] at h
    cases hv : lookupByte r o s1.bytes with
    | none => simp [hv] at h
    | some v =>
      obtain ⟨base', len', hr', g1, g2, _⟩ := C.holds.bytes v r o (lookupByte_mem hv)
      rw [hreg] at hr'
      injection hr' with hr'
      injection hr' with hb1 hb2
      subst hb1 hb2
      have hmem : (base, len) ∈ ctx.contract.regions := List.mem_of_getElem? hreg
      obtain ⟨r1, r2⟩ := E.regionAt hmem
      have hk : (ev ρ1 o).toNat < len.val s0 := by omega
      have hcur : st.marks.mem (s0.reg base + (ev ρ1 o).toNat) = false := by
        rw [M.stable _ (notFrame (by omega)) (E.region_notOut hmem (by omega) (by omega))]
        exact E.quiet.2.2.1 base len hmem hnh _ hk
      refine ⟨g1, g2, ?_⟩
      cases n with
      | zero =>
        simp only [anyMarked, hcur, Bool.or_false]
      | succ m =>
        obtain ⟨_, _, hrest⟩ := hasBytes_sound E M C hreg hnh (m + 1) h.2 (by omega)
        rw [ev_add, ev_const] at hrest
        have hidx : s0.reg base + (ev ρ1 o + 1).toNat = s0.reg base + (ev ρ1 o).toNat + 1 := by omega
        rw [hidx] at hrest
        change (st.marks.mem (s0.reg base + (ev ρ1 o).toNat) || anyMarked st.marks.mem (s0.reg base + (ev ρ1 o).toNat + 1) (m + 1)) = false
        rw [hcur, hrest]; rfl

/-- At entry the arrays given to read and to write are not marked, where the contract does not say that they are hidden. -/
theorem MemMarksOk.entry {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} : MemMarksOk ctx s0 ρ (entrySym ctx).mem s0.marks.mem := fun a x q hq hc => by
  obtain ⟨mq, area, h1, h2⟩ := newest_mem hq
  obtain ⟨⟨⟨nm, r, n⟩, w⟩, m, rfl⟩ := List.mem_map.mp mq
  obtain ⟨m, hin⟩ := List.mem_filter.mp m
  have ho : ctx.contract.outs[w]? = some (nm, r, n) := List.mem_zipIdx_iff_getElem?.mp m
  have hnot : nm ∉ ctx.contract.hidden := fun hm => by
    have := List.contains_iff_mem.mpr hm; dsimp only at hc; rw [this] at hc; cases hc
  rw [Piece.ev_hi] at h2; dsimp only at area h1 h2; subst area
  rw [ev_const] at h1 h2; rw [ev_const] at h2
  have := E.quiet.2.2.2.2 nm r n (List.contains_iff_mem.mp hin) hnot x.toNat (by omega)
  have ad : (Area.out w).addr ctx s0 x = s0.reg r + x.toNat := by simp only [Area.addr, Area.base, ho]; omega
  rw [ad]; exact this

/-- Bytes that are said to be quiet have no mark. -/
theorem quietAt_marks {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {T : List Node} {facts : List Row} (hf : ∀ f ∈ facts, f.holds ρ) {ps : List Piece} {mem : Nat → Byte} {m : Nat → Bool}
    (h : MemOk ctx s0 ρ T ps mem) (Mm : MemMarksOk ctx s0 ρ ps m) {a : Area} {lo hi : Row} (hq : quietAt facts a lo hi ps = true) (x : Int) (h1 : ev ρ lo ≤ x) (h2 : x < ev ρ hi) :
    a.inside ctx s0 x ∧ m (a.addr ctx s0 x) = false := by
  obtain ⟨q, hn, quiet⟩ := quietAt_sound hq hf x h1 h2
  exact ⟨(newest_mem hn).2.1 ▸ (h.so a x q hn).inside (Or.inr (Or.inr quiet)), Mm a x q hn quiet⟩

theorem publicLoad_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ ρ1 : Nat → Int}
    {s s1 : Sym} {st st1 : State} (M : MarksOk ctx s0 s.q st) (Mm : MemMarksOk ctx s0 ρ s.mem st.marks.mem)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (C : Carried ctx s0 ρ s ρ1 s1 st1) {bind : Bind} {size : Nat} {a b : Expr}
    (h : publicLoad ctx bind s s1 size a b = true) :
    ∃ ad, addrOf bind st [a, b] = some ad ∧ anyMarked st.marks.mem ad size = false := by
  unfold publicLoad at h
  cases hx : plainRow ctx bind s a with
  | none => simp [hx] at h
  | some x =>
    cases hy : plainRow ctx bind s b with
    | none => simp [hx, hy] at h
    | some y =>
      simp only [hx, hy] at h
      obtain ⟨va, ea, xa, la, ba⟩ := plainRow_value E H wf hx
      obtain ⟨vb, eb, xb, lb, bb⟩ := plainRow_value E H wf hy
      have hb : bounded s.nvars (Lin.add (signed x) (signed y)) := bounded_add (bounded_signed ba) (bounded_signed bb)
      have hA : ev ρ (Lin.add (signed x) (signed y)) = ev ρ (signed x) + ev ρ (signed y) := ev_add _ _ _
      have sx := signed_ev ρ x
      have sy := signed_ev ρ y
      refine ⟨(va + (vb + 0)) % M64, by simp only [addrOf, values, ea, eb, Option.map, sumList], ?_⟩
      split at h
      · next r o hl =>
          obtain ⟨base, len, hreg, ho⟩ := locate_region hl
          simp only [hreg, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
          obtain ⟨⟨hsize, hhas⟩, hnh⟩ := h
          have hpos : 0 < size := by rcases hsize with ((rfl | rfl) | rfl) | rfl <;> decide
          obtain ⟨g1, g2, hmk⟩ := hasBytes_sound E M C hreg hnh size hhas hpos
          have hmem : (base, len) ∈ ctx.contract.regions := List.mem_of_getElem? hreg
          have hbase := (regions_lt hmem).1
          have eo : ev ρ1 o = ev ρ (Lin.add (signed x) (signed y)) - s0.reg base := by
            rw [ho, ev_sub, ev_var, C.holds.entry base hbase, ← ev_agree hb C.agree]
          obtain ⟨r1, r2⟩ := E.regionAt hmem
          have had : (va + (vb + 0)) % M64 = s0.reg base + (ev ρ1 o).toNat := by
            unfold M64 at *
            omega
          rw [had]
          exact hmk
      · split at h
        · -- a part of the frame or of a run given to write
          next ar o ha =>
          obtain ⟨e, _⟩ := areaOf_sound C.holds C.wf ha
          rw [← ev_agree hb C.agree, hA] at e
          have Mm1 := Mm.agree (fun p hp => ⟨(wf.pieces p hp).lo, (wf.pieces p hp).len⟩) C.agree
          have quiet := fun (k : Nat) (hk : k < size) => quietAt_marks C.holds.facts (H.agree wf C.agree).pieces Mm1 h (ev ρ1 o + k) (by omega) (by rw [ev_add, ev_const]; omega)
          refine anyMarked_none _ _ fun z z1 z2 => ?_
          obtain ⟨i0, _⟩ := quiet 0 (by omega)
          rw [Int.natCast_zero, Int.add_zero] at i0
          have g := E.addr i0
          have had : (va + (vb + 0)) % M64 = ar.addr ctx s0 (ev ρ1 o) := by unfold M64 at *; omega
          have := (quiet (z - (va + (vb + 0)) % M64) (by omega)).2
          rwa [E.addr_add i0, ← had, show (va + (vb + 0)) % M64 + (z - (va + (vb + 0)) % M64) = z by omega] at this
        ·
          cases hf : findOut (Lin.add (signed x) (signed y)) ctx.contract.fixeds 0 with
          | none => simp [hf] at h
          | some w =>
            obtain ⟨j, off, name, base, n, hw, _, hget, hoff⟩ := findOut_spec hf
            subst hw
            simp only [hf] at h
            have hget : ctx.contract.fixeds[j]? = some (name, base, n) := by simpa using hget
            cases hc : Lin.isConst off with
            | none => simp [hc] at h
            | some c =>
              simp only [hc, hget, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
              obtain ⟨⟨c0, c1⟩, hid⟩ := h
              have hmem : (name, base, n) ∈ ctx.contract.fixeds := List.mem_of_getElem? hget
              have hbase := fixeds_lt hmem
              have eo : (c : Int) = ev ρ (Lin.add (signed x) (signed y)) - s0.reg base := by
                rw [← ev_isConst (ρ := ρ) hc, hoff, ev_sub, ev_var, H.entry base hbase]
              obtain ⟨f1, f2, _, f4⟩ := E.fixedAt hmem
              by_cases hz : size = 0
              · subst hz; rfl
              have had : (va + (vb + 0)) % M64 = s0.reg base + c.toNat := by
                unfold M64 at *
                omega
              rw [had]
              refine anyMarked_none _ _ fun x x1 x2 => ?_
              have hnot : name ∉ ctx.contract.hidden := by
                intro hm
                rw [List.contains_iff_mem.mpr hm] at hid
                cases hid
              have hk : x - s0.reg base < n := by omega
              have hx : x = s0.reg base + (x - s0.reg base) := by omega
              rw [M.stable x (notFrame (by omega)) (fixed_notOut E hmem (by omega) (by omega))]
              rw [hx]
              exact E.quiet.2.2.2.1 name base n hmem hnot _ hk

/-! ## What an expression's value may be marked with -/

mutual
  theorem markOf_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ ρ1 : Nat → Int}
      {s s1 : Sym} {st st1 : State} (M : MarksOk ctx s0 s.q st) (Mm : MemMarksOk ctx s0 ρ s.mem st.marks.mem)
      (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
      (C : Carried ctx s0 ρ s ρ1 s1 st1) {bind : Bind} :
      ∀ (e : Expr) {m : Bool}, markOf ctx bind s s1 e = some m →
        addrsQuiet bind st e = true ∧ (m = false → exprMark bind st e = false)
    | .number _, _, _ => ⟨rfl, fun _ => rfl⟩
    | .lane _ _, m, h => by
      simp only [markOf] at h
      injection h with h; subst h
      exact ⟨rfl, fun x => by cases x⟩
    | .name n, m, h => by
      simp only [markOf] at h
      injection h with h; subst h
      refine ⟨rfl, fun x => ?_⟩
      exact (clean_sound M.reg (.name n) (by simpa using x)).1
    | .call f args, m, h => by
      simp only [markOf] at h
      cases hl : lowOnly bind f args with
      | some r =>
        -- the lowest byte of a general register: not marked where the register is not, or that byte is not
        simp only [hl] at h
        injection h with h; subst h
        obtain ⟨hf, n, ha, hn, hr⟩ := lowOnly_some hl
        subst hf ha
        refine ⟨by simp [addrsQuiet, addrsQuietAll, memWidth], fun hm => ?_⟩
        simp only [exprMark, hl]
        have hm : ¬ r ∈ s.q.regq → r ∈ s.q.lowq := by simpa using hm
        by_cases h1 : r ∈ s.q.regq
        · rw [M.reg r h1, Bool.false_and]
        · exact M.low r (hm h1)
      | none =>
      simp only [hl] at h
      split at h
      next hw =>
        split at h
        next hc =>
          obtain ⟨c1, c2⟩ := cleanAll_sound M.reg args hc
          refine ⟨by simp only [addrsQuiet, c1, c2, Bool.not_false, Bool.or_true, Bool.and_true], fun hm => ?_⟩
          split at h
          next size a b hs =>
            injection h with h
            subst h
            have hp : publicLoad ctx bind s s1 size a b = true := by simpa using hm
            obtain ⟨ad, ha, hmk⟩ := publicLoad_sound E M Mm H wf C hp
            simp only [exprMark, hl, c1, memSize_width hs, ha, hmk, Bool.or_false]
          next => injection h with h; subst h; cases hm
        next => cases h
      next hw =>
        have hw : memWidth f = none := by simpa using hw
        obtain ⟨c2, c1⟩ := marksOf_sound E M Mm H wf C args h
        exact ⟨by simp only [addrsQuiet, c2, hw, Option.isNone_none, Bool.true_or, Bool.and_true],
          fun hm => by simp only [exprMark, hl, c1 hm, hw, Bool.or_false]⟩
  theorem marksOf_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ ρ1 : Nat → Int}
      {s s1 : Sym} {st st1 : State} (M : MarksOk ctx s0 s.q st) (Mm : MemMarksOk ctx s0 ρ s.mem st.marks.mem)
      (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
      (C : Carried ctx s0 ρ s ρ1 s1 st1) {bind : Bind} :
      ∀ (es : List Expr) {m : Bool}, marksOf ctx bind s s1 es = some m →
        addrsQuietAll bind st es = true ∧ (m = false → exprMarks bind st es = false)
    | [], _, _ => ⟨rfl, fun _ => rfl⟩
    | e :: es, m, h => by
      simp only [marksOf] at h
      split at h
      next x y hx hy =>
        injection h with h
        subst h
        obtain ⟨a1, a2⟩ := markOf_sound E M Mm H wf C e hx
        obtain ⟨b1, b2⟩ := marksOf_sound E M Mm H wf C es hy
        refine ⟨by simp only [addrsQuietAll, a1, b1, Bool.and_true], fun hm => ?_⟩
        simp only [Bool.or_eq_false_iff] at hm
        simp only [exprMarks, a2 hm.1, b2 hm.2, Bool.or_false]
      next => cases h
end

/-! ## A statement -/

theorem allowed_at {p : Nat → Bool} : ∀ {n a : Nat}, allowed p a n = true → ∀ x, a ≤ x → x < a + n → p x = true
  | 0, a, _, x, h1, h2 => by omega
  | n + 1, a, h, x, h1, h2 => by
    simp only [allowed, Bool.and_eq_true] at h
    by_cases hx : x = a
    · subst hx; exact h.1
    · exact allowed_at h.2 x (by omega) (by omega)

/-- A statement that ran and whose place is memory: the machine was let write the place's bytes. -/
theorem store_allowed {perm : Perm} {bind : Bind} {base u : Nat} {st st1 : State} {stmt : Stmt}
    (h : execStmt perm bind base u st stmt = some st1) {f : String} {args : List Expr} {v : Expr}
    (hp : stmtParts stmt = some (.call f args, v)) :
    ∃ w ad, placeWidth stmt = some w ∧ addrOf bind st args = some ad ∧ allowed perm.write ad w = true := by
  cases stmt with
  | nothing => cases hp
  | touch _ => cases hp
  | ret => cases hp
  | retLink _ => cases hp
  | call _ => cases hp
  | callLink _ _ => cases hp
  | syscall => cases hp
  | jump _ _ => cases hp
  | set place v' =>
    simp only [stmtParts] at hp
    injection hp with hp
    injection hp with h1 h2
    subst h1 h2
    simp only [execStmt] at h
    cases hx : (if isUnknown v' = true then some u else value perm bind st v') with
    | none => simp [hx] at h
    | some x =>
      simp only [hx] at h
      cases hs : memSize f with
      | none => simp [hs] at h
      | some size =>
        cases hv : values perm bind st args with
        | none => simp [hs, hv] at h
        | some vs =>
          simp only [hs, hv] at h
          split at h
          next ha => exact ⟨size, sumList vs % M64, by simp only [placeWidth, hs], by simp only [addrOf, values_all args hv, Option.map], ha⟩
          next => cases h
  | vset place v' =>
    simp only [stmtParts] at hp
    injection hp with hp
    injection hp with h1 h2
    subst h1 h2
    simp only [execStmt] at h
    split at h
    next vs l hvs _ =>
      split at h
      next ha =>
        simp only [Bool.and_eq_true] at ha
        exact ⟨16, sumList vs % M64, rfl, by simp only [addrOf, values_all args hvs, Option.map], ha.2⟩
      next => cases h
    next => cases h
  | vset512 place v' =>
    simp only [stmtParts] at hp
    injection hp with hp
    injection hp with h1 h2
    subst h1 h2
    simp only [execStmt, execVec512] at h
    cases hl : lanesOf512 perm bind st v' with
    | none => simp [hl] at h
    | some lanes =>
      simp only [hl, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · cases h
      · simp only [addr512] at h
        cases hvs : values perm bind st args with
        | none => simp [hvs] at h
        | some vs =>
          simp only [hvs, Option.bind_eq_bind, Option.bind_some] at h
          split at h
          · simp only [Option.bind_some] at h
            split at h
            next ha => exact ⟨64, sumList vs % M64, rfl, by simp only [addrOf, values_all args hvs, Option.map], ha⟩
            next => cases h
          · simp at h

/-- A statement that ran and whose place is memory: the machine evaluated its address arguments. -/
theorem store_values {perm : Perm} {bind : Bind} {base u : Nat} {st st1 : State} {stmt : Stmt}
    (h : execStmt perm bind base u st stmt = some st1) {f : String} {args : List Expr} {v : Expr}
    (hp : stmtParts stmt = some (.call f args, v)) :
    ∃ w vs, placeWidth stmt = some w ∧ values perm bind st args = some vs ∧ addrOf bind st args = some (sumList vs % M64) := by
  cases stmt with
  | nothing | touch _ | ret | retLink _ | call _ | callLink _ _ | syscall | jump _ _ => cases hp
  | set place v' =>
    simp only [stmtParts, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp; simp only [execStmt] at h
    cases hx : (if isUnknown v' = true then some u else value perm bind st v') with
    | none => simp [hx] at h
    | some x =>
      simp only [hx] at h
      cases hs : memSize f with
      | none => simp [hs] at h
      | some size =>
        cases hv : values perm bind st args with
        | none => simp [hs, hv] at h
        | some vs => exact ⟨size, vs, by simp only [placeWidth, hs], rfl, by simp only [addrOf, values_all args hv, Option.map]⟩
  | vset place v' =>
    simp only [stmtParts, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp; simp only [execStmt] at h
    split at h
    next vs _ hvs _ => exact ⟨16, vs, rfl, hvs, by simp only [addrOf, values_all args hvs, Option.map]⟩
    next => cases h
  | vset512 place v' =>
    simp only [stmtParts, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp; simp only [execStmt, execVec512] at h
    cases hl : lanesOf512 perm bind st v' with
    | none => simp [hl] at h
    | some lanes =>
      simp only [hl, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · cases h
      · simp only [addr512] at h
        cases hvs : values perm bind st args with
        | none => simp [hvs] at h
        | some vs => exact ⟨64, vs, rfl, rfl, by simp only [addrOf, values_all args hvs, Option.map]⟩

theorem storeValClean_sound {ctx : Ctx} {s0 : State} {bind : Bind} {s : Sym} {st : State}
    {f : String} {args : List Expr} {v : Expr}
    (M : MarksOk ctx s0 s.q st) (hc : storeValClean bind s (.set (.call f args) v) = true) :
    exprMark bind st v = false := by
  unfold storeValClean at hc
  cases v with
  | call f' args' =>
    dsimp only at hc
    cases hl : lowOnly bind f' args' with
    | none => simp only [hl] at hc; exact (clean_sound M.reg (.call f' args') hc).1
    | some r =>
      simp only [hl, Bool.or_eq_true] at hc
      simp only [exprMark, hl]
      rcases hc with hr | hlow
      · rw [M.reg r (List.contains_iff_mem.mp hr), Bool.false_and]
      · exact M.low r (List.contains_iff_mem.mp hlow)
  | name _ | number _ | lane _ _ => exact (clean_sound M.reg _ hc).1

/-- The marks of memory after a statement are those that the verifier says. -/
theorem MemMarkEffect.marksAfter {ctx : Ctx} {s0 : State} {bind : Bind} {stmt : Stmt}
    {ρ ρ' : Nat → Int} {s s' : Sym} {st : State} (M : MarksOk ctx s0 s.q st) (Mm : MemMarksOk ctx s0 ρ s.mem st.marks.mem)
    (heff : MemMarkEffect ctx s0 (ctx.contract.perm s0) bind stmt (storeValClean bind s stmt) ρ s st ρ' s') :
    MemMarksOk ctx s0 ρ' s'.mem (Ode.marksAfter bind st stmt).mem := by
  rcases heff with ⟨no, hsub⟩ | ⟨f, args, v, vs, sz, hp, hsz, hvs, hstep⟩
  · have same : (Ode.marksAfter bind st stmt).mem = st.marks.mem := by
      unfold Ode.marksAfter
      cases hp : stmtParts stmt with
      | none => rfl
      | some pv =>
        obtain ⟨place, v⟩ := pv
        cases place with
        | call f args => exact absurd hp (no f args v)
        | number _ | lane _ _ => rfl
        | name n =>
          cases stmt with
          | set _ _ => dsimp only; split <;> (try rfl); split <;> (try rfl); split <;> rfl
          | _ => rfl
    rw [same]; exact hsub _ Mm
  · have had : addrOf bind st args = some (sumList vs % M64) := by simp only [addrOf, values_all args hvs, Option.map]
    obtain ⟨b, hb, hm⟩ : ∃ b, (storeValClean bind s stmt = true → b = false) ∧ (Ode.marksAfter bind st stmt).mem = markBytes st.marks.mem (sumList vs % M64) sz b := by
      cases stmt with
      | set place v' =>
        simp only [stmtParts, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact ⟨exprMark bind st v', storeValClean_sound M, by simp only [Ode.marksAfter, stmtParts, hsz, had]⟩
      | vset _ _ | vset512 _ _ =>
        have hp' := hp
        simp only [stmtParts, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact ⟨true, by simp [storeValClean], by simp only [Ode.marksAfter, stmtParts, hsz, had]⟩
      | _ => cases hp
    rw [hm]; exact hstep _ b hb Mm

/-- A statement that ran, touching only what the contract lets the function touch: outside the frame and
the runs given to write every byte of memory is marked as it was. -/
theorem marksAfter_stable {ctx : Ctx} {s0 : State} {bind : Bind} {base u : Nat} {st st1 : State} {stmt : Stmt}
    (h : execStmt (ctx.contract.perm s0) bind base u st stmt = some st1) (a : Nat)
    (hf : ctx.contract.inFrame s0 a = false) (ho : ctx.contract.inOut s0 a = false) :
    (marksAfter bind st stmt).mem a = st.marks.mem a := by
  unfold marksAfter
  cases hp : stmtParts stmt with
  | none => rfl
  | some pv =>
    obtain ⟨place, v⟩ := pv
    cases place with
    | call f args =>
      obtain ⟨w, ad, hw, ha, hal⟩ := store_allowed h hp
      simp only [hw, ha]
      show markBytes st.marks.mem ad w _ a = st.marks.mem a
      unfold markBytes
      split
      next hin =>
        have := allowed_at hal a hin.1 hin.2
        simp [Contract.perm, hf, ho] at this
      next => rfl
    | number _ => rfl
    | lane _ _ => rfl
    | name n =>
      cases stmt with
      | set _ _ =>
        simp only
        split
        · rfl
        · split
          · rfl
          · split <;> rfl
      | vset _ _ => rfl
      | vset512 _ _ => rfl
      | nothing => cases hp
      | touch _ => cases hp
      | ret => cases hp
      | retLink _ => cases hp
      | call _ => cases hp
      | callLink _ _ => cases hp
      | syscall => cases hp
      | jump _ _ => cases hp

/-- The statement sets no general register and no flag. -/
def NoRegSet : Stmt → Expr → Prop
  | .set _ _, .name _ => False
  | _, _ => True

theorem marksAfter_same {bind : Bind} {st : State} {stmt : Stmt} {place v : Expr} (hp : stmtParts stmt = some (place, v))
    (hk : NoRegSet stmt place) :
    (marksAfter bind st stmt).reg = st.marks.reg ∧ (marksAfter bind st stmt).zf = st.marks.zf ∧
    (marksAfter bind st stmt).cf = st.marks.cf ∧ (marksAfter bind st stmt).low = st.marks.low := by
  cases stmt with
  | nothing => cases hp
  | touch _ => cases hp
  | ret => cases hp
  | retLink _ => cases hp
  | call _ => cases hp
  | callLink _ _ => cases hp
  | syscall => cases hp
  | jump _ _ => cases hp
  | set pl v' =>
    simp only [stmtParts] at hp
    injection hp with hp
    injection hp with h1 h2
    subst h1 h2
    cases pl with
    | name _ => exact hk.elim
    | number _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | lane _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | call f args => simp only [marksAfter, stmtParts]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | vset pl v' =>
    simp only [stmtParts] at hp
    injection hp with hp
    injection hp with h1 h2
    subst h1 h2
    cases pl with
    | name _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | number _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | lane _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | call f args => simp only [marksAfter, stmtParts]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | vset512 pl v' =>
    simp only [stmtParts] at hp
    injection hp with hp
    injection hp with h1 h2
    subst h1 h2
    cases pl with
    | name _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | number _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | lane _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | call f args => simp only [marksAfter, stmtParts]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! The marks of a statement are worked out from the registers of the state before and from what is known
not to be marked there, and from nothing else of it. -/

theorem plainRow_light (bind : Bind) (s : Sym) (e : Expr) : plainRow ctx bind s.light e = plainRow ctx bind s e := by
  cases e <;> rfl

theorem publicLoad_light (ctx : Ctx) (bind : Bind) (s s1 : Sym) (size : Nat) (a b : Expr) :
    publicLoad ctx bind s.light s1 size a b = publicLoad ctx bind s s1 size a b := by
  unfold publicLoad
  rw [plainRow_light, plainRow_light]
  rfl

mutual
  theorem markOf_light (ctx : Ctx) (bind : Bind) (s s1 : Sym) : ∀ (e : Expr), markOf ctx bind s.light s1 e = markOf ctx bind s s1 e
    | .number _ => rfl
    | .lane _ _ => rfl
    | .name _ => rfl
    | .call f args => by
      simp only [markOf, marksOf_light ctx bind s s1 args, publicLoad_light]
      rfl
  theorem marksOf_light (ctx : Ctx) (bind : Bind) (s s1 : Sym) : ∀ (es : List Expr), marksOf ctx bind s.light s1 es = marksOf ctx bind s s1 es
    | [] => rfl
    | e :: es => by simp only [marksOf, markOf_light ctx bind s s1 e, marksOf_light ctx bind s s1 es]
end

theorem lowClean_light (ctx : Ctx) (bind : Bind) (s s1 : Sym) (v : Expr) :
    lowClean ctx bind s.light s1 v = lowClean ctx bind s s1 v := by
  unfold lowClean
  split
  · rw [markOf_light]
  · rfl

theorem stmtMarks_light (ctx : Ctx) (bind : Bind) (s s1 : Sym) (st : Stmt) :
    stmtMarks ctx bind s.light s1 st = stmtMarks ctx bind s s1 st := by
  cases st with
  | set place v => simp only [stmtMarks, markOf_light, lowClean_light]; rfl
  | vset place v | vset512 place v =>
    cases place <;> rfl
  | _ => rfl

/-- Where the verifier has the lowest byte of what an expression stands for as not marked, it is not. -/
theorem lowClean_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ ρ1 : Nat → Int}
    {s s1 : Sym} {st st1 : State} (M : MarksOk ctx s0 s.q st) (Mm : MemMarksOk ctx s0 ρ s.mem st.marks.mem)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (C : Carried ctx s0 ρ s ρ1 s1 st1) {bind : Bind} {v : Expr} (h : lowClean ctx bind s s1 v = true) :
    lowMark bind st v = false := by
  unfold lowClean at h
  split at h
  next f x w =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hf, hw⟩ := h
    subst hf
    have e : lowMark bind st (.call "setlow8" [x, w]) = exprMark bind st w := by simp [lowMark]
    rw [e]
    exact (markOf_sound E M Mm H wf C w hw).2 rfl
  next => cases h

/-- A STATEMENT. Where the verifier has followed the marks over a statement (`stmtMarks`), the statement
uses nothing marked in a way that shows, and what the verifier then has as not marked is not marked in
the state the machine goes on in. -/
theorem stmtMarks_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ ρ1 : Nat → Int}
    {s s1 : Sym} {st st1 : State} (M : MarksOk ctx s0 s.q st) (Mm : MemMarksOk ctx s0 ρ s.mem st.marks.mem)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (C : Carried ctx s0 ρ s ρ1 s1 st1) {bind : Bind} {base u : Nat} {stmt : Stmt}
    (hx : execStmt (ctx.contract.perm s0) bind base u st stmt = some st1) {q' : SMarks}
    (hm : stmtMarks ctx bind s s1 stmt = some q') :
    quietStmt bind st stmt = true ∧ MarksOk ctx s0 q' (noted bind st stmt st1) := by
  have stable : ∀ a, ctx.contract.inFrame s0 a = false → ctx.contract.inOut s0 a = false →
      (marksAfter bind st stmt).mem a = s0.marks.mem a := fun a hf ho => by
    rw [marksAfter_stable hx a hf ho]; exact M.stable a hf ho
  have keep : ∀ {place v : Expr}, stmtParts stmt = some (place, v) → NoRegSet stmt place → MarksOk ctx s0 s.q (noted bind st stmt st1) := fun hp hk => by
    obtain ⟨e1, e2, e3, e4⟩ := marksAfter_same (bind := bind) (st := st) hp hk
    refine ⟨fun r hr => ?_, fun hz => ?_, fun hc => ?_, stable, fun r hr => ?_⟩
    · show (marksAfter bind st stmt).reg r = false
      rw [e1]; exact M.reg r hr
    · show (marksAfter bind st stmt).zf = false
      rw [e2]; exact M.zf hz
    · show (marksAfter bind st stmt).cf = false
      rw [e3]; exact M.cf hc
    · show ((marksAfter bind st stmt).reg r && (marksAfter bind st stmt).low r) = false
      rw [e1, e4]; exact M.low r hr
  cases stmt with
  | nothing =>
    simp only [stmtMarks] at hm
    injection hm with hm; subst hm
    exact ⟨rfl, M.reg, M.zf, M.cf, stable, M.low⟩
  | touch args =>
    simp only [stmtMarks] at hm
    split at hm
    next hc =>
      injection hm with hm; subst hm
      obtain ⟨c1, c2⟩ := cleanAll_sound M.reg args hc
      exact ⟨by simp only [quietStmt, c1, c2, Bool.not_false, Bool.and_true], M.reg, M.zf, M.cf, stable, M.low⟩
    next => cases hm
  | ret => simp [stmtMarks] at hm
  | retLink _ => simp [stmtMarks] at hm
  | call _ => simp [stmtMarks] at hm
  | callLink _ _ => simp [stmtMarks] at hm
  | syscall => simp [stmtMarks] at hm
  | jump _ _ => simp [stmtMarks] at hm
  | vset place v | vset512 place v =>
    simp only [stmtMarks] at hm
    split at hm
    next hqv =>
      have qv := quietS_sound M.reg v hqv
      cases place with
      | call f args =>
        simp only at hm
        split at hm
        next hc =>
          injection hm with hm; subst hm
          obtain ⟨c1, c2⟩ := cleanAll_sound M.reg args hc
          exact ⟨by simp only [quietStmt, stmtParts, qv, c1, c2, Bool.not_false, Bool.and_true], keep rfl trivial⟩
        next => cases hm
      | name _ | number _ | lane _ _ =>
        simp only at hm; injection hm with hm; subst hm
        exact ⟨by simp only [quietStmt, stmtParts, qv, Bool.and_true], keep rfl trivial⟩
    next => cases hm
  | set place v =>
    simp only [stmtMarks] at hm
    cases hmv : markOf ctx bind s s1 v with
    | none => simp [hmv] at hm
    | some m =>
      simp only [hmv] at hm
      obtain ⟨qv, mv⟩ := markOf_sound E M Mm H wf C v hmv
      cases place with
      | number _ => simp at hm
      | lane _ _ => simp at hm
      | call f args =>
        simp only at hm
        split at hm
        next hc =>
          injection hm with hm; subst hm
          obtain ⟨c1, c2⟩ := cleanAll_sound M.reg args hc
          exact ⟨by simp only [quietStmt, stmtParts, qv, c1, c2, Bool.not_false, Bool.and_true], keep rfl trivial⟩
        next => cases hm
      | name n =>
        simp only at hm
        refine ⟨by simp only [quietStmt, stmtParts, qv, Bool.and_true], ?_⟩
        by_cases hz : (n == "zf") = true
        · simp only [hz, if_true] at hm
          injection hm with hm; subst hm
          refine ⟨fun r hr => ?_, fun hq => ?_, fun hq => ?_, stable, fun r hr => ?_⟩
          rotate_right
          · show ((marksAfter bind st (.set (.name n) v)).reg r && (marksAfter bind st (.set (.name n) v)).low r) = false
            simp only [marksAfter, stmtParts, hz, if_true]; exact M.low r hr
          · show (marksAfter bind st (.set (.name n) v)).reg r = false
            simp only [marksAfter, stmtParts, hz, if_true]; exact M.reg r hr
          · show (marksAfter bind st (.set (.name n) v)).zf = false
            simp only [marksAfter, stmtParts, hz, if_true]
            exact mv (by simpa using hq)
          · show (marksAfter bind st (.set (.name n) v)).cf = false
            simp only [marksAfter, stmtParts, hz, if_true]; exact M.cf hq
        · simp only [hz, if_false, Bool.false_eq_true] at hm
          by_cases hcf : (n == "cf") = true
          · simp only [hcf, if_true] at hm
            injection hm with hm; subst hm
            refine ⟨fun r hr => ?_, fun hq => ?_, fun hq => ?_, stable, fun r hr => ?_⟩
            rotate_right
            · show ((marksAfter bind st (.set (.name n) v)).reg r && (marksAfter bind st (.set (.name n) v)).low r) = false
              simp only [marksAfter, stmtParts, hz, hcf, if_true, if_false, Bool.false_eq_true]; exact M.low r hr
            · show (marksAfter bind st (.set (.name n) v)).reg r = false
              simp only [marksAfter, stmtParts, hz, hcf, if_true, if_false, Bool.false_eq_true]; exact M.reg r hr
            · show (marksAfter bind st (.set (.name n) v)).zf = false
              simp only [marksAfter, stmtParts, hz, hcf, if_true, if_false, Bool.false_eq_true]; exact M.zf hq
            · show (marksAfter bind st (.set (.name n) v)).cf = false
              simp only [marksAfter, stmtParts, hz, hcf, if_true, if_false, Bool.false_eq_true]
              exact mv (by simpa using hq)
          · simp only [hcf, if_false, Bool.false_eq_true] at hm
            cases hr : regOf bind n with
            | none => simp [hr] at hm
            | some r =>
              simp only [hr] at hm
              injection hm with hm; subst hm
              refine ⟨fun k hk => ?_, fun hq => ?_, fun hq => ?_, stable, fun k hk => ?_⟩
              rotate_right
              · -- the lowest bytes: the register set has one known not to be marked only by `lowClean`
                show ((marksAfter bind st (.set (.name n) v)).reg k && (marksAfter bind st (.set (.name n) v)).low k) = false
                simp only [marksAfter, stmtParts, hz, hcf, hr, if_false, Bool.false_eq_true]
                show ((if k = r then exprMark bind st v else st.marks.reg k) && (if k = r then lowMark bind st v else st.marks.low k)) = false
                simp only at hk
                by_cases hkr : k = r
                · rw [if_pos hkr, if_pos hkr]
                  cases hlc : lowClean ctx bind s s1 v with
                  | false =>
                    simp only [hlc, Bool.false_eq_true, if_false] at hk
                    have := (List.mem_filter.mp hk).2
                    simp [hkr] at this
                  | true => rw [lowClean_sound E M Mm H wf C hlc, Bool.and_false]
                · rw [if_neg hkr, if_neg hkr]
                  have hk' : k ∈ s.q.lowq := by
                    cases hlc : lowClean ctx bind s s1 v with
                    | false =>
                      simp only [hlc, Bool.false_eq_true, if_false] at hk
                      exact (List.mem_filter.mp hk).1
                    | true =>
                      simp only [hlc, if_true, List.mem_cons] at hk
                      rcases hk with hk | hk
                      · exact absurd hk hkr
                      · exact (List.mem_filter.mp hk).1
                  exact M.low k hk'
              · show (marksAfter bind st (.set (.name n) v)).reg k = false
                simp only [marksAfter, stmtParts, hz, hcf, hr, if_false, Bool.false_eq_true]
                show (if k = r then exprMark bind st v else st.marks.reg k) = false
                simp only at hk
                by_cases hkr : k = r
                · rw [if_pos hkr]
                  cases m with
                  | false => exact mv rfl
                  | true =>
                    simp only [if_true] at hk
                    have := (List.mem_filter.mp hk).2
                    simp [hkr] at this
                · rw [if_neg hkr]
                  cases m with
                  | false =>
                    simp only [Bool.false_eq_true, if_false, List.mem_cons] at hk
                    rcases hk with hk | hk
                    · exact absurd hk hkr
                    · exact M.reg k (List.mem_filter.mp hk).1
                  | true =>
                    simp only [if_true] at hk
                    exact M.reg k (List.mem_filter.mp hk).1
              · show (marksAfter bind st (.set (.name n) v)).zf = false
                simp only [marksAfter, stmtParts, hz, hcf, hr, if_false, Bool.false_eq_true]; exact M.zf hq
              · show (marksAfter bind st (.set (.name n) v)).cf = false
                simp only [marksAfter, stmtParts, hz, hcf, hr, if_false, Bool.false_eq_true]; exact M.cf hq

/-! ## What does not mention the marks -/

theorem Holds.q {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (x : SMarks) :
    Holds ctx s0 ρ { s with q := x } st :=
  ⟨H.entry, H.reg, H.small, H.zf, H.cf, H.facts, H.bytes, H.spec, H.mem, H.words, H.known, H.pieces, H.vecIntact, H.mutBytes⟩

theorem WF.q {s : Sym} (wf : WF ctx s) (x : SMarks) : WF ctx { s with q := x } :=
  ⟨wf.regs, wf.reg, wf.zf, wf.cf, wf.facts, wf.bytes, wf.spec, wf.words.mono rfl rfl (Nat.le_refl _), wf.known, wf.pieces, wf.mutBytes⟩

theorem Carried.q {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {s s' : Sym} {st : State} (c : Carried ctx s0 ρ s ρ' s' st) (x : SMarks) :
    Carried ctx s0 ρ s ρ' { s' with q := x } st := ⟨c.agree, c.mono, c.holds.q x, c.wf.q x⟩

/-! ## A jump, a return -/

theorem jumpTarget_quiet {bind : Bind} {target : Expr} {t : Nat} (h : jumpTarget bind target = some t) (st : State) :
    addrsQuiet bind st target = true ∧ exprMark bind st target = false := by
  cases target with
  | name n =>
    simp only [jumpTarget] at h
    split at h
    next hn => exact ⟨rfl, by simp only [exprMark, hn, if_true]⟩
    next => cases h
  | number _ => simp [jumpTarget] at h
  | lane _ _ => simp [jumpTarget] at h
  | call _ _ => simp [jumpTarget] at h

/-- At a return the verifier has let through, on x86-64, the address returned to is not marked: its eight
bytes at the stack pointer. (On AArch64 a register holds it, and the verifier has that register as not marked.) -/
theorem return_quiet {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (M : MarksOk ctx s0 s.q st) (H : Holds ctx s0 ρ s st) (ha : ctx.contract.arm64 = false) (hsp : s.sp = some 0)
    (hq : s.q.regq.contains RSP = true) : quietRet st = true := by
  have hreg : st.marks.reg RSP = false := M.reg RSP (List.contains_iff_mem.mp hq)
  have e : st.reg RSP = s0.reg RSP := by
    have h1 := H.reg RSP ctx.rsp_lt
    have h2 := ev_isConst (ρ := ρ) hsp
    rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at h2
    omega
  have hs := E.stack
  have hslot : ctx.contract.slot = 8 := by simp only [Contract.slot, ha, Bool.false_eq_true, if_false]
  have hback : ∀ k, k < 8 → s0.marks.mem (s0.reg RSP + k) = false := by
    have := E.quiet.2.1
    simpa only [Contract.backQuiet, ha, Bool.false_eq_true, if_false] using this
  simp only [quietRet, hreg, Bool.not_false, Bool.true_and, Bool.not_eq_true']
  rw [e]
  refine anyMarked_none _ _ fun x x1 x2 => ?_
  rw [M.stable x (notFrame (Or.inr x1)) (E.frame_notOut (by omega) (by omega))]
  have := hback (x - s0.reg RSP) (by omega)
  rw [show s0.reg RSP + (x - s0.reg RSP) = x by omega] at this
  exact this

/-! ## A place -/

theorem arriveCommon_q {ctx : Ctx} {kind vecMsg : String} {pl : Place} {first s : Sym} {items : Items} {r : Sym × Items}
    (h : arriveCommon ctx kind vecMsg pl first s items = .ok r) :
    first.q.regq.all s.q.regq.contains = true := by
  unfold arriveCommon at h
  cases hfind : pl.keep.find? (fun r => s.reg r != first.reg r) with
  | some _ => simp only [hfind] at h; exact (refuse_ok h).elim
  | none =>
    simp only [hfind] at h
    cases h1 : (first.q.regq.all s.q.regq.contains) with
    | false => simp only [h1, Bool.not_false, ↓reduceIte] at h; exact (refuse_ok h).elim
    | true => rfl

theorem arriveJoin_q {ctx : Ctx} {pl : Place} {first s : Sym} {items : Items} {r : Unit × Items}
    (h : arriveJoin ctx pl first s items = .ok r) :
    first.q.regq.all s.q.regq.contains = true := by
  unfold arriveJoin at h
  obtain ⟨_, _, hc, _⟩ := V.bind_ok h
  exact arriveCommon_q hc

theorem arrive_q {ctx : Ctx} {pl : Place} {first s : Sym} {d : Row} {items : Items} {r : Unit × Items}
    (h : arrive ctx pl first d s items = .ok r) :
    first.q.regq.all s.q.regq.contains = true := by
  unfold arrive at h
  obtain ⟨_, _, hc, _⟩ := V.bind_ok h
  exact arriveCommon_q hc

/-- The registers a place's general state takes as not marked are among those not marked on first coming. -/
theorem placeQuiet_all (ctx : Ctx) (pl : Place) (regq : List Nat) : (placeQuiet ctx pl regq).all regq.contains = true :=
  List.all_eq_true.mpr fun r m => List.contains_iff_mem.mpr (List.mem_filter.mp m).1

/-- Clearing the mark of register `r` preserves `MarksOk` and adds `r` to `q.regq`. -/
theorem MarksOk.unmarkReg {ctx : Ctx} {s0 : State} {q : SMarks} {st : State} (M : MarksOk ctx s0 q st) (r : Nat) :
    MarksOk ctx s0 { q with regq := r :: q.regq }
      { st with marks := { st.marks with reg := fun k => if k = r then false else st.marks.reg k } } := by
  refine ⟨fun k hk => ?_, M.zf, M.cf, M.stable, fun k hk => ?_⟩
  · rcases List.mem_cons.mp hk with rfl | hk
    · simp
    · show (if k = r then false else st.marks.reg k) = false
      split
      · rfl
      · exact M.reg k hk
  · show ((if k = r then false else st.marks.reg k) && st.marks.low k) = false
    split
    · rfl
    · exact M.low k hk

/-- What is so of the marks where more registers are known not to be marked is so where fewer are. -/
theorem MarksOk.fewer {ctx : Ctx} {s0 : State} {q : SMarks} {st : State} (M : MarksOk ctx s0 q st) {regs : List Nat} (hr : regs.all q.regq.contains = true) :
    MarksOk ctx s0 { regq := regs } st :=
  ⟨fun r hr' => M.reg r (List.contains_iff_mem.mp (List.all_eq_true.mp hr r hr')), (fun x => by cases x), (fun x => by cases x), M.stable, fun _ m => nomatch m⟩

/-! ## A call -/

/-- The stack pointer is no register a called function is said to keep; nor is the register a number is
returned in. -/
theorem rsp_not_kept (c : Contract) : c.keeps.contains RSP = false := by
  cases hk : c.keeps.contains RSP with
  | false => rfl
  | true => exact absurd rfl (keeps_spec (List.contains_iff_mem.mp hk)).2.1

theorem callReturnsClean_givesNumber {ctx : Ctx} {s : Sym} {c : Contract} (h : callReturnsClean ctx s c = true) :
    c.givesNumber = true := by
  unfold callReturnsClean at h
  unfold Contract.givesNumber
  cases hr : c.returns with
  | some e => simp [hr]
  | none =>
    simp only [hr, Option.isSome_none, Bool.false_or] at h ⊢
    by_cases hrf : c.resultFollowsTrace = true
    · unfold Contract.resultFollowsTrace at hrf
      exact (Bool.and_eq_true _ _ |>.mp hrf).1
    · simp only [hrf, Bool.false_eq_true, ↓reduceIte] at h
      cases hri : c.result.isSome with
      | true => rfl
      | false => simp [hri] at h

/-- A call marks no register: one that was not marked is not marked in the state the called function
starts in. -/
theorem afterCall_marks_reg {p q : Program} {i : Instr} {st : State} {r : Nat} (h : st.marks.reg r = false) :
    (afterCall p q i st).marks.reg r = false := by
  cases hl : callLink i with
  | none => rw [afterCall_stack hl]; exact h
  | some l =>
    rw [afterCall_link hl]
    show (if r = l then false else st.marks.reg r) = false
    split
    · rfl
    · exact h

/-- The marks of memory in the state the called function starts in: as they were, but that the bytes of the
address to come back to below the stack pointer (eight on x86-64, none on AArch64) are not marked. -/
theorem afterCall_marks_mem {c : Contract} {p q : Program} {i : Instr} {st : State} (hl : callLink i = c.link) :
    (afterCall p q i st).marks.mem = markBytes st.marks.mem (st.reg RSP - c.slot) c.slot false := by
  cases h : c.link with
  | none => rw [afterCall_stack (hl.trans h), (Contract.link_none h).2]
  | some l =>
    rw [afterCall_link (hl.trans h), (Contract.link_some h).2.2]
    funext a
    show st.marks.mem a = markBytes st.marks.mem (st.reg RSP - 0) 0 false a
    unfold markBytes
    rw [if_neg (by omega)]

theorem inoutsIn_mem : ∀ (args : List (String × Kind)) (regs : List Nat) (x : String) (r n : Nat),
    (x, r, n) ∈ inoutsIn args regs → r ∈ regs
  | [], _, _, _, _, h => by simp [inoutsIn] at h
  | _ :: _, [], _, _, _, h => by simp [inoutsIn] at h
  | (_, .inout _) :: args, r0 :: regs, x, r, n, h => by
    simp only [inoutsIn, List.mem_cons] at h
    rcases h with he | h
    · injection he with _ he; injection he with hr _; subst hr; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (inoutsIn_mem args regs x r n h)
  | (_, .number) :: args, _ :: regs, x, r, n, h
  | (_, .bytes _) :: args, _ :: regs, x, r, n, h
  | (_, .bytesConst _) :: args, _ :: regs, x, r, n, h
  | (_, .fixed _) :: args, _ :: regs, x, r, n, h
  | (_, .out _) :: args, _ :: regs, x, r, n, h => by
    simp only [inoutsIn] at h; exact List.mem_cons_of_mem _ (inoutsIn_mem args regs x r n h)

theorem afterCall_marks_mem_clean {p q : Program} {i : Instr} {st : State} {x : Nat}
    (h : st.marks.mem x = false) : (afterCall p q i st).marks.mem x = false := by
  cases hl : callLink i with
  | none =>
    rw [afterCall_stack hl]
    show markBytes st.marks.mem (st.reg RSP - 8) 8 false x = false
    unfold markBytes
    split
    · rfl
    · exact h
  | some lr =>
    rw [afterCall_link hl]; exact h

theorem RegionLen.ev_rowIn {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) {l : RegionLen} (hl : ∀ lr, l = .reg lr → lr < ctx.nreg) :
    (l.val st : Int) = ev ρ (l.rowIn s) := by
  cases l with
  | reg lr => exact H.reg lr (hl lr rfl)
  | const n => simp only [RegionLen.val, RegionLen.rowIn, ev_const]

/-- A part of the frame that is said to be quiet, as a register has its address. -/
theorem frameQuiet_marks {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} (Mm : MemMarksOk ctx s0 ρ s.mem st.marks.mem) (H : Holds ctx s0 ρ s st)
    {r n : Nat} {o : Int} (hr : r < ctx.nreg) (hf : frameAt s r = some o) (hq : quietAt s.facts .frame (Lin.const o) (Lin.const (o + (n : Int))) s.mem = true) :
    ∀ k, k < n → st.marks.mem (st.reg r + k) = false := fun k hk => by
  have q := fun (j : Nat) (hj : j < n) => quietAt_marks H.facts H.pieces Mm hq (o + j) (by rw [ev_const]; omega) (by rw [ev_const]; omega)
  have i0 := (q 0 (by omega)).1; rw [Int.natCast_zero, Int.add_zero] at i0
  have hx := H.reg r hr
  have e := ev_isConst (ρ := ρ) hf
  rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at e
  have g := (E.addr i0).1; simp only [Area.base] at g
  have := (q k hk).2
  rwa [E.addr_add i0, show Area.frame.addr ctx s0 o = st.reg r by omega] at this

/-- An array that a called function may change, where it is said to be quiet. -/
theorem callerMutAt_marks {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} (Mm : MemMarksOk ctx s0 ρ s.mem st.marks.mem) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {r n : Nat} {a : Area} {o : Int} {v : SVal} (hr : r < ctx.nreg) (h : callerMutAt ctx s r n = some (a, o, v, true)) : ∀ k, k < n → st.marks.mem (st.reg r + k) = false := fun k hk => by
  obtain ⟨hv, ha, _⟩ := callerMutAt_spec h
  obtain ⟨_, _, _, _, _, _, g⟩ := valueAt_sound (T := s.terms) H.facts (bounded_const _ _) hv H.pieces.good wf.pieces
  have at' := fun (j : Nat) (hj : j < n) => (H.valueAt E wf (bounded_const _ _) hv).2.2.2.elim fun _ w => (w.2.2 j hj).1
  have i0 := at' 0 (by omega); rw [Int.natCast_zero, Int.add_zero, ev_const] at i0
  obtain ⟨q, hn, _, hq, _⟩ := g k hk
  have := Mm _ _ q hn (hq rfl)
  have hx := H.reg r hr
  have e := ha (ρ := ρ) (s0 := s0) H.entry
  have ad := (E.addr i0).1
  rwa [ev_const, E.addr_add i0, show a.addr ctx s0 o = st.reg r by omega] at this

/-- Bytes given to a called function to read, where they are said to be quiet: they have no mark, nor have the registers that say where they are. -/
theorem runClean_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} (M : MarksOk ctx s0 s.q st) (Mm : MemMarksOk ctx s0 ρ s.mem st.marks.mem)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {r : Nat} {l : RegionLen} (h : runClean ctx s r l = true) (hr : r < ctx.nreg) (hl : ∀ lr, l = .reg lr → lr < ctx.nreg) :
    s.q.regq.contains r = true ∧ (∀ lr, l = .reg lr → s.q.regq.contains lr = true) ∧ ∀ k, k < l.val st → st.marks.mem (st.reg r + k) = false := by
  unfold runClean at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hqr, hql⟩, h⟩ := h
  refine ⟨hqr, fun lr e => by subst e; exact hql, ?_⟩
  have len := RegionLen.ev_rowIn H hl
  have hx := H.reg r hr
  -- in a run of bytes given to this function, that is not hidden
  have given : ∀ {b0 : Nat} {l0 : RegionLen}, (b0, l0) ∈ ctx.contract.regions → ctx.contract.hiddenAt b0 = false → s0.reg b0 ≤ st.reg r → st.reg r + l.val st ≤ s0.reg b0 + l0.val s0 →
      ∀ k, k < l.val st → st.marks.mem (st.reg r + k) = false := fun {b0 l0} hm hnh h1 h2 k hk => by
    obtain ⟨_, r2⟩ := E.regionAt hm
    have ha : st.reg r + k = s0.reg b0 + (st.reg r - s0.reg b0 + k) := by omega
    rw [ha, M.stable _ (notFrame (by omega)) (E.region_notOut hm (by omega) (by omega))]
    exact E.quiet.2.2.1 b0 l0 hm hnh _ (by omega)
  split at h
  · next j hf =>
    obtain ⟨b0, l0, _, hget, er, el⟩ := findRun_spec hf
    rw [Nat.sub_zero] at hget
    simp only [hget, Bool.not_eq_true'] at h
    have hm := List.mem_of_getElem? hget
    obtain ⟨hb0, hl0⟩ := regions_lt hm
    rw [er, ev_var, H.entry b0 hb0] at hx
    rw [el, RegionLen.ev_row H.entry l0 hl0] at len
    exact given hm h (by omega) (by omega)
  · split at h
    · next j off slen hfs =>
      obtain ⟨b0, l0, hget, hoff, _, hp1, _, hp3⟩ := findRunSlice_spec hfs
      simp only [hget, Bool.not_eq_true'] at h
      have hm := List.mem_of_getElem? hget
      obtain ⟨hb0, hl0⟩ := regions_lt hm
      have p1 := plain_sound hp1 _ H.facts
      have p3 := plain_sound hp3 _ H.facts
      simp only [Row.holds, hoff, ev_sub, ev_add, ev_var, H.entry b0 hb0, RegionLen.ev_row H.entry l0 hl0, ← len] at p1 p3
      exact given hm h (by omega) (by omega)
    · split at h
      · next n =>
        rcases Bool.or_eq_true .. ▸ h with h | h
        · split at h
          · next cw sp hf _ => exact frameQuiet_marks E Mm H hr hf (Bool.and_eq_true .. ▸ h).2
          · cases h
        · split at h
          · next a o v q hcm => rw [h] at hcm; exact callerMutAt_marks E Mm H wf hr hcm
          · cases h
      · cases h

/-- An array given to a called function, as `callQuiet` has seen to it: where its contract does not say that it is hidden, it has no mark. -/
theorem callQuiet_arrays {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} (Mm : MemMarksOk ctx s0 ρ s.mem st.marks.mem) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {c : Contract} (h : callQuiet ctx s c = true) {x : String} {r n : Nat} (hr : r < ctx.nreg) (hx : x ∉ c.hidden) (hm : (x, r, n) ∈ c.fixeds ∨ (x, r, n) ∈ c.inouts) :
    ∀ k, k < n → st.marks.mem (st.reg r + k) = false := by
  simp only [callQuiet, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_, hfix⟩, hio⟩, _⟩, _⟩ := h
  have no : c.hidden.contains x = false := by
    cases hc : c.hidden.contains x with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) hx
  rcases hm with hm | hm
  · have g := List.all_eq_true.mp hfix (x, r, n) hm
    simp only [no, Bool.false_or] at g
    split at g
    · next o hf => exact frameQuiet_marks E Mm H hr hf g
    · cases g
  · have g := List.all_eq_true.mp hio (x, r, n) hm
    simp only [no, Bool.false_or] at g
    split at g
    · next a o v q hcm => rw [g] at hcm; exact callerMutAt_marks E Mm H wf hr hcm
    · split at g
      · next o hf => exact frameQuiet_marks E Mm H hr hf g
      · cases g

/-- A byte of a read-only region of `ctx.contract` keeps its value through `afterCall` and through the caller's execution. -/
theorem afterCall_region_byte {ctx : Ctx} {p q : Program} {s0 st : State} (E : Setting ctx p s0)
    {ρ : Nat → Int} {s : Sym} (H : Holds ctx s0 ρ s st) {c : Contract} {i : Instr}
    (hl : callLink i = c.link) (h8 : c.slot ≤ st.reg RSP)
    (hw : allowed (ctx.contract.perm s0).write (st.reg RSP - c.slot) c.slot = true)
    {b0 : Nat} {l0 : RegionLen} {k : Nat} (hm : (b0, l0) ∈ ctx.contract.regions) (hk : k < l0.val s0) :
    (afterCall p q i st).mem (s0.reg b0 + k) = s0.mem (s0.reg b0 + k) := by
  obtain ⟨_, r2⟩ := E.regionAt hm
  have hnf : ctx.contract.inFrame s0 (s0.reg b0 + k) = false := notFrame (by omega)
  have hno : ctx.contract.inOut s0 (s0.reg b0 + k) = false := E.region_notOut hm (by omega) (by omega)
  have hnot : s0.reg b0 + k < st.reg RSP - c.slot ∨ st.reg RSP ≤ s0.reg b0 + k := by
    by_cases h1 : s0.reg b0 + k < st.reg RSP - c.slot
    · exact Or.inl h1
    · by_cases h2 : st.reg RSP ≤ s0.reg b0 + k
      · exact Or.inr h2
      · exfalso
        have := allowed_at hw (s0.reg b0 + k) (by omega) (by omega)
        simp [Contract.perm, hnf, hno] at this
  rw [afterCall_mem hl h8 hnot, H.mem _ hnf hno]

/-- `e` is the state in which the function called under `c` starts, and `st` that of its caller just before: the
arguments are in their registers, what had no mark has none, the address to come back to has none, and the runs that the
caller was given to read are as they were at its own start. -/
structure Begins (ctx : Ctx) (s0 st : State) (c : Contract) (e : State) : Prop where
  arg : ∀ r ∈ c.argRegs, r < ctx.nreg ∧ e.reg r = st.reg r
  regq : ∀ r, st.marks.reg r = false → e.marks.reg r = false
  memq : ∀ a, st.marks.mem a = false → e.marks.mem a = false
  back : c.backQuiet e
  run : ∀ r l, (r, l) ∈ ctx.contract.regions → ∀ k, k < l.val s0 → e.mem (s0.reg r + k) = s0.mem (s0.reg r + k)

theorem Begins.call {ctx : Ctx} {p q : Program} {s0 st : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} (H : Holds ctx s0 ρ s st)
    {c : Contract} {i : Instr} (F : Fits ctx st i c) (h8 : c.slot ≤ st.reg RSP)
    (hw : allowed (ctx.contract.perm s0).write (st.reg RSP - c.slot) c.slot = true) : Begins ctx s0 st c (afterCall p q i st) where
  arg _ hr := ⟨(F.arg hr).1, afterCall_reg F.link (F.arg hr).2⟩
  regq _ h := afterCall_marks_reg h
  memq _ h := afterCall_marks_mem_clean h
  back := by
    -- the call has written it (x86-64) or put it in a register (AArch64)
    unfold Contract.backQuiet
    cases hlink : c.link with
    | none =>
      obtain ⟨ha, hs⟩ := Contract.link_none hlink
      rw [ite_eq_right (by rw [ha]; decide)]
      intro k hk
      rw [afterCall_marks_mem F.link, afterCall_rsp F.link, hs]
      unfold markBytes
      rw [ite_eq_left ⟨by omega, by omega⟩]
    | some l =>
      obtain ⟨ha, rfl, _⟩ := Contract.link_some hlink
      rw [ite_eq_left ha, afterCall_link (F.link.trans hlink)]
      show (if LINK = LINK then false else st.marks.reg LINK) = false
      rw [ite_eq_left rfl]
  run _ _ hm _ hk := afterCall_region_byte E H F.link h8 hw hm hk

theorem Begins.val {ctx : Ctx} {s0 st e : State} {c : Contract} (B : Begins ctx s0 st c e) {l : RegionLen} (hl : ∀ lr, l = .reg lr → lr ∈ c.argRegs) : l.val e = l.val st := by
  cases l with
  | reg lr => exact (B.arg lr (hl lr rfl)).2
  | const _ => rfl

/-- What a contract asks of the marks at the start of its function is so where the caller's state passed `callQuiet`. -/
theorem Begins.quietAt {ctx : Ctx} {p : Program} {s0 st e : State} {c : Contract} (B : Begins ctx s0 st c e) (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym}
    (M : MarksOk ctx s0 s.q st) (Mm : MemMarksOk ctx s0 ρ s.mem st.marks.mem) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hq : callQuiet ctx s c = true) : c.quietAt e := by
  have arrays := fun {x : String} {r n : Nat} => callQuiet_arrays E Mm H wf hq (x := x) (r := r) (n := n)
  simp only [callQuiet, Bool.and_eq_true] at hq
  obtain ⟨⟨⟨⟨hregs, _⟩, _⟩, hrun⟩, _⟩ := hq
  have there : ∀ {r k : Nat}, r ∈ c.argRegs → st.marks.mem (st.reg r + k) = false → e.marks.mem (e.reg r + k) = false := fun hr h => by
    rw [(B.arg _ hr).2]; exact B.memq _ h
  refine ⟨fun r hr => B.regq r (M.reg r (List.contains_iff_mem.mp (List.all_eq_true.mp hregs r hr))), B.back, fun r l hm hnh k hk => ?_, fun x r n hm hnot k hk => ?_, fun x r n hm hnot k hk => ?_⟩
  · have hfound := List.all_eq_true.mp hrun (r, l) hm
    simp only [hnh, Bool.false_or] at hfound
    obtain ⟨ra, la⟩ := regions_args hm
    exact there ra ((runClean_sound E M Mm H wf hfound (B.arg r ra).1 fun lr e => (B.arg lr (la lr e)).1).2.2 k (B.val la ▸ hk))
  · have ra := fixedsIn_mem c.args c.argRegs x r n hm
    exact there ra (arrays (B.arg r ra).1 hnot (Or.inl hm) k hk)
  · have ra := inoutsIn_mem c.args c.argRegs x r n hm
    exact there ra (arrays (B.arg r ra).1 hnot (Or.inr hm) k hk)

/-- A call the verifier has let through, of the marks: the stack pointer is not marked; what the called
function's contract asks about marks is so in the state it starts in; and in the state the caller goes on
in, what the verifier has as not marked after the call is not marked. -/
theorem callQuiet_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (M : MarksOk ctx s0 s.q st) (Mm : MemMarksOk ctx s0 ρ s.mem st.marks.mem) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {c : Contract} (hq : callQuiet ctx s c = true)
    (q : Program) (i : Instr) (F : Fits ctx st i c)
    (h8 : c.slot ≤ st.reg RSP) (hw : allowed (ctx.contract.perm s0).write (st.reg RSP - c.slot) c.slot = true)
    (hwrite : ∀ a, (c.perm (afterCall p q i st)).write a = true → (ctx.contract.perm s0).write a = true) :
    st.marks.reg RSP = false ∧ c.quietAt (afterCall p q i st) ∧
    ∀ cleanRet s2, (cleanRet = true → c.givesNumber = true) →
      (s2.marks.reg RSP = false ∧ (cleanRet = true → s2.marks.reg c.retReg = false) ∧
       ∀ a, c.inFrame (afterCall p q i st) a = false → c.inOut (afterCall p q i st) a = false → s2.marks.mem a = (afterCall p q i st).marks.mem a) →
      MarksOk ctx s0 (afterCallQ cleanRet c s) (backFrom c.keeps st s2) := by
  have B : Begins ctx s0 st c (afterCall p q i st) := .call E H F h8 hw
  have Q := B.quietAt E M Mm H wf hq
  simp only [callQuiet, Bool.and_eq_true] at hq
  obtain ⟨⟨⟨⟨hregs, _⟩, _⟩, _⟩, _⟩ := hq
  have regs : ∀ r ∈ c.cleanAtEntry, st.marks.reg r = false := fun r hr =>
    M.reg r (List.contains_iff_mem.mp (List.all_eq_true.mp hregs r hr))
  have notw : ∀ a, ctx.contract.inFrame s0 a = false → ctx.contract.inOut s0 a = false →
      ¬ (st.reg RSP - c.slot ≤ a ∧ a < st.reg RSP - c.slot + c.slot) := fun a hf ho hin => by
    have := allowed_at hw a hin.1 hin.2
    simp [Contract.perm, hf, ho] at this
  have hmarks := afterCall_marks_mem (p := p) (q := q) (st := st) F.link
  refine ⟨regs RSP (List.mem_cons_self ..), Q, ?_⟩
  · intro cleanRet s2 hgn ⟨qsp, qret, qs⟩
    refine ⟨fun r hr => ?_, (fun x => by cases x), (fun x => by cases x), fun a hf ho => ?_, fun _ m => nomatch m⟩
    · show (if c.keeps.contains r then st.marks.reg r else s2.marks.reg r) = false
      rcases List.mem_append.mp hr with h1 | h2
      · -- the stack pointer, and the number returned where `cleanRet` holds
        cases hg : cleanRet with
        | false =>
          simp only [hg, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h1
          subst h1
          rw [ite_eq_right (by rw [rsp_not_kept]; decide)]; exact qsp
        | true =>
          simp only [hg, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with h1 | h1
          · subst h1; rw [ite_eq_right (by rw [retReg_not_kept (hgn hg)]; decide)]; exact qret hg
          · subst h1; rw [ite_eq_right (by rw [rsp_not_kept]; decide)]; exact qsp
      · rw [ite_eq_left (List.mem_filter.mp h2).2]; exact M.reg r (List.mem_filter.mp h2).1
    · show s2.marks.mem a = s0.marks.mem a
      have hn : (c.perm (afterCall p q i st)).write a = false := by
        cases hx : (c.perm (afterCall p q i st)).write a with
        | false => rfl
        | true =>
          have := hwrite a hx
          simp [Contract.perm, hf, ho] at this
      simp only [Contract.perm, Bool.or_eq_false_iff] at hn
      rw [qs a hn.1 hn.2, hmarks]
      unfold markBytes
      rw [ite_eq_right (notw a hf ho)]
      exact M.stable a hf ho

end Ode
