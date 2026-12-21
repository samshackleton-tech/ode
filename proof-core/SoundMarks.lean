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

/-- The cells of the frame the verifier has as not marked are in the frame, and none of their bytes is
marked. -/
def CellsOk (ctx : Ctx) (s0 : State) (fq : List Int) (m : Nat → Bool) : Prop :=
  ∀ c ∈ fq, -(ctx.contract.stack : Int) ≤ c ∧ c + 8 ≤ 0 ∧ ∀ k, k < 8 → m (((s0.reg RSP : Int) + c).toNat + k) = false

theorem CellsOk.nil {ctx : Ctx} {s0 : State} {m : Nat → Bool} : CellsOk ctx s0 [] m := fun _ h => by cases h

/-- The byte intervals `(off, len, elemBytes)` of the frame the verifier has as not marked lie in the frame,
and none of their `len * elemBytes` bytes is marked. -/
def FrunsOk (ctx : Ctx) (s0 : State) (frq : List (Int × Nat × Nat)) (m : Nat → Bool) : Prop :=
  ∀ r ∈ frq, -(ctx.contract.stack : Int) ≤ r.1 ∧ r.1 + ((r.2.1 * r.2.2 : Nat) : Int) ≤ 0 ∧
    ∀ k, k < r.2.1 * r.2.2 → m (((s0.reg RSP : Int) + r.1).toNat + k) = false

theorem FrunsOk.nil {ctx : Ctx} {s0 : State} {m : Nat → Bool} : FrunsOk ctx s0 [] m := fun _ h => by cases h

/-- What the verifier knows of the marks is so of the machine's state: each register it has as not marked
is not marked; a flag it has as not marked is not marked; each cell of the frame it has as not marked is
not marked; each clean frame byte interval has no marked bytes; every byte of memory outside the frame and
the runs given to write is marked as it was at entry; and of each register whose lowest byte it has as not
marked, the register is not marked or its lowest byte is not. -/
structure MarksOk (ctx : Ctx) (s0 : State) (q : SMarks) (st : State) : Prop where
  reg : ∀ r ∈ q.regq, st.marks.reg r = false
  zf : q.zq = true → st.marks.zf = false
  cf : q.cq = true → st.marks.cf = false
  stable : ∀ a, ctx.contract.inFrame s0 a = false → ctx.contract.inOut s0 a = false → st.marks.mem a = s0.marks.mem a
  frame : CellsOk ctx s0 q.fq st.marks.mem
  fruns : FrunsOk ctx s0 q.frq st.marks.mem
  low : ∀ r ∈ q.lowq, (st.marks.reg r && st.marks.low r) = false

theorem MarksOk.fields {ctx : Ctx} {s0 : State} {q : SMarks} {st st' : State} (M : MarksOk ctx s0 q st)
    (h : st'.marks = st.marks) : MarksOk ctx s0 q st' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h]
  · exact M.reg
  · exact M.zf
  · exact M.cf
  · exact M.stable
  · exact M.frame
  · exact M.fruns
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

/-- An address the verifier places in the frame, so many bytes from where the stack pointer was at entry:
the machine works out that address. -/
theorem frameAddr {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {bind : Bind} {a b : Expr} {x y : Row} {c : Int}
    (hx : plainRow ctx bind s a = some x) (hy : plainRow ctx bind s b = some y)
    (hl : locate ctx (Lin.add (signed x) (signed y)) = some (.frame c)) :
    ∃ ad, addrOf bind st [a, b] = some ad ∧
      (-(ctx.contract.stack : Int) ≤ c → c ≤ 0 → ad = ((s0.reg RSP : Int) + c).toNat) := by
  obtain ⟨va, ea, xa, la, ba⟩ := plainRow_value E H wf hx
  obtain ⟨vb, eb, xb, lb, bb⟩ := plainRow_value E H wf hy
  have hA : ev ρ (Lin.add (signed x) (signed y)) = ev ρ (signed x) + ev ρ (signed y) := ev_add _ _ _
  have sx := signed_ev ρ x
  have sy := signed_ev ρ y
  have hc := ev_isConst (ρ := ρ) (locate_frame hl)
  rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at hc
  have hs := E.stack
  have ha := E.above
  refine ⟨(va + (vb + 0)) % M64, by simp only [addrOf, values, ea, eb, Option.map, sumList], fun h1 h2 => ?_⟩
  unfold M64 at *
  omega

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

theorem mutCleanAt_sound {ctx : Ctx} {s0 : State} {facts : List Row} {ρ : Nat → Int} {bc : Bool}
    (hf : ∀ f ∈ facts, f.holds ρ) :
    ∀ {mv : SVal} {idx : Row}, mv.valid ctx s0 ρ → 0 ≤ ev ρ idx →
      mutCleanAt bc facts mv idx = true → mutValClean bc ρ mv (ev ρ idx).toNat = true
  | .inRun _, _, _, _, h => by
    simp only [mutCleanAt, mutValClean] at h ⊢
    exact h
  | .mutCall _ _ _, _, _, _, h => by
    simp only [mutCleanAt, mutValClean] at h ⊢
    exact h
  | .put base p v c, idx, hval, h0, h => by
    obtain ⟨hb, hp⟩ := hval
    cases hml : mutValLen ctx base with
    | none => simp [hml] at hp
    | some n =>
      rw [hml] at hp
      obtain ⟨hp0, _, _, _⟩ := hp
      simp only [mutCleanAt] at h
      by_cases heq : (plain facts (Lin.sub p idx) && plain facts (Lin.sub idx p)) = true
      · simp only [heq, ↓reduceIte] at h
        simp only [Bool.and_eq_true] at heq
        have p1 := plain_sound heq.1 ρ hf
        have p2 := plain_sound heq.2 ρ hf
        simp only [Row.holds, ev_sub] at p1 p2
        have hpe : (ev ρ p).toNat = (ev ρ idx).toNat := by omega
        simp only [mutValClean, hpe, beq_self_eq_true, ↓reduceIte, h]
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hne : (plain facts (Lin.sub p (Lin.add idx (Lin.const 1))) ||
                        plain facts (Lin.sub idx (Lin.add p (Lin.const 1)))) = true
        · simp only [hne, ↓reduceIte] at h
          have hneq : ev ρ p ≠ ev ρ idx := by
            rcases Bool.or_eq_true_iff.mp hne with h1 | h2
            · have p1 := plain_sound h1 ρ hf; simp only [Row.holds, ev_sub, ev_add, ev_const] at p1; omega
            · have p2 := plain_sound h2 ρ hf; simp only [Row.holds, ev_sub, ev_add, ev_const] at p2; omega
          have hne_nat : ((ev ρ p).toNat == (ev ρ idx).toNat) = false := by
            simp only [beq_eq_false_iff_ne]; omega
          simp only [mutValClean, hne_nat, Bool.false_eq_true, ↓reduceIte]
          exact mutCleanAt_sound hf hb h0 h
        · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
  | .lin _, _, _, _, h | .region _, _, _, _, h | .slice _ _ _, _, _, _, h
  | .bool _, _, _, _, h | .seq _ _ _ _, _, _, _, h => by simp [mutCleanAt] at h

theorem mutCleanSpan_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {facts : List Row}
    {m : Nat → Bool} {base n : Nat} {mv : SVal} {bc : Bool}
    (hf : ∀ f ∈ facts, f.holds ρ) (hval : mv.valid ctx s0 ρ)
    (hm : ∀ k, k < n → mutValClean bc ρ mv k = true → m (base + k) = false) :
    ∀ (sz : Nat) {o : Row}, 0 ≤ ev ρ o → ev ρ o + (sz : Int) ≤ n →
      mutCleanSpan bc facts mv o sz = true →
      anyMarked m (base + (ev ρ o).toNat) sz = false
  | 0, _, _, _, _ => rfl
  | sz + 1, o, h0, hhi, hs => by
    simp only [mutCleanSpan, Bool.and_eq_true] at hs
    have hcur : m (base + (ev ρ o).toNat) = false :=
      hm (ev ρ o).toNat (by omega) (mutCleanAt_sound hf hval h0 hs.1)
    have hrest := mutCleanSpan_sound hf hval hm sz (o := Lin.add o (Lin.const 1))
      (by simp only [ev_add, ev_const]; omega) (by simp only [ev_add, ev_const]; omega) hs.2
    simp only [ev_add, ev_const] at hrest
    have hidx : base + (ev ρ o + 1).toNat = base + (ev ρ o).toNat + 1 := by omega
    rw [hidx] at hrest
    simp only [anyMarked, hcur, hrest, Bool.false_or]

theorem MutsMarksOk.entry {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} :
    MutsMarksOk ctx s0 ρ (initMuts ctx) s0.marks.mem := by
  intro k mv bc hm
  unfold initMuts at hm
  obtain ⟨w', _, hfm⟩ := List.mem_filterMap.mp hm
  split at hfm
  next hmr =>
    cases ho : ctx.contract.outs[w']? with
    | none => simp [ho] at hfm
    | some rn =>
      rcases rn with ⟨nm, r, n⟩
      simp only [ho, Option.some.injEq, Prod.mk.injEq] at hfm
      obtain ⟨rfl, rfl, rfl⟩ := hfm
      unfold mutRun at hmr
      simp only [ho, Bool.and_eq_true] at hmr
      have hin : (nm, r, n) ∈ ctx.contract.inouts := List.contains_iff_mem.mp hmr.1.1.1.1
      refine ⟨s0.reg r, n, ⟨by unfold mutRun; simp only [ho, Bool.and_eq_true]; exact hmr, nm, r, ho, rfl⟩, fun j hj hc => ?_⟩
      simp only [mutValClean, Bool.not_eq_true'] at hc
      have hnot : nm ∉ ctx.contract.hidden := fun hm => by rw [List.contains_iff_mem.mpr hm] at hc; cases hc
      exact E.quiet.2.2.2.2 nm r n hin hnot j hj
  next => cases hfm

theorem publicLoad_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ ρ1 : Nat → Int}
    {s s1 : Sym} {st st1 : State} (M : MarksOk ctx s0 s.q st) (Mm : MutsMarksOk ctx s0 ρ s.muts st.marks.mem)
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
      have frq_sound :
          ((size == 1 || size == 2 || size == 4 || size == 8) &&
            s.q.frq.any fun (o, len, eb) =>
              plain s1.facts (Lin.sub (Lin.sub (Lin.add (signed x) (signed y)) (Lin.var RSP)) (Lin.const o)) &&
              plain s1.facts (Lin.sub (Lin.const (o + ((len * eb : Nat) : Int) - (size : Int))) (Lin.sub (Lin.add (signed x) (signed y)) (Lin.var RSP)))) = true →
          anyMarked st.marks.mem ((va + (vb + 0)) % M64) size = false := by
        intro hfrq
        simp only [Bool.and_eq_true, List.any_eq_true] at hfrq
        obtain ⟨_, ⟨o, len, eb⟩, hmem, hp1, hp2⟩ := hfrq
        obtain ⟨o1, o2, o3⟩ := M.fruns (o, len, eb) hmem
        have p1 := plain_sound hp1 _ C.holds.facts
        have p2 := plain_sound hp2 _ C.holds.facts
        simp only [Row.holds, ev_sub, ev_const, ev_var, C.holds.entry RSP ctx.rsp_lt] at p1 p2
        have hA1 : ev ρ1 (Lin.add (signed x) (signed y)) = ev ρ (signed x) + ev ρ (signed y) := by
          rw [← ev_agree hb C.agree, hA]
        rw [hA1] at p1 p2
        have hs := E.stack
        have habove := E.above
        have ho2 : o + ((len * eb : Nat) : Int) ≤ 0 := o2
        have had : (((va + (vb + 0)) % M64 : Nat) : Int) = ev ρ (signed x) + ev ρ (signed y) := by
          unfold M64 at *; omega
        refine anyMarked_none _ _ fun z z1 z2 => ?_
        have hk : z - ((s0.reg RSP : Int) + o).toNat < len * eb := by omega
        have hz : ((s0.reg RSP : Int) + o).toNat + (z - ((s0.reg RSP : Int) + o).toNat) = z := by omega
        rw [← hz]; exact o3 _ hk
      refine ⟨(va + (vb + 0)) % M64, by simp only [addrOf, values, ea, eb, Option.map, sumList], ?_⟩
      cases hl : locate ctx (Lin.add (signed x) (signed y)) with
      | some w =>
        cases w with
        | frame c =>
          simp only [hl, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with (⟨hsize, hin⟩ | hfrq) | ⟨hsz, hmutf⟩
          · subst hsize
            obtain ⟨c1, c2, c3⟩ := M.frame c (List.contains_iff_mem.mp hin)
            obtain ⟨ad, e1, e2⟩ := frameAddr E H wf hx hy hl
            have e0 : addrOf bind st [a, b] = some ((va + (vb + 0)) % M64) := by simp only [addrOf, values, ea, eb, Option.map, sumList]
            rw [e0] at e1
            injection e1 with e1
            rw [e1, e2 c1 (by omega)]
            exact anyMarked_none _ _ fun x x1 x2 => by
              have := c3 (x - ((s0.reg RSP : Int) + c).toNat) (by omega)
              rw [show ((s0.reg RSP : Int) + c).toNat + (x - ((s0.reg RSP : Int) + c).toNat) = x by omega] at this
              exact this
          · exact frq_sound (by simpa [Bool.and_eq_true] using hfrq)
          · obtain ⟨⟨k, mv, bc⟩, hmem, hpred⟩ := List.any_eq_true.mp hmutf
            cases k with
            | out _ => simp at hpred
            | frame cw n =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
              obtain ⟨⟨hcw_lo, hcw_hi⟩, hspan⟩ := hpred
              obtain ⟨base1, n1, _, hloc1, _, hval, _, _, _⟩ := H.muts (.frame cw n) mv bc hmem
              obtain ⟨base2, n2, hloc2, hmk⟩ := (Mm.agree wf.muts C.agree) (.frame cw n) mv bc hmem
              obtain ⟨hn2, _, hcw1, hcw2, hbase2⟩ := hloc2
              rw [hn2] at hmk hcw2; rw [hbase2] at hmk
              obtain ⟨ad, e1, e2⟩ := frameAddr E H wf hx hy hl
              have e0 : addrOf bind st [a, b] = some ((va + (vb + 0)) % M64) := by simp only [addrOf, values, ea, eb, Option.map, sumList]
              rw [e0] at e1; injection e1 with e1
              have hle := Contract.stack_le_stackAt ctx.contract s0
              have hs := E.stack
              have hpos : 0 < size := by
                rcases hsz with ((rfl | rfl) | rfl) | rfl <;> decide
              have had : (va + (vb + 0)) % M64 = ((s0.reg RSP : Int) + cw).toNat + (ev ρ1 (Lin.const (c - cw))).toNat := by
                rw [e1, e2 (by omega) (by omega), ev_const]; omega
              rw [had]
              exact mutCleanSpan_sound C.holds.facts ((SVal.valid_agree (wf.muts (.frame cw n) mv bc hmem) C.agree).mp hval) hmk size
                (by rw [ev_const]; omega) (by rw [ev_const]; omega) hspan
        | out w o =>
          obtain ⟨nm, base, n, hw, ho⟩ := locate_out hl
          simp only [hl] at h
          split at h
          next hcond =>
            cases hlk : s.muts.lookup (.out w) with
            | none => simp [hlk] at h
            | some pmb =>
              rcases pmb with ⟨mv, bc⟩
              simp only [hlk, hw, Bool.and_eq_true] at h
              obtain ⟨⟨hp1, hp2⟩, hspan⟩ := h
              have hmem := lookup_mem hlk
              obtain ⟨base', n', _, hloc', _, hval, _, _, _⟩ := H.muts (.out w) mv bc hmem
              obtain ⟨_, nm', r', hw', rfl⟩ := hloc'
              rw [hw] at hw'; injection hw' with hw'; injection hw' with hnm' hw'; injection hw' with hb' hn'; subst hnm' hb' hn'
              obtain ⟨base2, n2, hloc2, hmk⟩ := (Mm.agree wf.muts C.agree) (.out w) mv bc hmem
              obtain ⟨_, nm2, r2, hw2, rfl⟩ := hloc2
              rw [hw] at hw2; injection hw2 with hw2; injection hw2 with hnm2 hw2; injection hw2 with hb2 hn2; subst hnm2 hb2 hn2
              have p1 := plain_sound hp1 _ C.holds.facts
              have p2 := plain_sound hp2 _ C.holds.facts
              simp only [Row.holds, ev_sub, ev_const] at p1 p2
              have hhm := List.mem_of_getElem? hw
              have hbase := outs_lt hhm
              have hfit := (E.out hhm).1
              have hpos : 0 < size := by
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
                rcases hcond.2 with ((rfl | rfl) | rfl) | rfl <;> decide
              have eo : ev ρ1 o = ev ρ (Lin.add (signed x) (signed y)) - s0.reg base := by
                rw [ho, ev_sub, ev_var, C.holds.entry base hbase, ← ev_agree hb C.agree]
              have had : (va + (vb + 0)) % M64 = s0.reg base + (ev ρ1 o).toNat := by unfold M64 at *; omega
              rw [had]
              exact mutCleanSpan_sound C.holds.facts ((SVal.valid_agree (wf.muts (.out w) mv bc hmem) C.agree).mp hval) hmk size p1 (by omega) hspan
          next => simp at h
        | data c =>
          -- the file's data: its marks are as at entry, and at entry none of its bytes is marked
          simp only [hl, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨h0, h1⟩ := h
          have hmod : (((va + (vb + 0)) % M64 : Nat) : Int) % 2 ^ 64 = ev ρ (Lin.add (signed x) (signed y)) % 2 ^ 64 := by
            rw [hA]; unfold M64 at la lb ⊢; omega
          obtain ⟨hd, hadr⟩ := dataAddr E H hl h0 h1 (Nat.mod_lt _ (by decide)) hmod
          rw [hadr]
          exact anyMarked_none _ _ fun a a1 a2 => by
            rw [M.stable a (E.data_notFrame hd (by omega) (by omega)) (E.data_notOut hd (by omega) (by omega))]
            have := E.data_quiet hd (k := a - ctx.own s0) (by omega)
            rw [show ctx.own s0 + (a - ctx.own s0) = a by omega] at this
            exact this
        | region r o =>
          obtain ⟨base, len, hreg, ho⟩ := locate_region hl
          simp only [hl, hreg, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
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
      | none =>
        simp only [hl, Bool.or_eq_true] at h
        rcases h with hfrq | h
        · exact frq_sound hfrq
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
      {s s1 : Sym} {st st1 : State} (M : MarksOk ctx s0 s.q st) (Mm : MutsMarksOk ctx s0 ρ s.muts st.marks.mem)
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
      {s s1 : Sym} {st st1 : State} (M : MarksOk ctx s0 s.q st) (Mm : MutsMarksOk ctx s0 ρ s.muts st.marks.mem)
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

theorem MutMarkEffect.marksAfter {ctx : Ctx} {s0 : State} {bind : Bind} {base u : Nat} {stmt : Stmt}
    {ρ ρ' : Nat → Int} {s s' : Sym} {st st1 : State}
    (wf : WF ctx s) (C : Carried ctx s0 ρ s ρ' s' st1) (M : MarksOk ctx s0 s.q st)
    (Mm : MutsMarksOk ctx s0 ρ s.muts st.marks.mem)
    (hx : execStmt (ctx.contract.perm ctx.pieces s0) bind base u st stmt = some st1)
    (heff : MutMarkEffect ctx s0 (ctx.contract.perm ctx.pieces s0) bind stmt (storeValClean bind s stmt) ρ s st ρ' s') :
    MutsMarksOk ctx s0 ρ' s'.muts (Ode.marksAfter bind st stmt).mem := by
  rcases heff with ⟨hsub, hdisj⟩ | ⟨f, args, v, vs, sz, rfl, hsz, hvs, hstep⟩
  · have Mm' : MutsMarksOk ctx s0 ρ' s'.muts st.marks.mem := (Mm.agree wf.muts C.agree).sub hsub
    unfold Ode.marksAfter
    cases hp : stmtParts stmt with
    | none => exact Mm'
    | some pv =>
      rcases pv with ⟨place, v⟩
      cases place with
      | name n =>
        dsimp only
        cases stmt with
        | set _ _ =>
          dsimp only
          by_cases h1 : (n == "zf") = true
          · rw [if_pos h1]; exact Mm'
          · rw [if_neg h1]
            by_cases h2 : (n == "cf") = true
            · rw [if_pos h2]; exact Mm'
            · rw [if_neg h2]; cases regOf bind n <;> exact Mm'
        | _ => exact Mm'
      | number _ | lane _ _ => exact Mm'
      | call f args =>
        dsimp only
        obtain ⟨w, vs, hw, hvs, had⟩ := store_values hx hp
        simp only [hw, had]
        exact Mm'.disjointStore (fun k' mv bc base' n' mm hloc' => hdisj f args v vs w hp hw hvs k' mv bc base' n' mm hloc')
  · have had : addrOf bind st args = some (sumList vs % M64) := by
      simp only [addrOf, values_all args hvs, Option.map]
    have hmem : (Ode.marksAfter bind st (.set (.call f args) v)).mem =
        markBytes st.marks.mem (sumList vs % M64) sz (exprMark bind st v) := by
      simp only [Ode.marksAfter, stmtParts, placeWidth, hsz, had]
    rw [hmem]
    exact hstep st.marks.mem (exprMark bind st v) (storeValClean_sound M) Mm

/-- A statement that ran, touching only what the contract lets the function touch: outside the frame and
the runs given to write every byte of memory is marked as it was. -/
theorem marksAfter_stable {ctx : Ctx} {s0 : State} {bind : Bind} {base u : Nat} {st st1 : State} {stmt : Stmt}
    (h : execStmt (ctx.contract.perm ctx.pieces s0) bind base u st stmt = some st1) (a : Nat)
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

/-- Soundness of `storeTarget`: an in-frame target gives exact stack offset `c` in bounds;
an output-run target gives an address disjoint from the entire stack frame. -/
theorem storeTarget_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ ρ1 : Nat → Int} {s s1 : Sym} {st st1 : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (C : Carried ctx s0 ρ s ρ1 s1 st1) {bind : Bind} {args : List Expr} {size : Nat}
    (hpos : 0 < size) :
    (∀ c, storeTarget ctx bind s s1 size args = some (some c) →
      -(ctx.contract.stack : Int) ≤ c ∧ c + size ≤ 0 ∧
      ∃ ad, addrOf bind st args = some ad ∧ ad = ((s0.reg RSP : Int) + c).toNat) ∧
    (storeTarget ctx bind s s1 size args = some none →
      ∃ ad, addrOf bind st args = some ad ∧
      (ad + size ≤ s0.reg RSP - ctx.contract.stack ∨ s0.reg RSP ≤ ad)) := by
  constructor
  · intro c ht
    unfold storeTarget at ht
    match args with
    | [] | [_] | _ :: _ :: _ :: _ => cases ht
    | [a, b0] =>
      simp only at ht
      cases hx : plainRow ctx bind s a with
      | none => simp [hx] at ht
      | some x =>
        cases hy : plainRow ctx bind s b0 with
        | none => simp [hx, hy] at ht
        | some y =>
          simp only [hx, hy] at ht
          cases hl : locate ctx (Lin.add (signed x) (signed y)) with
          | none => simp [hl] at ht
          | some w =>
            cases w with
            | region _ _ | data _ => simp [hl] at ht
            | out w o =>
              simp only [hl] at ht
              cases hw : ctx.contract.outs[w]? with
              | none => simp [hw] at ht
              | some e =>
                rcases e with ⟨_, _, n⟩
                simp only [hw] at ht
                by_cases hcond : ((match Lin.isConst o with
                  | some c => decide (0 ≤ c) && decide (c + size ≤ n)
                  | none => false) ||
                  (s1.wrote.any (fun e => e.1 == w && Lin.same e.2.1 o) &&
                   s1.wrote.any (fun e => e.1 == w && Lin.same e.2.1 (Lin.add o (Lin.const ((size : Int) - 1))))) ||
                  (mutRun ctx w && plain s1.facts o &&
                   plain s1.facts (Lin.sub (Lin.const ((n : Int) - (size : Int))) o))) = true
                · simp [hcond] at ht
                · simp [hcond] at ht
            | frame c0 =>
              simp only [hl] at ht
              split at ht
              next hb =>
                injection ht with ht; injection ht with ht; subst ht
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
                obtain ⟨ad, e1, e2⟩ := frameAddr E H wf hx hy hl
                exact ⟨hb.1, hb.2, ad, e1, e2 hb.1 (by omega)⟩
              next => cases ht
  · intro ht
    unfold storeTarget at ht
    match args with
    | [] | [_] | _ :: _ :: _ :: _ => cases ht
    | [a, b0] =>
      simp only at ht
      cases hx : plainRow ctx bind s a with
      | none => simp [hx] at ht
      | some x =>
        cases hy : plainRow ctx bind s b0 with
        | none => simp [hx, hy] at ht
        | some y =>
          simp only [hx, hy] at ht
          cases hl : locate ctx (Lin.add (signed x) (signed y)) with
          | none => simp [hl] at ht
          | some w =>
            cases w with
            | region _ _ | data _ => simp [hl] at ht
            | frame _ => simp only [hl] at ht; split at ht <;> cases ht
            | out w o =>
              simp only [hl] at ht
              obtain ⟨name, base, n, hw, ho⟩ := locate_out hl
              simp only [hw] at ht
              by_cases hok : ((match Lin.isConst o with
                | some c => decide (0 ≤ c) && decide (c + size ≤ n)
                | none => false) ||
                (s1.wrote.any (fun e => e.1 == w && Lin.same e.2.1 o) &&
                 s1.wrote.any (fun e => e.1 == w && Lin.same e.2.1 (Lin.add o (Lin.const ((size : Int) - 1))))) ||
                (mutRun ctx w && plain s1.facts o &&
                 plain s1.facts (Lin.sub (Lin.const ((n : Int) - (size : Int))) o))) = true
              · obtain ⟨va, ea, xa, la, ba⟩ := plainRow_value E H wf hx
                obtain ⟨vb, eb, xb, lb, bb⟩ := plainRow_value E H wf hy
                have sx := signed_ev ρ x
                have sy := signed_ev ρ y
                have hm := List.mem_of_getElem? hw
                have hbase : ρ base = s0.reg base := H.entry base (outs_lt hm)
                have hfit := (E.out hm).1
                have hfr := (E.out hm).2
                have hbo : bounded s.nvars o := by
                  have bs : ∀ r, bounded s.nvars r → bounded s.nvars (signed r) := fun r hr => by
                    unfold signed; split; split; exact bounded_const _ _; exact hr; exact hr
                  rw [ho]
                  exact bounded_sub (bounded_add (bs x ba) (bs y bb))
                    (bounded_var (Nat.lt_of_lt_of_le (outs_lt hm) (Nat.le_trans (Nat.le_succ _) wf.base)))
                have hbounds : 0 ≤ ev ρ o ∧ ev ρ o + (size : Int) ≤ n := by
                  rcases Bool.or_eq_true _ _ |>.mp hok with hcw | hmut
                  · rcases Bool.or_eq_true _ _ |>.mp hcw with hconst | hwrote
                    · cases hc : Lin.isConst o with
                      | none => simp [hc] at hconst
                      | some c =>
                        simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at hconst
                        have hcv := ev_isConst (ρ := ρ) hc
                        omega
                    · simp only [Bool.and_eq_true, List.any_eq_true] at hwrote
                      obtain ⟨⟨⟨w1, o1, x1⟩, hmem1, hweq1⟩, ⟨⟨w2, o2, x2⟩, hmem2, hweq2⟩⟩ := hwrote
                      simp only [Bool.and_eq_true, beq_iff_eq, Lin.same_iff] at hweq1 hweq2
                      obtain ⟨hw1, ho1⟩ := hweq1
                      obtain ⟨hw2, ho2⟩ := hweq2
                      obtain ⟨_, _, _, hw1', hlo1, _, _⟩ := C.holds.wrote w1 o1 x1 hmem1
                      obtain ⟨_, _, _, hw2', _, hhi2, _⟩ := C.holds.wrote w2 o2 x2 hmem2
                      rw [hw1, hw] at hw1'; injection hw1' with hw1'; injection hw1' with _ hw1'; injection hw1' with _ rfl
                      rw [hw2, hw] at hw2'; injection hw2' with hw2'; injection hw2' with _ hw2'; injection hw2' with _ rfl
                      have hev1 : ev ρ1 o1 = ev ρ o := by rw [ho1]; exact (ev_agree hbo C.agree).symm
                      have hev2 : ev ρ1 o2 = ev ρ o + ((size : Int) - 1) := by
                        rw [ho2, ev_add, ev_const]; have := (ev_agree hbo C.agree).symm; omega
                      omega
                  · simp only [Bool.and_eq_true] at hmut
                    have p1 := plain_sound hmut.1.2 ρ1 C.holds.facts
                    have p2 := plain_sound hmut.2 ρ1 C.holds.facts
                    simp only [Row.holds, ev_sub, ev_const] at p1 p2
                    have hevo : ev ρ1 o = ev ρ o := (ev_agree hbo C.agree).symm
                    omega
                obtain ⟨hlo, hhi⟩ := hbounds
                have hov : ev ρ o = ev ρ (signed x) + ev ρ (signed y) - (s0.reg base : Int) := by
                  rw [ho, ev_sub, ev_add, ev_var, hbase]
                have hs := E.stack
                have had : (va + (vb + 0)) % M64 = s0.reg base + (ev ρ o).toNat := by unfold M64 at *; omega
                have e1 : addrOf bind st [a, b0] = some ((va + (vb + 0)) % M64) := by
                  simp only [addrOf, values, ea, eb, Option.map, sumList]
                exact ⟨_, e1, by omega⟩
              · have h' : (if ((match Lin.isConst o with
                  | some c => decide (0 ≤ c) && decide (c + size ≤ n)
                  | none => false) ||
                  (s1.wrote.any (fun e => e.1 == w && Lin.same e.2.1 o) &&
                   s1.wrote.any (fun e => e.1 == w && Lin.same e.2.1 (Lin.add o (Lin.const ((size : Int) - 1))))) ||
                  (mutRun ctx w && plain s1.facts o &&
                   plain s1.facts (Lin.sub (Lin.const ((n : Int) - (size : Int))) o))) = true then some (none : Option Int) else none) = some none := ht
                rw [if_neg hok] at h'; cases h'

/-- A store to memory of `size` bytes: the cells of the frame the verifier has as not marked after it are not marked. -/
theorem cellsAfterSize_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ ρ1 : Nat → Int} {s s1 : Sym} {st st1 : State}
    (M : MarksOk ctx s0 s.q st) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (C : Carried ctx s0 ρ s ρ1 s1 st1) {bind : Bind} {stmt : Stmt} {f : String}
    {args : List Expr} {v : Expr} {size : Nat} {m b : Bool}
    (hpos : 0 < size) (hmemEq : ∀ ad, addrOf bind st args = some ad → (marksAfter bind st stmt).mem = markBytes st.marks.mem ad size b)
    (mv : m = false → b = false) :
    CellsOk ctx s0 (cellsAfterSize ctx bind s s1 size args m) (marksAfter bind st stmt).mem := by
  unfold cellsAfterSize
  have hst := storeTarget_sound E H wf C (bind := bind) (args := args) hpos
  cases ht : storeTarget ctx bind s s1 size args with
  | none => exact CellsOk.nil
  | some t =>
    cases t with
    | none =>
      obtain ⟨ad, e1, hdisj⟩ := hst.2 ht
      have hs := E.stack
      rw [hmemEq _ e1]
      intro o' ho'
      obtain ⟨o1, o2, o3⟩ := M.frame o' ho'
      refine ⟨o1, o2, fun k hk => ?_⟩
      unfold markBytes
      rw [if_neg (by omega)]
      exact o3 k hk
    | some c =>
      obtain ⟨hc1, hc2, ad, e1, e2⟩ := hst.1 c ht
      have hs := E.stack
      rw [hmemEq _ e1]
      intro o ho
      rcases List.mem_append.mp ho with h1 | h2
      · split at h1
        next h8 =>
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h8
          have : o = c := by simpa using h1
          subst this
          refine ⟨hc1, by omega, fun k hk => ?_⟩
          unfold markBytes
          rw [if_pos ⟨by omega, by omega⟩]
          exact mv h8.2
        next => cases h1
      · obtain ⟨hin, hap⟩ := List.mem_filter.mp h2
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hap
        obtain ⟨o1, o2, o3⟩ := M.frame o hin
        refine ⟨o1, o2, fun k hk => ?_⟩
        unfold markBytes
        rw [if_neg (by omega)]
        exact o3 k hk

/-- A store to memory: the cells of the frame the verifier has as not marked after it are not marked. -/
theorem cellsAfter_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ ρ1 : Nat → Int} {s s1 : Sym} {st st1 : State}
    (M : MarksOk ctx s0 s.q st) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (C : Carried ctx s0 ρ s ρ1 s1 st1) {bind : Bind} {f : String} {args : List Expr} {v : Expr}
    {m : Bool} (mv : m = false → exprMark bind st v = false) :
    CellsOk ctx s0 (cellsAfter ctx bind s s1 f args m) (marksAfter bind st (.set (.call f args) v)).mem := by
  unfold cellsAfter
  cases hsz : memSize f with
  | none => exact CellsOk.nil
  | some size =>
    have hpos : 0 < size := by
      unfold memSize at hsz
      split at hsz
      · injection hsz with hsz; omega
      · split at hsz
        · injection hsz with hsz; omega
        · split at hsz
          · injection hsz with hsz; omega
          · split at hsz
            · injection hsz with hsz; omega
            · cases hsz
    exact cellsAfterSize_sound E M H wf C (f := f) (v := v) hpos
      (fun ad e1 => by simp only [marksAfter, stmtParts, placeWidth, hsz, e1]) mv

/-- A store to memory of `size` bytes: the clean frame intervals kept by `frqAfterSize` stay unmarked. -/
theorem frqAfterSize_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ ρ1 : Nat → Int} {s s1 : Sym} {st st1 : State}
    (M : MarksOk ctx s0 s.q st) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (C : Carried ctx s0 ρ s ρ1 s1 st1) {bind : Bind} {stmt : Stmt}
    {args : List Expr} {size : Nat} {b : Bool}
    (hpos : 0 < size) (hmemEq : ∀ ad, addrOf bind st args = some ad → (marksAfter bind st stmt).mem = markBytes st.marks.mem ad size b) :
    FrunsOk ctx s0 (frqAfterSize ctx bind s s1 size args) (marksAfter bind st stmt).mem := by
  unfold frqAfterSize
  have hst := storeTarget_sound E H wf C (bind := bind) (args := args) hpos
  cases ht : storeTarget ctx bind s s1 size args with
  | none => exact FrunsOk.nil
  | some t =>
    cases t with
    | none =>
      obtain ⟨ad, e1, hdisj⟩ := hst.2 ht
      have hs := E.stack
      rw [hmemEq _ e1]
      intro ⟨o', len', eb'⟩ ho'
      obtain ⟨o1, o2, o3⟩ := M.fruns (o', len', eb') ho'
      refine ⟨o1, o2, fun k hk => ?_⟩
      unfold markBytes
      rw [if_neg (by omega)]
      exact o3 k hk
    | some c =>
      obtain ⟨hc1, hc2, ad, e1, e2⟩ := hst.1 c ht
      have hs := E.stack
      rw [hmemEq _ e1]
      intro ⟨o, len, eb⟩ ho
      obtain ⟨hin, hap⟩ := List.mem_filter.mp ho
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hap
      obtain ⟨o1, o2, o3⟩ := M.fruns (o, len, eb) hin
      have ho2 : o + ((len * eb : Nat) : Int) ≤ 0 := o2
      refine ⟨o1, o2, fun k hk => ?_⟩
      dsimp only at hk
      unfold markBytes
      rw [if_neg (by omega)]
      exact o3 k hk

theorem frqAfter_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ ρ1 : Nat → Int} {s s1 : Sym} {st st1 : State}
    (M : MarksOk ctx s0 s.q st) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (C : Carried ctx s0 ρ s ρ1 s1 st1) {bind : Bind} {f : String} {args : List Expr} {v : Expr} :
    FrunsOk ctx s0 (frqAfter ctx bind s s1 f args) (marksAfter bind st (.set (.call f args) v)).mem := by
  unfold frqAfter
  cases hsz : memSize f with
  | none => exact FrunsOk.nil
  | some size =>
    have hpos : 0 < size := by
      unfold memSize at hsz
      split at hsz
      · injection hsz with hsz; omega
      · split at hsz
        · injection hsz with hsz; omega
        · split at hsz
          · injection hsz with hsz; omega
          · split at hsz
            · injection hsz with hsz; omega
            · cases hsz
    exact frqAfterSize_sound E M H wf C (b := exprMark bind st v) hpos
      (fun ad e1 => by simp only [marksAfter, stmtParts, placeWidth, hsz, e1])

/-! The marks of a statement are worked out from the registers of the state before and from what is known
not to be marked there, and from nothing else of it. -/

theorem plainRow_light (bind : Bind) (s : Sym) (e : Expr) : plainRow ctx bind s.light e = plainRow ctx bind s e := by
  cases e <;> rfl

theorem storeTarget_light (ctx : Ctx) (bind : Bind) (s s1 : Sym) (size : Nat) (args : List Expr) :
    storeTarget ctx bind s.light s1 size args = storeTarget ctx bind s s1 size args := by
  unfold storeTarget
  cases args with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b rest2 =>
      cases rest2 with
      | cons _ _ => rfl
      | nil => simp only [plainRow_light]

theorem cellsAfterSize_light (ctx : Ctx) (bind : Bind) (s s1 : Sym) (size : Nat) (args : List Expr) (m : Bool) :
    cellsAfterSize ctx bind s.light s1 size args m = cellsAfterSize ctx bind s s1 size args m := by
  unfold cellsAfterSize; rw [storeTarget_light]; rfl

theorem cellsAfter_light (ctx : Ctx) (bind : Bind) (s s1 : Sym) (f : String) (args : List Expr) (m : Bool) :
    cellsAfter ctx bind s.light s1 f args m = cellsAfter ctx bind s s1 f args m := by
  unfold cellsAfter
  cases memSize f <;> simp [cellsAfterSize_light]

theorem frqAfterSize_light (ctx : Ctx) (bind : Bind) (s s1 : Sym) (size : Nat) (args : List Expr) :
    frqAfterSize ctx bind s.light s1 size args = frqAfterSize ctx bind s s1 size args := by
  unfold frqAfterSize; rw [storeTarget_light]; rfl

theorem frqAfter_light (ctx : Ctx) (bind : Bind) (s s1 : Sym) (f : String) (args : List Expr) :
    frqAfter ctx bind s.light s1 f args = frqAfter ctx bind s s1 f args := by
  unfold frqAfter
  cases memSize f <;> simp [frqAfterSize_light]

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
  | set place v => simp only [stmtMarks, markOf_light, lowClean_light, cellsAfter_light, frqAfter_light]; rfl
  | vset place v | vset512 place v =>
    cases place <;> simp only [stmtMarks, vecMarks, cellsAfterSize_light, frqAfterSize_light] <;> rfl
  | _ => rfl

/-- Where the verifier has the lowest byte of what an expression stands for as not marked, it is not. -/
theorem lowClean_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ ρ1 : Nat → Int}
    {s s1 : Sym} {st st1 : State} (M : MarksOk ctx s0 s.q st) (Mm : MutsMarksOk ctx s0 ρ s.muts st.marks.mem)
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
    {s s1 : Sym} {st st1 : State} (M : MarksOk ctx s0 s.q st) (Mm : MutsMarksOk ctx s0 ρ s.muts st.marks.mem)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (C : Carried ctx s0 ρ s ρ1 s1 st1) {bind : Bind} {base u : Nat} {stmt : Stmt}
    (hx : execStmt (ctx.contract.perm ctx.pieces s0) bind base u st stmt = some st1) {q' : SMarks}
    (hm : stmtMarks ctx bind s s1 stmt = some q') :
    quietStmt bind st stmt = true ∧ MarksOk ctx s0 q' (noted bind st stmt st1) := by
  have stable : ∀ a, ctx.contract.inFrame s0 a = false → ctx.contract.inOut s0 a = false →
      (marksAfter bind st stmt).mem a = s0.marks.mem a := fun a hf ho => by
    rw [marksAfter_stable hx a hf ho]; exact M.stable a hf ho
  have keep : ∀ {place v : Expr} {fq : List Int} {frq : List (Int × Nat × Nat)}, stmtParts stmt = some (place, v) → NoRegSet stmt place →
      CellsOk ctx s0 fq (marksAfter bind st stmt).mem →
      FrunsOk ctx s0 frq (marksAfter bind st stmt).mem →
      MarksOk ctx s0 { s.q with fq := fq, frq := frq } (noted bind st stmt st1) := fun hp hk hcells hfruns => by
    obtain ⟨e1, e2, e3, e4⟩ := marksAfter_same (bind := bind) (st := st) hp hk
    refine ⟨fun r hr => ?_, fun hz => ?_, fun hc => ?_, stable, hcells, hfruns, fun r hr => ?_⟩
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
    exact ⟨rfl, M.reg, M.zf, M.cf, stable, M.frame, M.fruns, M.low⟩
  | touch args =>
    simp only [stmtMarks] at hm
    split at hm
    next hc =>
      injection hm with hm; subst hm
      obtain ⟨c1, c2⟩ := cleanAll_sound M.reg args hc
      exact ⟨by simp only [quietStmt, c1, c2, Bool.not_false, Bool.and_true], M.reg, M.zf, M.cf, stable, M.frame, M.fruns, M.low⟩
    next => cases hm
  | ret => simp [stmtMarks] at hm
  | retLink _ => simp [stmtMarks] at hm
  | call _ => simp [stmtMarks] at hm
  | callLink _ _ => simp [stmtMarks] at hm
  | syscall => simp [stmtMarks] at hm
  | jump _ _ => simp [stmtMarks] at hm
  | vset place v | vset512 place v =>
    simp only [stmtMarks, vecMarks] at hm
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
          refine ⟨by simp only [quietStmt, stmtParts, qv, c1, c2, Bool.not_false, Bool.and_true], keep rfl trivial ?_ ?_⟩
          · exact cellsAfterSize_sound E M H wf C (f := f) (v := v) (b := true)
              (by decide) (fun ad e1 => by simp [marksAfter, stmtParts, placeWidth, e1]) (fun h => by cases h)
          · exact frqAfterSize_sound E M H wf C (b := true)
              (by decide) (fun ad e1 => by simp [marksAfter, stmtParts, placeWidth, e1])
        next => cases hm
      | name _ | number _ | lane _ _ =>
        simp only at hm; injection hm with hm; subst hm
        exact ⟨by simp only [quietStmt, stmtParts, qv, Bool.and_true], keep rfl trivial M.frame M.fruns⟩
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
          exact ⟨by simp only [quietStmt, stmtParts, qv, c1, c2, Bool.not_false, Bool.and_true], keep rfl trivial (cellsAfter_sound E M H wf C mv) (frqAfter_sound E M H wf C)⟩
        next => cases hm
      | name n =>
        simp only at hm
        have memsame : (marksAfter bind st (.set (.name n) v)).mem = st.marks.mem := by
          simp only [marksAfter, stmtParts]
          split
          · rfl
          · split
            · rfl
            · split <;> rfl
        have cells : CellsOk ctx s0 s.q.fq (marksAfter bind st (.set (.name n) v)).mem := by rw [memsame]; exact M.frame
        have fruns : FrunsOk ctx s0 s.q.frq (marksAfter bind st (.set (.name n) v)).mem := by rw [memsame]; exact M.fruns
        refine ⟨by simp only [quietStmt, stmtParts, qv, Bool.and_true], ?_⟩
        by_cases hz : (n == "zf") = true
        · simp only [hz, if_true] at hm
          injection hm with hm; subst hm
          refine ⟨fun r hr => ?_, fun hq => ?_, fun hq => ?_, stable, cells, fruns, fun r hr => ?_⟩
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
            refine ⟨fun r hr => ?_, fun hq => ?_, fun hq => ?_, stable, cells, fruns, fun r hr => ?_⟩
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
              refine ⟨fun k hk => ?_, fun hq => ?_, fun hq => ?_, stable, cells, fruns, fun k hk => ?_⟩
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
  ⟨H.entry, H.data, H.reg, H.small, H.zf, H.cf, H.frame, H.frameW, H.frameB, H.frameRuns, H.facts, H.bytes, H.spec, H.mem, H.wrote, H.words, H.known, H.range, H.vecIntact, H.muts, H.mutBytes⟩

theorem WF.q {s : Sym} (wf : WF ctx s) (x : SMarks) : WF ctx { s with q := x } :=
  ⟨wf.base, wf.reg, wf.zf, wf.cf, wf.frame, wf.frameW, wf.frameB, wf.frameRuns, wf.facts, wf.bytes, wf.spec, wf.wrote, wf.words.mono rfl rfl rfl (Nat.le_refl _), wf.known, wf.range, wf.muts, wf.mutBytes, wf.noMutWrote, wf.noMutWroteW, wf.noMutRange⟩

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

theorem arriveCommon_q {ctx : Ctx} {kind again vecMsg : String} {pl : Place} {first s : Sym} {items : Items} {r : Sym × Items}
    (h : arriveCommon ctx kind again vecMsg pl first s items = .ok r) :
    first.q.regq.all s.q.regq.contains = true ∧ first.q.fq.all s.q.fq.contains = true ∧ first.q.frq.all s.q.frq.contains = true := by
  unfold arriveCommon at h
  cases hfind : pl.keep.find? (fun r => s.reg r != first.reg r) with
  | some _ => simp only [hfind] at h; exact (refuse_ok h).elim
  | none =>
    simp only [hfind] at h
    cases h1 : (first.q.regq.all s.q.regq.contains) with
    | false => simp only [h1, Bool.not_false, ↓reduceIte] at h; exact (refuse_ok h).elim
    | true =>
      simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases h2 : (first.q.fq.all s.q.fq.contains) with
      | false => simp only [h2, Bool.not_false, ↓reduceIte] at h; exact (refuse_ok h).elim
      | true =>
        simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases h3 : (first.q.frq.all s.q.frq.contains) with
        | false => simp only [h3, Bool.not_false, ↓reduceIte] at h; exact (refuse_ok h).elim
        | true => exact ⟨rfl, rfl, rfl⟩

theorem arriveJoin_q {ctx : Ctx} {pl : Place} {first s : Sym} {items : Items} {r : Unit × Items}
    (h : arriveJoin ctx pl first s items = .ok r) :
    first.q.regq.all s.q.regq.contains = true ∧ first.q.fq.all s.q.fq.contains = true ∧ first.q.frq.all s.q.frq.contains = true := by
  unfold arriveJoin at h
  obtain ⟨_, _, hc, _⟩ := V.bind_ok h
  exact arriveCommon_q hc

theorem arrive_q {ctx : Ctx} {pl : Place} {first s : Sym} {d : Row} {items : Items} {r : Unit × Items}
    (h : arrive ctx pl first d s items = .ok r) :
    first.q.regq.all s.q.regq.contains = true ∧ first.q.fq.all s.q.fq.contains = true ∧ first.q.frq.all s.q.frq.contains = true := by
  unfold arrive at h
  obtain ⟨_, _, hc, _⟩ := V.bind_ok h
  exact arriveCommon_q hc

/-- The registers a place's general state takes as not marked are among those not marked on first coming. -/
theorem placeQuiet_all (ctx : Ctx) (pl : Place) (regq : List Nat) : (placeQuiet ctx pl regq).all regq.contains = true :=
  List.all_eq_true.mpr fun r m => List.contains_iff_mem.mpr (List.mem_filter.mp m).1

/-- The stack slots a place's general state takes as not marked are among those not marked on first coming. -/
theorem placeQuietFrame_all (ctx : Ctx) (pl : Place) (fq : List Int) : (placeQuietFrame ctx pl fq).all fq.contains = true :=
  List.all_eq_true.mpr fun o m => List.contains_iff_mem.mpr (List.mem_filter.mp m).1

/-- The clean frame intervals a place's general state keeps are among those on first coming. -/
theorem placeQuietFrq_all (pl : Place) (frq : List (Int × Nat × Nat)) : (placeQuietFrq pl frq).all frq.contains = true :=
  List.all_eq_true.mpr fun r m => List.contains_iff_mem.mpr (List.mem_filter.mp m).1

/-- Clearing the mark of register `r` preserves `MarksOk` and adds `r` to `q.regq`. -/
theorem MarksOk.unmarkReg {ctx : Ctx} {s0 : State} {q : SMarks} {st : State} (M : MarksOk ctx s0 q st) (r : Nat) :
    MarksOk ctx s0 { q with regq := r :: q.regq }
      { st with marks := { st.marks with reg := fun k => if k = r then false else st.marks.reg k } } := by
  refine ⟨fun k hk => ?_, M.zf, M.cf, M.stable, M.frame, M.fruns, fun k hk => ?_⟩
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

/-- What is so of the marks where more registers, frame slots, and frame intervals are known not to be marked is so where fewer are. -/
theorem MarksOk.fewer {ctx : Ctx} {s0 : State} {q : SMarks} {st : State} (M : MarksOk ctx s0 q st) {regs : List Nat} {fqs : List Int} {frqs : List (Int × Nat × Nat)}
    (hr : regs.all q.regq.contains = true) (hf : fqs.all q.fq.contains = true) (hfr : frqs.all q.frq.contains = true) :
    MarksOk ctx s0 { regq := regs, fq := fqs, frq := frqs } st :=
  ⟨fun r hr' => M.reg r (List.contains_iff_mem.mp (List.all_eq_true.mp hr r hr')),
   (fun x => by cases x), (fun x => by cases x), M.stable,
   fun c hc => M.frame c (List.contains_iff_mem.mp (List.all_eq_true.mp hf c hc)),
   fun r hr' => M.fruns r (List.contains_iff_mem.mp (List.all_eq_true.mp hfr r hr')),
   fun _ m => nomatch m⟩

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

/-- A call the verifier has let through, of the marks: the stack pointer is not marked; what the called
function's contract asks about marks is so in the state it starts in; and in the state the caller goes on
in, what the verifier has as not marked after the call is not marked. -/
theorem runClean_spec {ctx : Ctx} {s : Sym} {r : Nat} {l : RegionLen} (h : runClean ctx s r l = true) :
    s.q.regq.contains r = true ∧ (∀ lr, l = .reg lr → s.q.regq.contains lr = true) ∧
    ((∃ b0 l0, (b0, l0) ∈ ctx.contract.regions ∧ ctx.contract.hiddenAt b0 = false ∧
      ∀ {s0 st : State} {ρ : Nat → Int}, Holds ctx s0 ρ s st → r < ctx.nreg → (∀ lr, l = .reg lr → lr < ctx.nreg) →
        s0.reg b0 ≤ st.reg r ∧ st.reg r + l.val st ≤ s0.reg b0 + l0.val s0) ∨
     (∃ n cw sp o len eb, l = .const n ∧ frameAt s r = some cw ∧ s.sp = some sp ∧ sp ≤ cw ∧
      (o, len, eb) ∈ s.q.frq ∧ o ≤ cw ∧ cw + (n : Int) ≤ o + ((len * eb : Nat) : Int)) ∨
     (∃ n k mv bc, l = .const n ∧ callerMutAt ctx s r n = some (k, mv, bc) ∧ mutAllClean bc mv = true)) := by
  unfold runClean at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hqr, hql⟩, hmatch⟩ := h
  have hql' : ∀ lr, l = .reg lr → s.q.regq.contains lr = true := by
    intro lr hlr; subst hlr; exact hql
  refine ⟨hqr, hql', ?_⟩
  split at hmatch
  next j hf =>
    obtain ⟨b0, l0, _, hget, er, el⟩ := findRun_spec hf
    have hget' : ctx.contract.regions[j]? = some (b0, l0) := by simpa using hget
    simp only [hget'] at hmatch
    have hnh0 : ctx.contract.hiddenAt b0 = false := by simpa using hmatch
    have hmem : (b0, l0) ∈ ctx.contract.regions := List.mem_of_getElem? hget'
    obtain ⟨hb0, hl0⟩ := regions_lt hmem
    refine Or.inl ⟨b0, l0, hmem, hnh0, fun {s0 st} {ρ} H hr hl => ?_⟩
    have vr := H.reg r hr
    rw [er, ev_var, H.entry b0 hb0] at vr
    have el0 := RegionLen.ev_row H.entry l0 hl0
    cases l with
    | reg lr =>
      have vl := H.reg lr (hl lr rfl)
      dsimp only at el
      rw [el, el0] at vl
      show s0.reg b0 ≤ st.reg r ∧ st.reg r + st.reg lr ≤ s0.reg b0 + l0.val s0
      exact ⟨by omega, by omega⟩
    | const n =>
      dsimp only at el
      rw [← el, ev_const] at el0
      show s0.reg b0 ≤ st.reg r ∧ st.reg r + n ≤ s0.reg b0 + l0.val s0
      exact ⟨by omega, by omega⟩
  next hf =>
    split at hmatch
    next j off slen hfs =>
      obtain ⟨b0, l0, hget, hoff, _, hp1, _, hp3⟩ := findRunSlice_spec hfs
      simp only [hget] at hmatch
      have hnh0 : ctx.contract.hiddenAt b0 = false := by simpa using hmatch
      have hmem : (b0, l0) ∈ ctx.contract.regions := List.mem_of_getElem? hget
      obtain ⟨hb0, hl0⟩ := regions_lt hmem
      refine Or.inl ⟨b0, l0, hmem, hnh0, fun {s0 st} {ρ} H hr hl => ?_⟩
      have p1 := plain_sound hp1 _ H.facts
      have p3 := plain_sound hp3 _ H.facts
      simp only [Row.holds, hoff, ev_sub, ev_add, ev_var] at p1 p3
      have vr := H.reg r hr
      have eb0 := H.entry b0 hb0; have el0 := RegionLen.ev_row H.entry l0 hl0
      rw [el0] at p3
      cases l with
      | reg lr =>
        dsimp only at p3
        have vl := H.reg lr (hl lr rfl)
        show s0.reg b0 ≤ st.reg r ∧ st.reg r + st.reg lr ≤ s0.reg b0 + l0.val s0
        exact ⟨by omega, by omega⟩
      | const n =>
        dsimp only at p3
        simp only [ev_const] at p3
        show s0.reg b0 ≤ st.reg r ∧ st.reg r + n ≤ s0.reg b0 + l0.val s0
        exact ⟨by omega, by omega⟩
    next =>
      cases l with
      | reg _ => simp at hmatch
      | const n =>
        simp only [Bool.or_eq_true] at hmatch
        rcases hmatch with hfrq | hcm
        · cases hfr : frameAt s r with
          | none => simp [hfr] at hfrq
          | some cw =>
            cases hsp : s.sp with
            | none => simp [hfr, hsp] at hfrq
            | some sp =>
              simp only [hfr, hsp, Bool.and_eq_true, decide_eq_true_eq] at hfrq
              obtain ⟨hle, hfrq'⟩ := hfrq
              obtain ⟨⟨o, len, eb⟩, hmem, hbd⟩ := List.any_eq_true.mp hfrq'
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
              exact Or.inr (Or.inl ⟨n, cw, sp, o, len, eb, rfl, rfl, rfl, hle, hmem, hbd.1, hbd.2⟩)
        · cases hlk : callerMutAt ctx s r n with
          | none => simp [hlk] at hcm
          | some kmb =>
            rcases kmb with ⟨k, mv, bc⟩
            simp only [hlk] at hcm
            exact Or.inr (Or.inr ⟨n, k, mv, bc, rfl, hlk, hcm⟩)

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
  | (_, .out _) :: args, _ :: regs, x, r, n, h
  | (_, .valArray _ _ _) :: args, _ :: regs, x, r, n, h => by
    simp only [inoutsIn] at h; exact List.mem_cons_of_mem _ (inoutsIn_mem args regs x r n h)

theorem callerMutAt_spec_marks {ctx : Ctx} {s : Sym} {r n : Nat} {k : MutKey} {mv : SVal} {bc : Bool}
    (h : callerMutAt ctx s r n = some (k, mv, bc)) :
    s.muts.lookup k = some (mv, bc) ∧
    (match k with
     | .out w =>
       ∃ nm r0, ctx.contract.outs[w]? = some (nm, r0, n) ∧ mutRun ctx w = true ∧
         ∀ {ρ : Nat → Int} {s0 : State}, (∀ r', r' < ctx.nreg → ρ r' = s0.reg r') →
           ev ρ (s.reg r) = s0.reg r0
     | .frame cw n' =>
       n' = n ∧ 0 < n ∧ ∃ sp, s.sp = some sp ∧ -(ctx.contract.stack : Int) ≤ cw ∧
         sp ≤ cw ∧ cw + (n : Int) ≤ 0 ∧ Lin.isConst (Lin.sub (s.reg r) (Lin.var RSP)) = some cw) := by
  unfold callerMutAt at h
  cases hf : findOut (s.reg r) ctx.contract.outs 0 with
  | some wh =>
    cases wh with
    | out w' off =>
      simp only [hf] at h
      split at h
      next hcond =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨hmr, hoff⟩ := hcond
        cases hout : ctx.contract.outs[w']? with
        | none => simp [hout] at h
        | some entry =>
          rcases entry with ⟨nm, r0, n0⟩
          cases hlk : s.muts.lookup (.out w') with
          | none => simp [hout, hlk] at h
          | some mb =>
            rcases mb with ⟨mv', bc'⟩
            simp only [hout, hlk] at h
            split at h
            next hne =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              have hneq : n0 = n := beq_iff_eq.mp hne
              subst hneq
              refine ⟨hlk, nm, r0, hout, hmr, fun {ρ} {s0} hentry => ?_⟩
              obtain ⟨w1, o1, nm1, b1, n1, hwh, _, hout1, hsub⟩ := findOut_spec hf
              injection hwh with hweq hoeq
              subst hweq hoeq
              simp only [Nat.sub_zero] at hout1
              rw [hout] at hout1; injection hout1 with h1; injection h1 with _ h2; injection h2 with hb1 _
              subst hb1
              have hlt : r0 < ctx.nreg := outs_lt (List.mem_of_getElem? hout)
              have e0 := ev_isConst (ρ := ρ) hoff
              rw [hsub, ev_sub, ev_var, hentry r0 hlt] at e0
              omega
            next => simp at h
      next => simp at h
    | frame _ | region _ _ | data _ =>
      simp only [hf] at h
      cases hfa : frameAt s r with
      | none => simp [hfa] at h
      | some cw =>
        cases hsp : s.sp with
        | none => simp [hfa, hsp] at h
        | some sp =>
          simp only [hfa, hsp] at h
          split at h
          next hbd =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
            cases hlk : s.muts.lookup (.frame cw n) with
            | none => simp [hlk] at h
            | some mb =>
              rcases mb with ⟨mv', bc'⟩
              simp only [hlk, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨hlk, rfl, hbd.2, sp, rfl, hbd.1.1.1, hbd.1.1.2, hbd.1.2, hfa⟩
          next => simp at h
  | none =>
    simp only [hf] at h
    cases hfa : frameAt s r with
    | none => simp [hfa] at h
    | some cw =>
      cases hsp : s.sp with
      | none => simp [hfa, hsp] at h
      | some sp =>
        simp only [hfa, hsp] at h
        split at h
        next hbd =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
          cases hlk : s.muts.lookup (.frame cw n) with
          | none => simp [hlk] at h
          | some mb =>
            rcases mb with ⟨mv', bc'⟩
            simp only [hlk, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨hlk, rfl, hbd.2, sp, rfl, hbd.1.1.1, hbd.1.1.2, hbd.1.2, hfa⟩
        next => simp at h

/-- Every byte of a clean `callerMutAt` target (`.out w` or `.frame cw n`) is clear of marks in `st.marks.mem`. -/
theorem callerMutAt_clean_mem {ctx : Ctx} {p : Program} {s0 st : State} {ρ : Nat → Int} {s : Sym}
    {r n : Nat} {k : MutKey} {mv : SVal} {bc : Bool}
    (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st) (Mm : MutsMarksOk ctx s0 ρ s.muts st.marks.mem)
    (hr : r < ctx.nreg) (hcm : callerMutAt ctx s r n = some (k, mv, bc)) (hall : mutAllClean bc mv = true) :
    ∀ j < n, st.marks.mem (st.reg r + j) = false := by
  obtain ⟨hlk, hkspec⟩ := callerMutAt_spec_marks hcm
  obtain ⟨base1, n1, hloc1, hmk⟩ := Mm k mv bc (lookup_mem hlk)
  cases k with
  | out w =>
    obtain ⟨nm, r0, hout, _, hev⟩ := hkspec
    obtain ⟨_, nm', r0', hout', hbase1⟩ := hloc1
    rw [hout] at hout'; injection hout' with heq; injection heq with _ heq; injection heq with hr0 hn1
    subst hr0 hn1 hbase1
    have vr : st.reg r = s0.reg r0 := by have h1 := H.reg r hr; have h2 := hev H.entry; omega
    intro j hj; rw [vr]; exact hmk j hj (mutAllClean_sound hall j)
  | frame cw n' =>
    obtain ⟨rfl, _, _, _, _, _, _, hfr⟩ := hkspec
    obtain ⟨rfl, _, _, _, hbase1⟩ := hloc1
    rw [hbase1] at hmk
    have hs := E.stack
    have vr : st.reg r = ((s0.reg RSP : Int) + cw).toNat := by
      have h1 := H.reg r hr; have h2 := ev_isConst (ρ := ρ) hfr
      rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at h2; omega
    intro j hj; rw [vr]; exact hmk j hj (mutAllClean_sound hall j)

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

theorem callQuiet_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (M : MarksOk ctx s0 s.q st) (Mm : MutsMarksOk ctx s0 ρ s.muts st.marks.mem) (H : Holds ctx s0 ρ s st) {c : Contract} (hq : callQuiet ctx s c = true)
    (q : Program) (i : Instr) (F : Fits ctx st i c)
    (hw : allowed (ctx.contract.perm ctx.pieces s0).write (st.reg RSP - c.slot) c.slot = true)
    (hwrite : ∀ a, (c.perm ctx.pieces (afterCall p q i st)).write a = true → (ctx.contract.perm ctx.pieces s0).write a = true) :
    st.marks.reg RSP = false ∧ c.quietAt (afterCall p q i st) ∧
    ∀ cleanRet (cleanOut : Option (Int × Nat × Nat)) s2,
      (cleanRet = true → c.givesNumber = true) →
      (∀ cw len eb, cleanOut = some (cw, len, eb) →
        -(ctx.contract.stack : Int) ≤ cw ∧ cw + ((len * eb : Nat) : Int) ≤ 0 ∧
        ∀ k, k < len * eb → s2.marks.mem (((s0.reg RSP : Int) + cw).toNat + k) = false) →
      (s2.marks.reg RSP = false ∧ (cleanRet = true → s2.marks.reg c.retReg = false) ∧
       ∀ a, c.inFrame (afterCall p q i st) a = false → c.inOut (afterCall p q i st) a = false → s2.marks.mem a = (afterCall p q i st).marks.mem a) →
      MarksOk ctx s0 (afterCallQ cleanRet c s cleanOut) (backFrom c.keeps st s2) := by
  simp only [callQuiet, Bool.and_eq_true] at hq
  obtain ⟨⟨⟨⟨⟨hregs, hfix⟩, hinouts⟩, houts⟩, hrun⟩, _⟩ := hq
  have regs : ∀ r ∈ c.cleanAtEntry, st.marks.reg r = false := fun r hr =>
    M.reg r (List.contains_iff_mem.mp (List.all_eq_true.mp hregs r hr))
  have notw : ∀ a, ctx.contract.inFrame s0 a = false → ctx.contract.inOut s0 a = false →
      ¬ (st.reg RSP - c.slot ≤ a ∧ a < st.reg RSP - c.slot + c.slot) := fun a hf ho hin => by
    have := allowed_at hw a hin.1 hin.2
    simp [Contract.perm, hf, ho] at this
  have hmarks := afterCall_marks_mem (p := p) (q := q) (st := st) F.link
  have hsp := afterCall_rsp (p := p) (q := q) (st := st) F.link
  refine ⟨regs RSP (List.mem_cons_self ..), ⟨fun r hr => afterCall_marks_reg (regs r hr), ?_, fun r l hm hnh k hk => ?_, fun x r n hm hnot => ?_, fun x r n hm hnot => ?_⟩, ?_⟩
  · -- the address to come back to is not marked: the call has written it (x86-64) or put it in a register (AArch64)
    unfold Contract.backQuiet
    cases hlink : c.link with
    | none =>
      obtain ⟨ha, hs⟩ := Contract.link_none hlink
      rw [if_neg (by rw [ha]; decide)]
      intro k hk
      rw [hmarks, hsp, hs]
      unfold markBytes
      rw [if_pos ⟨by omega, by omega⟩]
    | some l =>
      obtain ⟨ha, rfl, _⟩ := Contract.link_some hlink
      rw [if_pos ha, afterCall_link (F.link.trans hlink)]
      show (if LINK = LINK then false else st.marks.reg LINK) = false
      rw [if_pos rfl]
  · have hfound := List.all_eq_true.mp hrun (r, l) hm
    simp only [hnh, Bool.false_or] at hfound
    obtain ⟨ra, la⟩ := regions_args hm
    obtain ⟨r16, rk⟩ := F.arg ra
    obtain ⟨_, _, hrc⟩ := runClean_spec hfound
    have hlval : l.val (afterCall p q i st) = l.val st := by
      cases l with
      | reg lr => simp only [RegionLen.val, afterCall_reg F.link (F.arg (la lr rfl)).2]
      | const _ => rfl
    rw [hlval] at hk
    rw [hmarks, afterCall_reg F.link rk]
    unfold markBytes
    split
    · rfl
    · rcases hrc with ⟨b0, l0, hmem, hnh0, hsp_reg⟩ | ⟨n, cw, sp, o, len, eb, hl_eq, hfr, _, _, hmem, ho1, ho2⟩ | ⟨n, k_m, mv, bc, hl_eq, hcm, hall⟩
      · obtain ⟨hlo, hhi⟩ := hsp_reg H r16 (fun lr hlr => (F.arg (la lr hlr)).1)
        obtain ⟨_, r2⟩ := E.regionAt hmem
        have ha : st.reg r + k = s0.reg b0 + (st.reg r - s0.reg b0 + k) := by omega
        rw [ha, M.stable _ (notFrame (by omega)) (E.region_notOut hmem (by omega) (by omega))]
        exact E.quiet.2.2.1 b0 l0 hmem hnh0 (st.reg r - s0.reg b0 + k) (by omega)
      · subst hl_eq
        simp only [RegionLen.val] at hk
        obtain ⟨o1, o2, o3⟩ := M.fruns (o, len, eb) hmem
        have hs := E.stack
        have vr : (st.reg r : Int) = s0.reg RSP + cw := by
          have h1 := H.reg r r16
          unfold frameAt at hfr
          have h2 := ev_isConst (ρ := ρ) hfr
          rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at h2
          omega
        have hk' : (cw - o).toNat + k < len * eb := by omega
        have ha : st.reg r + k = ((s0.reg RSP : Int) + o).toNat + ((cw - o).toNat + k) := by omega
        rw [ha]; exact o3 _ hk'
      · subst hl_eq
        simp only [RegionLen.val] at hk
        exact callerMutAt_clean_mem E H Mm r16 hcm hall k hk
  · have hx := List.all_eq_true.mp hfix (x, r, n) hm
    rcases Bool.or_eq_true_iff.mp hx with hh | hframe
    · exact absurd (List.contains_iff_mem.mp hh) hnot
    · -- a part of the frame, in whole cells, each of them known not to be marked
      intro k hk
      obtain ⟨r16, rk⟩ := F.arg (fixedsIn_mem c.args c.argRegs x r n hm)
      cases hfr : frameAt s r with
      | none => simp [hfr] at hframe
      | some o =>
        simp only [hfr, Bool.and_eq_true, decide_eq_true_eq] at hframe
        obtain ⟨n8, hcells⟩ := hframe
        have vr : (st.reg r : Int) = s0.reg RSP + o := by
          have h1 := H.reg r r16
          unfold frameAt at hfr
          have h2 := ev_isConst (ρ := ρ) hfr
          rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at h2
          omega
        have hin : k / 8 < n / 8 := by omega
        have hc := List.all_eq_true.mp hcells (k / 8) (List.mem_range.mpr hin)
        obtain ⟨c1, c2, c3⟩ := M.frame _ (List.contains_iff_mem.mp hc)
        rw [hmarks, afterCall_reg F.link rk]
        unfold markBytes
        split
        · rfl
        · have e : st.reg r + k = ((s0.reg RSP : Int) + (o + 8 * ((k / 8 : Nat) : Int))).toNat + k % 8 := by omega
          rw [e]; exact c3 (k % 8) (by omega)
  · have hx := List.all_eq_true.mp hinouts (x, r, n) hm
    rcases Bool.or_eq_true_iff.mp hx with hh | hframe
    · exact absurd (List.contains_iff_mem.mp hh) hnot
    · intro k hk
      obtain ⟨r16, rk⟩ := F.arg (inoutsIn_mem c.args c.argRegs x r n hm)
      cases hcm : callerMutAt ctx s r n with
      | some kmb =>
        rcases kmb with ⟨km, mv, bc⟩
        simp only [hcm] at hframe
        obtain ⟨hlk, hkspec⟩ := callerMutAt_spec_marks hcm
        obtain ⟨base1, n1, hloc1, hmk⟩ := Mm km mv bc (lookup_mem hlk)
        have vr : st.reg r = base1 ∧ n1 = n := by
          cases km with
          | out w =>
            obtain ⟨nm0, r0, hout, _, hev_r⟩ := hkspec
            obtain ⟨_, nm1, r1, hout1, rfl⟩ := hloc1
            rw [hout] at hout1; injection hout1 with h1; injection h1 with _ h2; injection h2 with hr1 hn1
            subst hr1 hn1
            have h1 := H.reg r r16; have h2 := hev_r H.entry
            exact ⟨by omega, rfl⟩
          | frame cw fn =>
            obtain ⟨hfn, _, _, _, hcw1, _, hcw2, hfa_r⟩ := hkspec
            obtain ⟨hn1, _, _, _, rfl⟩ := hloc1
            have h1 := H.reg r r16
            have h2 := ev_isConst (ρ := ρ) hfa_r
            rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at h2
            have hs := E.stack
            exact ⟨by omega, by omega⟩
        rw [hmarks, afterCall_reg F.link rk]
        unfold markBytes
        split
        · rfl
        · rw [vr.1]; exact hmk k (by omega) (mutAllClean_sound hframe k)
      | none =>
        simp only [hcm] at hframe
        cases hfr : frameAt s r with
        | none => simp [hfr] at hframe
        | some o =>
          simp only [hfr, Bool.and_eq_true, decide_eq_true_eq] at hframe
          obtain ⟨n8, hcells⟩ := hframe
          have vr : (st.reg r : Int) = s0.reg RSP + o := by
            have h1 := H.reg r r16
            unfold frameAt at hfr
            have h2 := ev_isConst (ρ := ρ) hfr
            rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at h2
            omega
          have hin : k / 8 < n / 8 := by omega
          have hc := List.all_eq_true.mp hcells (k / 8) (List.mem_range.mpr hin)
          obtain ⟨c1, c2, c3⟩ := M.frame _ (List.contains_iff_mem.mp hc)
          rw [hmarks, afterCall_reg F.link rk]
          unfold markBytes
          split
          · rfl
          · have e : st.reg r + k = ((s0.reg RSP : Int) + (o + 8 * ((k / 8 : Nat) : Int))).toNat + k % 8 := by omega
            rw [e]; exact c3 (k % 8) (by omega)
  · intro cleanRet cleanOut s2 hgn hco ⟨qsp, qret, qs⟩
    refine ⟨fun r hr => ?_, (fun x => by cases x), (fun x => by cases x), fun a hf ho => ?_, fun cc hcc => ?_, fun iv hiv => ?_, fun _ m => nomatch m⟩
    · show (if c.keeps.contains r then st.marks.reg r else s2.marks.reg r) = false
      rcases List.mem_append.mp hr with h1 | h2
      · -- the stack pointer, and the number returned where `cleanRet` holds
        cases hg : cleanRet with
        | false =>
          simp only [hg, Bool.false_eq_true, if_false, List.mem_singleton] at h1
          subst h1
          rw [if_neg (by rw [rsp_not_kept]; decide)]; exact qsp
        | true =>
          simp only [hg, if_true, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h1
          rcases h1 with h1 | h1
          · subst h1; rw [if_neg (by rw [retReg_not_kept (hgn hg)]; decide)]; exact qret hg
          · subst h1; rw [if_neg (by rw [rsp_not_kept]; decide)]; exact qsp
      · rw [if_pos (List.mem_filter.mp h2).2]; exact M.reg r (List.mem_filter.mp h2).1
    · show s2.marks.mem a = s0.marks.mem a
      have hn : (c.perm ctx.pieces (afterCall p q i st)).write a = false := by
        cases hx : (c.perm ctx.pieces (afterCall p q i st)).write a with
        | false => rfl
        | true =>
          have := hwrite a hx
          simp [Contract.perm, hf, ho] at this
      simp only [Contract.perm, Bool.or_eq_false_iff] at hn
      rw [qs a hn.1 hn.2, hmarks]
      unfold markBytes
      rw [if_neg (notw a hf ho)]
      exact M.stable a hf ho
    · -- a cell of the frame not below the stack pointer: the called function's frame is below it, and the
      -- runs it may write are within runs this function was given to write, which are no part of the frame
      have hcc : cc ∈ (match s.sp with | some sp => s.q.fq.filter (fun c => decide (sp ≤ c)) | none => []) := hcc
      cases hsp' : s.sp with
      | none => rw [hsp'] at hcc; cases hcc
      | some sp =>
        rw [hsp'] at hcc
        obtain ⟨hin, hle⟩ := List.mem_filter.mp hcc
        have hle : sp ≤ cc := by simpa using hle
        obtain ⟨c1, c2, c3⟩ := M.frame cc hin
        refine ⟨c1, c2, fun k hk => ?_⟩
        have hs := E.stack
        have ersp : (st.reg RSP : Int) = s0.reg RSP + sp := by
          have h1 := H.reg RSP ctx.rsp_lt
          have h2 := ev_isConst (ρ := ρ) hsp'
          rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at h2
          omega
        have houts : (c.outs.all fun (_, r, n) => decide (r ≠ RSP) && decide (r < ctx.nreg) &&
            ((ctx.contract.outs.any fun (_, b, n0) =>
              match Lin.isConst (Lin.sub (s.reg r) (Lin.var b)) with
              | some k => decide (0 ≤ k) && decide (b < ctx.nreg) && decide (k + n ≤ n0)
              | none => false) ||
             (match frameAt s r with
              | some o =>
                s.q.fq.all (fun cell => decide (cell + 8 ≤ o) || decide (o + (n : Int) ≤ cell)) &&
                s.q.frq.all (fun (fo, flen, feb) => decide (fo + ((flen * feb : Nat) : Int) ≤ o) || decide (o + (n : Int) ≤ fo))
              | none => false))) = true := by
          cases he : s.q.fq.isEmpty with
          | true => rw [List.isEmpty_iff.mp he] at hin; cases hin
          | false => simp only [he, Bool.false_and, Bool.false_or] at houts; exact houts
        generalize ha : ((s0.reg RSP : Int) + cc).toNat + k = a
        have hf : c.inFrame (afterCall p q i st) a = false := by
          simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          right
          rw [hsp]
          omega
        have ho : c.inOut (afterCall p q i st) a = false := by
          unfold Contract.inOut
          rw [List.any_eq_false]
          intro ⟨x, r, n⟩ hm
          have rk : CallKeeps r := (argRegs_spec (outsIn_mem c.args c.argRegs x r n hm)).2
          have := List.all_eq_true.mp houts (x, r, n) hm
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at this
          obtain ⟨⟨rne, r16⟩, hgiven | hframe⟩ := this
          · -- within a run this function was given to write, which is no part of the frame
            obtain ⟨⟨x0, b, n0⟩, hm0, hpart⟩ := List.any_eq_true.mp hgiven
            cases hk : Lin.isConst (Lin.sub (s.reg r) (Lin.var b)) with
            | none => simp [hk] at hpart
            | some k =>
              simp only [hk, Bool.and_eq_true, decide_eq_true_eq] at hpart
              obtain ⟨⟨k0, b16⟩, hn⟩ := hpart
              have vr : (st.reg r : Int) = s0.reg b + k := by
                have h1 := H.reg r r16
                have h2 := ev_isConst (ρ := ρ) hk
                rw [ev_sub, ev_var, H.entry b b16] at h2
                omega
              obtain ⟨_, o2⟩ := E.out hm0
              show ¬ ((decide ((afterCall p q i st).reg r ≤ a) && decide (a < (afterCall p q i st).reg r + n)) = true)
              rw [afterCall_reg F.link rk]
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              omega
          · -- a part of the frame: the cell lies apart from it
            cases hfr : frameAt s r with
            | none => simp [hfr] at hframe
            | some o =>
              simp only [hfr, Bool.and_eq_true] at hframe
              have hapart := List.all_eq_true.mp hframe.1 cc hin
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hapart
              have vr : (st.reg r : Int) = s0.reg RSP + o := by
                have h1 := H.reg r r16
                unfold frameAt at hfr
                have h2 := ev_isConst (ρ := ρ) hfr
                rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at h2
                omega
              show ¬ ((decide ((afterCall p q i st).reg r ≤ a) && decide (a < (afterCall p q i st).reg r + n)) = true)
              rw [afterCall_reg F.link rk]
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              omega
        show s2.marks.mem a = false
        rw [qs a hf ho, hmarks]
        unfold markBytes
        split
        · rfl
        · rw [← ha]; exact c3 k hk
    · -- a clean frame byte interval: either newly produced by `cleanOut`, or surviving above `sp`
      rcases List.mem_append.mp hiv with hnew | hold
      · cases hco_eq : cleanOut with
        | none => rw [hco_eq] at hnew; cases hnew
        | some p0 =>
          rw [hco_eq] at hnew
          have : iv = p0 := by simpa using hnew
          rw [this]
          exact hco p0.1 p0.2.1 p0.2.2 hco_eq
      · cases hsp' : s.sp with
        | none => rw [hsp'] at hold; cases hold
        | some sp =>
          rw [hsp'] at hold
          obtain ⟨hin, hle⟩ := List.mem_filter.mp hold
          have hle : sp ≤ iv.1 := by simpa using hle
          obtain ⟨c1, c2, c3⟩ := M.fruns iv hin
          refine ⟨c1, c2, fun k hk => ?_⟩
          have hs := E.stack
          have ersp : (st.reg RSP : Int) = s0.reg RSP + sp := by
            have h1 := H.reg RSP ctx.rsp_lt
            have h2 := ev_isConst (ρ := ρ) hsp'
            rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at h2
            omega
          have houts : (c.outs.all fun (_, r, n) => decide (r ≠ RSP) && decide (r < ctx.nreg) &&
              ((ctx.contract.outs.any fun (_, b, n0) =>
                match Lin.isConst (Lin.sub (s.reg r) (Lin.var b)) with
                | some k => decide (0 ≤ k) && decide (b < ctx.nreg) && decide (k + n ≤ n0)
                | none => false) ||
               (match frameAt s r with
                | some o =>
                  s.q.fq.all (fun cell => decide (cell + 8 ≤ o) || decide (o + (n : Int) ≤ cell)) &&
                  s.q.frq.all (fun (fo, flen, feb) => decide (fo + ((flen * feb : Nat) : Int) ≤ o) || decide (o + (n : Int) ≤ fo))
                | none => false))) = true := by
            cases he : s.q.frq.isEmpty with
            | true => rw [List.isEmpty_iff.mp he] at hin; cases hin
            | false => simp only [he, Bool.and_false, Bool.false_or] at houts; exact houts
          generalize ha : ((s0.reg RSP : Int) + iv.1).toNat + k = a
          have hf : c.inFrame (afterCall p q i st) a = false := by
            simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]
            right
            rw [hsp]
            omega
          have ho : c.inOut (afterCall p q i st) a = false := by
            unfold Contract.inOut
            rw [List.any_eq_false]
            intro ⟨x, r, n⟩ hm
            have rk : CallKeeps r := (argRegs_spec (outsIn_mem c.args c.argRegs x r n hm)).2
            have := List.all_eq_true.mp houts (x, r, n) hm
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at this
            obtain ⟨⟨rne, r16⟩, hgiven | hframe⟩ := this
            · obtain ⟨⟨x0, b, n0⟩, hm0, hpart⟩ := List.any_eq_true.mp hgiven
              cases hk' : Lin.isConst (Lin.sub (s.reg r) (Lin.var b)) with
              | none => simp [hk'] at hpart
              | some k0v =>
                simp only [hk', Bool.and_eq_true, decide_eq_true_eq] at hpart
                obtain ⟨⟨k0, b16⟩, hn⟩ := hpart
                have vr : (st.reg r : Int) = s0.reg b + k0v := by
                  have h1 := H.reg r r16
                  have h2 := ev_isConst (ρ := ρ) hk'
                  rw [ev_sub, ev_var, H.entry b b16] at h2
                  omega
                obtain ⟨_, o2⟩ := E.out hm0
                show ¬ ((decide ((afterCall p q i st).reg r ≤ a) && decide (a < (afterCall p q i st).reg r + n)) = true)
                rw [afterCall_reg F.link rk]
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                omega
            · cases hfr : frameAt s r with
              | none => simp [hfr] at hframe
              | some o =>
                simp only [hfr, Bool.and_eq_true] at hframe
                have hapart := List.all_eq_true.mp hframe.2 iv hin
                simp only [Bool.or_eq_true, decide_eq_true_eq] at hapart
                have vr : (st.reg r : Int) = s0.reg RSP + o := by
                  have h1 := H.reg r r16
                  unfold frameAt at hfr
                  have h2 := ev_isConst (ρ := ρ) hfr
                  rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at h2
                  omega
                show ¬ ((decide ((afterCall p q i st).reg r ≤ a) && decide (a < (afterCall p q i st).reg r + n)) = true)
                rw [afterCall_reg F.link rk]
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                rcases iv with ⟨ivo, ivl, iveb⟩
                simp only at hapart c1 c2 hk ha
                omega
          show s2.marks.mem a = false
          rw [qs a hf ho, hmarks]
          unfold markBytes
          split
          · rfl
          · rw [← ha]; exact c3 k hk

/-- Forgetting of some cells and intervals of the frame keeps what is held of the marks. -/
theorem quietAtCall_marks {ctx : Ctx} {s0 : State} {s : Sym} {st : State} (M : MarksOk ctx s0 s.q st) (c : Contract) :
    MarksOk ctx s0 (quietAtCall s c).q st := by
  unfold quietAtCall
  exact ⟨M.reg, M.zf, M.cf, M.stable, fun x hx => M.frame x (List.mem_filter.mp hx).1, fun x hx => M.fruns x (List.mem_filter.mp hx).1, M.low⟩

theorem quietAtCall_holds {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (c : Contract) :
    Holds ctx s0 ρ (quietAtCall s c) st := by
  unfold quietAtCall
  exact H.q _

end Ode
