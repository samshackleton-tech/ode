import SoundSpecW
import SoundFrame
/-!
# Why the verifier's yes is right, 7b: a call of a function that writes a run of words for its caller

The called function reads and writes one run of words and reads parts of runs of a fixed count; its
contract says the run then holds the bytes of the words a definition gives of its arguments (`symCallW` of
Core.lean). Here: what its contract asks is so of the state it starts in; what it may touch, this function
may touch; and of every state the contract lets it return in, what the verifier holds after the call is so:
each word of the run is the new unknown made for it, and the definition, used with what the function was
given, is those words.
-/
namespace Ode
open Arithmetic

/-! ## What the verifier looked up before the call -/

theorem outPart_spec {ctx : Ctx} {s : Sym} {r n w : Nat} {o : Int} (h : outPart ctx s r n = some (w, o)) :
    ∃ x b size, ctx.contract.outs[w]? = some (x, b, size) ∧ 0 ≤ o ∧ o + n ≤ size ∧ n % 4 = 0 ∧ 0 < n ∧ ∀ ρ : Nat → Int, ev ρ (s.reg r) = ρ b + o := by
  unfold outPart at h
  split at h
  · next w' off hf =>
    split at h
    · next o' x b size hc hw =>
      split at h
      · next hk =>
        obtain ⟨_, h0, _, hs, n4, pos⟩ := hk
        injection h with h; injection h with h1 h2; subst h1 h2
        obtain ⟨w1, off1, x1, b1, size1, e, _, hl, ho⟩ := findOut_spec hf
        injection e with e1 e2; subst e1 e2
        rw [Nat.sub_zero, hw] at hl; injection hl with hl; injection hl with _ hl; injection hl with hb _; subst hb
        refine ⟨x, b, size, hw, h0, hs, n4, pos, fun ρ => ?_⟩
        have := ev_isConst (ρ := ρ) hc
        rw [ho, ev_sub, ev_var] at this; omega
      · cases h
    · cases h
  · cases h

theorem runWords_spec {ctx : Ctx} {s : Sym} {r n w : Nat} {o : Int} {ids : List Nat} (h : runWords ctx s r n = some (w, o, ids)) :
    outPart ctx s r n = some (w, o) ∧ (∀ {x b size}, ctx.contract.outs[w]? = some (x, b, size) → (x, b, size) ∈ ctx.contract.inouts) ∧
    wordsAt s (.out w) o (n / 4) = some ids := by
  obtain ⟨⟨w', o'⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · next hr =>
    obtain ⟨ids', hw, e⟩ := Option.map_eq_some_iff.mp h
    injection e with e1 e; injection e with e2 e3; subst e1 e2 e3
    exact ⟨hp, fun {x b size} hout => by simpa [Area.readable, hout] using hr, hw⟩
  · cases h

/-- The part of a run a called function is given to read, as a run of a fixed count: it lies in one of
this function's runs of a fixed count, or in one of its runs of bytes with a length, at the address the
register holds. So it lies in memory, apart from this function's frame, from the address to return to and
from every run given to write, and holds bytes. -/
theorem fixedPart_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) {r n j b c : Nat} (hr : r < ctx.nreg) (h : fixedPart ctx s r n = some (j, b, c)) :
    st.reg r = s0.reg b + c ∧ (∃ x n0, ctx.contract.wordRuns[j]? = some (x, b, n0)) ∧
    s0.reg b + c + n ≤ M64 ∧
    (s0.reg b + c + n ≤ s0.reg RSP - ctx.contract.stackAt s0 ∨ s0.reg RSP + ctx.contract.slot ≤ s0.reg b + c) ∧
    (∀ k, k < n → (s0.mem (s0.reg b + c + k)).val < 256) ∧
    (∀ x' r' n', (x', r', n') ∈ ctx.contract.outs → s0.reg b + c + n ≤ s0.reg r' ∨ s0.reg r' + n' ≤ s0.reg b + c) ∧
    ((∃ x0 n0, (x0, b, n0) ∈ ctx.contract.fixeds ∧ c + n ≤ n0) ∨ (∃ l, (b, l) ∈ ctx.contract.regions ∧ c + n ≤ l.val s0)) := by
  unfold fixedPart at h
  have hreg := H.reg r hr
  cases hf : findOut (s.reg r) ctx.contract.fixeds 0 with
  | some wh =>
    obtain ⟨j', o, name, base, n0, rfl, _, hl, ho⟩ := findOut_spec hf
    simp only [Nat.sub_zero] at hl
    simp only [hf] at h
    cases hc : Lin.isConst o with
    | none => simp [hc] at h
    | some cst =>
      simp only [hc, hl] at h
      split at h
      next hcond =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hm0 := List.mem_of_getElem? hl
        obtain ⟨f1, f2, f3, f4⟩ := E.fixedAt hm0
        have := ev_isConst (ρ := ρ) hc
        rw [ho, ev_sub, ev_var, H.entry base (fixeds_lt hm0)] at this
        refine ⟨by omega, ⟨name, n0, wordRuns_of (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hl).1]; exact hl)⟩,
          by omega, by omega, fun k hk => ?_, fun x' r' n' m => ?_, Or.inl ⟨name, n0, hm0, by omega⟩⟩
        · have := f3 (cst.toNat + k) (by omega)
          rwa [← Nat.add_assoc] at this
        · have := f4 x' r' n' m
          omega
      next => simp at h
  | none =>
    simp only [hf] at h
    cases hg : findRegion (s.reg r) ctx.contract.regions 0 with
    | none => simp [hg] at h
    | some wh =>
      obtain ⟨k', o, base, len, rfl, _, hl, ho⟩ := findRegion_spec hg
      simp only [Nat.sub_zero] at hl
      simp only [hg] at h
      cases hc : Lin.isConst o with
      | none => simp [hc] at h
      | some cst =>
        simp only [hc, hl] at h
        split at h
        next hcond =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨c0, hplain⟩ := hcond
          have hm0 := List.mem_of_getElem? hl
          obtain ⟨b16, l16⟩ := regions_lt hm0
          obtain ⟨g1, g2⟩ := E.regionAt hm0
          have hlen := plain_sound hplain ρ H.facts
          rw [ev_sub, ev_const, RegionLen.ev_row H.entry len l16] at hlen
          have := ev_isConst (ρ := ρ) hc
          rw [ho, ev_sub, ev_var, H.entry base b16] at this
          refine ⟨by omega, ⟨"", 0, ?_⟩, by omega, by omega, fun k hk => ?_, fun x' r' n' m => ?_, Or.inr ⟨len, hm0, by omega⟩⟩
          · exact wordRuns_of_region hl
          · have := E.byte hm0 (cst.toNat + k) (by omega)
            rwa [← Nat.add_assoc] at this
          · have := E.outRegion m hm0
            omega
        next => simp at h

/-- A key the verifier has looked at speaks only of unknowns in use and of terms of the table. -/
theorem Key.ok_wf {n t : Nat} {k : Key} (h : k.ok n t = true) : k.wf n t := by
  cases k with
  | num r => show r.coeff.length ≤ n; simpa [Key.ok] using h
  | counter r => show r.coeff.length ≤ n; simpa [Key.ok] using h
  | words ids =>
    intro i mi
    have := List.all_eq_true.mp h i mi
    simpa using this
  | wbytes ids =>
    intro i mi
    have := List.all_eq_true.mp h i mi
    simpa using this
  | span r off len =>
    have : off.coeff.length ≤ n ∧ len.coeff.length ≤ n := by simpa [Key.ok] using h
    exact this

/-- The words whose bytes the account's `bytes_of` gives: each is below 2^32, and the bytes are theirs. -/
theorem ofWords_spec : ∀ {ws bs : List Val}, ofWords ws = some bs →
    ∃ nums : List Nat, ws = nums.map Val.word ∧ (∀ v ∈ nums, v < W32) ∧ bs = wordBytes nums
  | [], bs, h => by
    simp only [ofWords, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, (fun v m => nomatch m), rfl⟩
  | v :: rest, bs, h => by
    cases v with
    | word w =>
      simp only [ofWords] at h
      split at h
      next lt =>
        cases hr : ofWords rest with
        | none => simp [hr] at h
        | some bs' =>
          simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
          obtain ⟨nums, e1, e2, e3⟩ := ofWords_spec hr
          refine ⟨w :: nums, by simp [e1], ?_, by simp [wordBytes, e3]⟩
          intro v m
          rcases List.mem_cons.mp m with rfl | m
          · exact lt
          · exact e2 v m
      next => simp at h
    | _ => simp [ofWords] at h

/-- Bytes of memory that are the bytes of words, word by word: the list of them is `wordBytes` of the words. -/
theorem wordBytes_range (mem : Nat → Byte) : ∀ (ds : List Nat) (base : Nat),
    (∀ q, q < ds.length → ∀ b, b < 4 → mem (base + 4 * q + b) = ds.getD q 0 / 256 ^ b % 256) →
    (List.range (4 * ds.length)).map (fun k => Val.int (mem (base + k))) = wordBytes ds
  | [], base, _ => rfl
  | d :: rest, base, h => by
    have ih := wordBytes_range mem rest (base + 4) (fun q hq b hb => by
      have := h (q + 1) (by simp; omega) b hb
      rw [show base + 4 + 4 * q + b = base + 4 * (q + 1) + b by omega]
      simpa using this)
    have h0 := h 0 (by simp) 0 (by omega)
    have h1 := h 0 (by simp) 1 (by omega)
    have h2 := h 0 (by simp) 2 (by omega)
    have h3 := h 0 (by simp) 3 (by omega)
    simp only [List.getD_cons_zero, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.div_one, Nat.pow_one] at h0 h1 h2 h3
    have e : (fun i => Val.int (mem (base + (i + 4)))) = fun k => Val.int (mem (base + 4 + k)) := by
      funext k
      rw [show base + (k + 4) = base + 4 + k by omega]
    rw [show 4 * (d :: rest).length = 4 * rest.length + 4 by simp; omega, map_range_add4, e, ih]
    simp only [wordBytes, Nat.add_zero, h0, h1, h2, h3]

theorem getD_of_lt {α : Type} (l : List α) (d : α) {k : Nat} (h : k < l.length) : l.getD k d = l[k] := by
  simp [List.getD, List.getElem?_eq_getElem h]

theorem getD_mem {α : Type} (l : List α) (d : α) {k : Nat} (h : k < l.length) : l.getD k d ∈ l := by
  rw [getD_of_lt l d h]; exact List.getElem_mem h

/-! ## The names of the called function -/

/-- What `regionPart` has looked up: the part lies in one of this function's runs of bytes, at the address
the register holds, and is as long as the other register says. -/
theorem regionPart_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) {r b : Nat} {lenRow off n : Row} (hr : r < ctx.nreg)
    (h : regionPart ctx s r lenRow = some (b, off, n)) :
    ∃ lb, (b, lb) ∈ ctx.contract.regions ∧ n = lenRow ∧ 0 ≤ ev ρ off ∧ (st.reg r : Int) = s0.reg b + ev ρ off ∧
      ev ρ off + ev ρ lenRow ≤ lb.val s0 := by
  have _ := E
  unfold regionPart at h
  cases hf : findRegion (s.reg r) ctx.contract.regions 0 with
  | none => simp [hf] at h
  | some wh =>
    obtain ⟨k, o, base, len, rfl, _, hk, ho⟩ := findRegion_spec hf
    simp only [Nat.sub_zero] at hk
    simp only [hf, hk] at h
    split at h
    next hc =>
      obtain ⟨c1, c2⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨e1, e2, e3⟩ := h
      subst e1 e2 e3
      have hm := List.mem_of_getElem? hk
      obtain ⟨b16, l16⟩ := regions_lt hm
      have g1 := plain_sound c1 ρ H.facts
      have g2 := plain_sound c2 ρ H.facts
      rw [ev_sub, ev_add, RegionLen.ev_row H.entry len l16] at g2
      have hreg := H.reg r hr
      have hb := H.entry base b16
      have eo : ev ρ o = (st.reg r : Int) - s0.reg base := by rw [ho, ev_sub, ev_var, ← hreg, hb]
      exact ⟨len, hm, rfl, g1, by omega, by omega⟩
    next => simp at h

/-! ## Where a called function reads and writes -/

/-- What the called function writes: whole words of the area, from the stack pointer (`sp`) up where it is the frame; `A` is their address. -/
structure Target.Ok (ctx : Ctx) (s0 : State) (sp : Int) (t : Target) (A : Nat) : Prop where
  pos : 0 < t.n
  words : t.n % 4 = 0
  inside : ∀ k : Nat, k < t.n → t.a.inside ctx s0 (t.o + k)
  low : t.a = .frame → sp ≤ t.o
  addr : A = t.a.addr ctx s0 t.o

/-- Where `n` bytes at the address `A` lie that a called function is given to read: in a run that this function was given only to read, in its frame
from the stack pointer up, or in a run that it may read and write; and apart from what is written (`t`). -/
def Placed (ctx : Ctx) (s0 : State) (sp : Int) (t : Target) (A n : Nat) : Prop :=
  (∃ b l, (b, l) ∈ ctx.contract.regions ∧ s0.reg b ≤ A ∧ A + n ≤ s0.reg b + l.val s0) ∨
  (∃ x b m, (x, b, m) ∈ ctx.contract.fixeds ∧ s0.reg b ≤ A ∧ A + n ≤ s0.reg b + m) ∨
  (∃ c : Int, (A : Int) = s0.reg RSP + c ∧ sp ≤ c ∧ c + n ≤ 0 ∧ 0 < n ∧ t.apart .frame c n = true) ∨
  (∃ (w : Nat) (x : String) (b m : Nat) (c : Int), ctx.contract.outs[w]? = some (x, b, m) ∧ (x, b, m) ∈ ctx.contract.inouts ∧
    (A : Int) = s0.reg b + c ∧ 0 ≤ c ∧ c + n ≤ m ∧ t.apart (.out w) c n = true)

theorem Target.apart_iff {t : Target} {a : Area} {c : Int} {n : Nat} : t.apart a c n = true ↔ a ≠ t.a ∨ c + n ≤ t.o ∨ t.o + t.n ≤ c := by
  simp only [Target.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, ne_eq, or_assoc]

theorem Target.Ok.handed {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {sp : Int} {t : Target} {A rsp : Nat} (K : t.Ok ctx s0 sp A) (hr : (rsp : Int) = s0.reg RSP + sp) :
    Handed ctx s0 (ctx.contract.perm s0).write rsp A t.n := by
  obtain ⟨a, o, n⟩ := t
  obtain ⟨pos, _, ins, low, rfl⟩ := K
  dsimp only at pos ins low ⊢
  have i0 := ins 0 pos; have i1 := ins (n - 1) (by omega)
  rw [Int.ofNat_zero, Int.add_zero] at i0
  have ha := (E.addr i0).1
  cases a with
  | frame => have := low rfl; have := i1.2; simp only [Area.base] at ha; exact Or.inl ⟨by omega, by omega, pos⟩
  | out w =>
    obtain ⟨x, b, m, hw, h0, _⟩ := i0
    obtain ⟨x', b', m', hw', _, h1⟩ := i1
    rw [hw] at hw'; injection hw' with hw'; injection hw' with _ hw'; injection hw' with _ hm; subst hm
    simp only [Area.base, hw] at ha
    exact Handed.out E (List.mem_of_getElem? hw) (by omega) (by omega)

theorem Placed.handed {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {sp : Int} {t : Target} {A n rsp : Nat} (hr : (rsp : Int) = s0.reg RSP + sp)
    (h : Placed ctx s0 sp t A n) : Handed ctx s0 (ctx.contract.perm s0).read rsp A n := by
  rcases h with ⟨b, l, hm, h1, h2⟩ | ⟨x, b, m, hm, h1, h2⟩ | ⟨c, h1, h2, h3, hn, _⟩ | ⟨w, x, b, m, c, hw, hio, h1, h2, h3, _⟩
  · exact Handed.region E hm h1 h2
  · obtain ⟨g1, g2, _⟩ := E.fixedAt hm
    refine Or.inr ⟨by omega, by omega, fun y y1 y2 => ?_⟩
    simp only [Contract.perm, Contract.inFixed, Bool.or_eq_true]
    right; left
    exact List.any_eq_true.mpr ⟨(x, b, m), hm, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
  · exact Or.inl ⟨by omega, by omega, hn⟩
  · exact Handed.inout E hw hio (by omega) (by omega)

theorem Placed.apart {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {sp : Int} {t : Target} {A B n : Nat} (hs : -(ctx.contract.stackAt s0 : Int) ≤ sp) (K : t.Ok ctx s0 sp B)
    (h : Placed ctx s0 sp t A n) : A + n ≤ B ∨ B + t.n ≤ A := by
  obtain ⟨a, o, m⟩ := t
  obtain ⟨pos, _, ins, low, rfl⟩ := K
  dsimp only at pos ins low ⊢
  have i0 := ins 0 pos; have i1 := ins (m - 1) (by omega)
  rw [Int.ofNat_zero, Int.add_zero] at i0
  have ha := (E.addr i0).1
  have hst := E.stackAt
  cases a with
  | frame =>
    have := low rfl; have := i1.2; simp only [Area.base] at ha
    rcases h with ⟨b, l, hm, h1, h2⟩ | ⟨x, b, m, hm, h1, h2⟩ | ⟨c, h1, h2, h3, _, h4⟩ | ⟨w, x, b, m, c, hw, hio, h1, h2, h3, _⟩
    · have := (E.regionAt hm).2; omega
    · have := (E.fixedAt hm).2.1; omega
    · rcases Target.apart_iff.mp h4 with h4 | h4
      · exact absurd rfl h4
      · dsimp only at h4; omega
    · have := (E.outAt (List.mem_of_getElem? hw)).2; omega
  | out w =>
    obtain ⟨x0, b0, m0, hw0, h0, _⟩ := i0
    obtain ⟨x', b', m', hw', _, hl⟩ := i1
    rw [hw0] at hw'; injection hw' with hw'; injection hw' with _ hw'; injection hw' with _ hm; subst hm
    simp only [Area.base, hw0] at ha
    have mem0 := List.mem_of_getElem? hw0
    rcases h with ⟨b, l, hm, h1, h2⟩ | ⟨x, b, m, hm, h1, h2⟩ | ⟨c, h1, h2, h3, _, h4⟩ | ⟨w', x, b, m, c, hw, hio, h1, h2, h3, h4⟩
    · have := E.outRegion mem0 hm; omega
    · have := (E.fixedAt hm).2.2.2 _ _ _ mem0; omega
    · have := (E.outAt mem0).2; omega
    · by_cases e : w' = w
      · subst e
        rw [hw0] at hw; injection hw with hw; injection hw with _ hw; injection hw with e1 e2; subst e1 e2
        rcases Target.apart_iff.mp h4 with h4 | h4
        · exact absurd rfl h4
        · dsimp only at h4; omega
      · have := E.outOut hw hw0 e; omega

theorem bytes_list (mem : Nat → Byte) (A n : Nat) : Val.bytes ((List.range n).map fun k => (mem (A + k)).val) = .list ((List.range n).map fun k => Val.int (mem (A + k))) := by
  simp only [Val.bytes, List.map_map]; rfl

/-- The bytes of words that are known to stand at a place. -/
theorem words_bytes {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {T : Tab} (ext : Ext s.terms T.list)
    {a : Area} {o : Int} {n A : Nat} {ids : List Nat} (h : wordsAt s a o (n / 4) = some ids) (n4 : n % 4 = 0) (hA : 0 < n → A = a.addr ctx s0 o) :
    (∀ k : Nat, k < n → a.inside ctx s0 (o + k)) ∧ (List.range n).map (fun k => Val.int (st.mem (A + k))) = wordBytes (ids.map (den (inpOf ctx s0) ρ T.list)) := by
  obtain ⟨len, lt, hw⟩ := wordsAt_sound E H wf (n / 4) 0 h
  refine ⟨fun k hk => ?_, ?_⟩
  · have := (hw (k / 4) (by omega)).1 (k % 4) (by omega)
    rwa [show o + 4 * ((0 + k / 4 : Nat) : Int) + ((k % 4 : Nat) : Int) = o + (k : Int) by omega] at this
  have all := wordBytes_range st.mem (ids.map (den (inpOf ctx s0) ρ T.list)) A (fun q hq b hb => by
    rw [List.length_map] at hq
    obtain ⟨_, g⟩ := hw q (by omega)
    rw [Nat.zero_add] at g
    have i0 : a.inside ctx s0 o := by have := (hw 0 (by omega)).1 0 (by omega); simpa using this
    have hq' : q < (ids.map (den (inpOf ctx s0) ρ T.list)).length := by rw [List.length_map]; exact hq
    rw [getD_of_lt _ _ hq', List.getElem_map, den_ext wf.words.table ext (lt _ (List.getElem_mem hq)), ← getD_of_lt ids 0 hq, ← g,
      show o + 4 * (q : Int) = o + ((4 * q : Nat) : Int) by omega, E.addr_add i0, ← hA (by omega)]
    exact (load_byteAt_gen 4 _ b st.mem hb).symm)
  rw [List.length_map, len, show 4 * (n / 4) = n by omega] at all
  exact all

/-- The bytes of words that are known to stand at a place are what the called function finds there. -/
theorem words_found {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st s1 : State} {c : Contract} (N : Entered ctx s0 ρ s st c s1)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {T : Tab} (ext : Ext s.terms T.list) {a : Area} {o : Int} {n A : Nat} {ids : List Nat} (h : wordsAt s a o (n / 4) = some ids)
    (n4 : n % 4 = 0) (hA : 0 < n → A = a.addr ctx s0 o) (low : a = .frame → ∀ sp, s.sp = some sp → sp ≤ o) :
    (List.range n).map (fun k => Val.int (s1.mem (A + k))) = wordBytes (ids.map (den (inpOf ctx s0) ρ T.list)) := by
  obtain ⟨ins, all⟩ := words_bytes E H wf ext h n4 hA
  rw [← all]
  refine List.map_congr_left fun k hk => ?_
  have hk := List.mem_range.mp hk
  have i0 : a.inside ctx s0 o := by have := ins 0 (by omega); simpa using this
  have := N.mem a _ (ins k hk) fun ha sp hsp => by have := low ha sp hsp; omega
  rw [E.addr_add i0, ← hA (by omega)] at this
  rw [this]

theorem wordRun_given {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st s1 : State} {c : Contract} (N : Entered ctx s0 ρ s st c s1)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {sp : Int} (hsp : s.sp = some sp) {T : Tab} (ext : Ext s.terms T.list) {t : Target} {r n : Nat} {ids : List Nat} (hr : r ∈ c.argRegs)
    (h : wordRun ctx s t r n = some ids) :
    Placed ctx s0 sp t (s1.reg r) n ∧ (List.range n).map (fun k => Val.int (s1.mem (s1.reg r + k))) = wordBytes (ids.map (den (inpOf ctx s0) ρ T.list)) := by
  have hx := N.reg r hr
  unfold wordRun at h
  split at h
  · next o ids' hf =>
    split at h
    · next hap =>
      injection h with h; subst h
      obtain ⟨hfa, ⟨sp', hsp', h1⟩, h2, hn, h8, hw⟩ := frameRun_spec hf
      rw [hsp] at hsp'; injection hsp' with hsp'; subst hsp'
      have ecw := ev_isConst (ρ := ρ) hfa
      rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at ecw
      refine ⟨Or.inr (Or.inr (Or.inl ⟨o, by omega, h1, h2, hn, hap⟩)), words_found E N H wf ext hw (by omega) (fun _ => by simp only [Area.addr, Area.base]; omega) fun _ sp' h' => ?_⟩
      rw [hsp] at h'; injection h' with h'; omega
    · cases h
  · obtain ⟨⟨w, o, ids'⟩, hw, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · next hap =>
      injection h with h; subst h
      obtain ⟨hp, hio, hws⟩ := runWords_spec hw
      obtain ⟨x, b, size, hout, h0, h1, n4, pos, hev⟩ := outPart_spec hp
      have eb := H.entry b (outs_lt (List.mem_of_getElem? hout))
      rw [hev ρ, eb] at hx
      exact ⟨Or.inr (Or.inr (Or.inr ⟨w, x, b, size, o, hout, hio hout, hx, h0, h1, hap⟩)),
        words_found E N H wf ext hws n4 (fun _ => by simp only [Area.addr, Area.base, hout]; omega) nofun⟩
    · cases h

theorem regionPart_given {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st s1 : State} {c : Contract} (N : Entered ctx s0 ρ s st c s1)
    (H : Holds ctx s0 ρ s st) {T : List Node} {sp : Int} {t : Target} {r b len : Nat} {row off m : Row} (hr : r ∈ c.argRegs) (hlen : ev ρ row = len) (h : regionPart ctx s r row = some (b, off, m)) :
    Placed ctx s0 sp t (s1.reg r) len ∧ WDen ctx s0 ρ T (.span b off m) (.bytes ((List.range len).map fun k => (s1.mem (s1.reg r + k)).val)) := by
  obtain ⟨lb, hm, rfl, o0, hreg, fit⟩ := regionPart_sound E H (N.lt r hr) h
  have hx := (N.reg r hr).trans (H.reg r (N.lt r hr)).symm
  refine ⟨Or.inl ⟨b, lb, hm, by omega, by omega⟩, ?_⟩
  rw [bytes_list]
  have e : (List.range len).map (fun k => Val.int (s1.mem (s1.reg r + k))) = (List.range (ev ρ m).toNat).map fun k => Val.int (s0.mem (s0.reg b + (ev ρ off).toNat + k)) := by
    rw [hlen, Int.toNat_natCast]
    refine List.map_congr_left fun k hk => ?_
    have := List.mem_range.mp hk
    rw [show s1.reg r + k = s0.reg b + ((ev ρ off).toNat + k) by omega, N.run b lb hm _ (by omega), Nat.add_assoc]
  rw [e]; exact WDen.span b off m o0 (by omega)

theorem fixedPart_given {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st s1 : State} {c : Contract} (N : Entered ctx s0 ρ s st c s1)
    (H : Holds ctx s0 ρ s st) {T : List Node} {sp : Int} {t : Target} {r n j b o : Nat} (hr : r ∈ c.argRegs) (h : fixedPart ctx s r n = some (j, b, o)) :
    Placed ctx s0 sp t (s1.reg r) n ∧ WDen ctx s0 ρ T (.part b o n) (.bytes ((List.range n).map fun k => (s1.mem (s1.reg r + k)).val)) := by
  obtain ⟨hreg, _, _, _, small, _, hin⟩ := fixedPart_sound E H (N.lt r hr) h
  have hx := (N.reg r hr).trans (H.reg r (N.lt r hr)).symm
  have hx : s1.reg r = s0.reg b + o := by omega
  have same : ∀ k, k < n → s1.mem (s1.reg r + k) = s0.mem (s0.reg b + o + k) := fun k hk => by
    rw [hx, Nat.add_assoc]
    rcases hin with ⟨x0, n0, hm, fit⟩ | ⟨l, hm, fit⟩
    · exact N.fixed x0 b n0 hm _ (by omega)
    · exact N.run b l hm _ (by omega)
  refine ⟨?_, ?_⟩
  · rcases hin with ⟨x0, n0, hm, fit⟩ | ⟨l, hm, fit⟩
    · exact Or.inr (Or.inl ⟨x0, b, n0, hm, by omega, by omega⟩)
    · exact Or.inl ⟨b, l, hm, by omega, by omega⟩
  · rw [bytes_list, List.map_congr_left fun k hk => congrArg (fun x : Byte => Val.int x) (same k (List.mem_range.mp hk))]
    exact WDen.part b o n small

/-- **What a called function is given, on words.** Its names mean what they are in the state it starts in, and each run that it is given to read lies apart from what it writes. -/
theorem calleeW_given {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st s1 : State} {c : Contract} (N : Entered ctx s0 ρ s st c s1)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {sp : Int} (hsp : s.sp = some sp) {T : Tab} (ext : Ext s.terms T.list) {t : Target} {ids : List Nat} :
    ∀ (args : List (String × Kind)) (regs : List Nat) {env : List (String × WVal)}, (∀ r ∈ regs, r ∈ c.argRegs) →
      (∀ x r n, (x, r, n) ∈ inoutsIn args regs → (List.range n).map (fun k => Val.int (s1.mem (s1.reg r + k))) = wordBytes (ids.map (den (inpOf ctx s0) ρ T.list))) →
      calleeW ctx c s ids t args regs = some env →
      EnvDen ctx s0 ρ T.list env (envWIn c s1 args regs) ∧ (∀ r l, (r, l) ∈ regionsIn c args regs → Placed ctx s0 sp t (s1.reg r) (l.val s1)) ∧
        ∀ x r n, (x, r, n) ∈ fixedsIn args regs → Placed ctx s0 sp t (s1.reg r) n
  | [], _, env, _, _, h => by simp only [calleeW, Option.some.injEq] at h; subst h; simp [envWIn, EnvDen, regionsIn, fixedsIn]
  | _ :: _, [], env, _, _, h => by simp only [calleeW, Option.some.injEq] at h; subst h; simp [envWIn, EnvDen, regionsIn, fixedsIn]
  | (x, k) :: args, r :: regs, env, hr, hio, h => by
    have ih := fun {env'} => calleeW_given E N H wf hsp ext (t := t) (ids := ids) args regs (env := env') (fun r' m => hr r' (List.mem_cons_of_mem _ m))
      (fun x' r' n' m => hio x' r' n' (inoutsIn_tail (x, k) r m))
    have hr0 := hr r (List.mem_cons_self ..)
    have parts : ∀ {f : Option WVal} {env}, (f.bind fun v => (calleeW ctx c s ids t args regs).map ((x, v) :: ·)) = some env →
        ∃ v env', f = some v ∧ calleeW ctx c s ids t args regs = some env' ∧ env = (x, v) :: env' := fun {f env} h => by
      obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨env', he, h⟩ := Option.map_eq_some_iff.mp h
      exact ⟨v, env', hv, he, h.symm⟩
    have pick : ∀ {a b : Option WVal} {v}, (a <|> b) = some v → a = some v ∨ b = some v := fun {a b v} h => by cases a with | none => exact Or.inr h | some _ => exact Or.inl h
    have words : ∀ {n : Nat} {v : WVal}, (wordRun ctx s t r n).map WVal.wbytes = some v →
        Placed ctx s0 sp t (s1.reg r) n ∧ WDen ctx s0 ρ T.list v (.bytes ((List.range n).map fun k => (s1.mem (s1.reg r + k)).val)) := fun {n v} h => by
      obtain ⟨ids', hw, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨g1, g2⟩ := wordRun_given E N H wf hsp ext hr0 hw
      exact ⟨g1, by rw [bytes_list, g2]; exact WDen.wbytes ids'⟩
    have here : ∀ {l : RegionLen} {r' l'}, (r', l') ∈ (r, l) :: regionsIn c args regs → Placed ctx s0 sp t (s1.reg r) (l.val s1) →
        ((r', l') ∈ regionsIn c args regs → Placed ctx s0 sp t (s1.reg r') (l'.val s1)) → Placed ctx s0 sp t (s1.reg r') (l'.val s1) := fun {l r' l'} m h1 h2 => by
      rcases List.mem_cons.mp m with e | m
      · injection e with e1 e2; subst e1 e2; exact h1
      · exact h2 m
    cases k with
    | number =>
      obtain ⟨env', he, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨g1, g2, g3⟩ := ih he
      refine ⟨⟨rfl, ?_, g1⟩, g2, g3⟩
      have := WDen.num (ctx := ctx) (s0 := s0) (ρ := ρ) (T := T.list) (s.reg r)
      rwa [← N.reg r hr0] at this
    | fixed n =>
      obtain ⟨v, env', hv, he, rfl⟩ := parts h
      obtain ⟨g1, g2, g3⟩ := ih he
      have g : Placed ctx s0 sp t (s1.reg r) n ∧ WDen ctx s0 ρ T.list v (.bytes ((List.range n).map fun k => (s1.mem (s1.reg r + k)).val)) := by
        rcases pick hv with hv | hv
        · obtain ⟨⟨j, b, o⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hv
          exact fixedPart_given E N H hr0 hp
        · exact words hv
      refine ⟨⟨rfl, g.2, g1⟩, g2, fun x' r' n' m => ?_⟩
      rcases List.mem_cons.mp m with e | m
      · injection e with _ e; injection e with e1 e2; subst e1 e2; exact g.1
      · exact g3 x' r' n' m
    | bytes len =>
      simp only [calleeW] at h
      simp only [envWIn, regionsIn]
      split at h
      · next l hl =>
        rw [hl]
        obtain ⟨v, env', hv, he, rfl⟩ := parts h
        obtain ⟨g1, g2, g3⟩ := ih he
        obtain ⟨⟨b, off, m⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hv
        have g := regionPart_given (T := T.list) (sp := sp) (t := t) E N H hr0 (N.reg l (regOfIn_mem len c.args c.argRegs l hl)).symm hp
        exact ⟨⟨rfl, g.2, g1⟩, fun r' l' m => here m g.1 (g2 r' l'), g3⟩
      · next hl => rw [hl]; exact ih h
    | bytesConst n =>
      obtain ⟨v, env', hv, he, rfl⟩ := parts h
      obtain ⟨g1, g2, g3⟩ := ih he
      have g : Placed ctx s0 sp t (s1.reg r) n ∧ WDen ctx s0 ρ T.list v (.bytes ((List.range n).map fun k => (s1.mem (s1.reg r + k)).val)) := by
        rcases pick hv with hv | hv
        · obtain ⟨⟨b, off, m⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hv
          exact regionPart_given E N H hr0 (ev_const ..) hp
        · exact words hv
      exact ⟨⟨rfl, g.2, g1⟩, fun r' l' m => here (l := .const n) m g.1 (g2 r' l'), g3⟩
    | inout n =>
      obtain ⟨env', he, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨g1, g2, g3⟩ := ih he
      exact ⟨⟨rfl, by rw [bytes_list, hio x r n (by simp [inoutsIn])]; exact WDen.wbytes ids, g1⟩, g2, g3⟩
    | out n => exact ih h

/-- The terms put into the table for the parts handed over are words of runs. -/
theorem partNodes_inputs {ctx : Ctx} {s : Sym} : ∀ (args : List (String × Kind)) (regs : List Nat) (nd : Node),
    nd ∈ partNodes ctx s args regs → ∃ j k, nd = Node.input j k
  | [], _, nd, m => by simp [partNodes] at m
  | _ :: _, [], nd, m => by simp [partNodes] at m
  | (x, .fixed n) :: args, r :: regs, nd, m => by
    simp only [partNodes, List.mem_append] at m
    rcases m with m | m
    · split at m
      next j _ c _ =>
        split at m
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp m
          exact ⟨j, c / 4 + k, rfl⟩
        · simp at m
      next => simp at m
    · exact partNodes_inputs args regs nd m
  | (x, .number) :: args, r :: regs, nd, m => by simp only [partNodes] at m; exact partNodes_inputs args regs nd m
  | (x, .bytesConst _) :: args, r :: regs, nd, m => by simp only [partNodes] at m; exact partNodes_inputs args regs nd m
  | (x, .bytes len) :: args, r :: regs, nd, m => by simp only [partNodes] at m; exact partNodes_inputs args regs nd m
  | (x, .out n) :: args, r :: regs, nd, m => by simp only [partNodes] at m; exact partNodes_inputs args regs nd m
  | (x, .inout n) :: args, r :: regs, nd, m => by simp only [partNodes] at m; exact partNodes_inputs args regs nd m

/-- With words of runs put into it, the table is still one the verifier may hold, and has grown at most. -/
theorem inputs_table {s : Sym} (wf : WF ctx s) (nodes : List Node) (hn : ∀ nd ∈ nodes, ∃ j k, nd = Node.input j k) :
    Ext s.terms (termsOf intern nodes s.tab).2.list ∧ TableOk s.nvars (termsOf intern nodes s.tab).2.list := by
  obtain ⟨e, ok, _, _, _⟩ := termsOf_step (mk := intern) (val := fun nd => match nd with | .input _ _ => 0 | _ => 0)
    (inp := fun _ _ => 0) (ρ := fun _ => 0) (nv := s.nvars) (T0 := s.terms) nodes s.tab
    (fun a ma T _ okT => by
      obtain ⟨j, k, rfl⟩ := hn a ma
      exact input_step okT) (Ext.refl _) wf.words.ok
  exact ⟨e, ok⟩

/-! ## The state after the call -/

/-- The terms made for the words of the run the called function wrote, and the table with them. -/
def madeW (R : Nat) (s : Sym) (m : Nat) : List Nat × List Node :=
  ((termsOf wAtom ((List.range m).map fun k => Lin.var (s.nvars + R + k)) s.tab).1,
   (termsOf wAtom ((List.range m).map fun k => Lin.var (s.nvars + R + k)) s.tab).2.list)

/-- The table with the terms of the new words: it has grown at most, is one the verifier may hold with the
new unknowns in use, has one term a word, each in the table. -/
theorem madeW_table {ctx : Ctx} {s : Sym} (wf : WF ctx s) (R m : Nat) (inp : Nat → Nat → Nat) (ρ : Nat → Int) :
    Ext s.terms (madeW R s m).2 ∧ TableOk (s.nvars + R + m) (madeW R s m).2 ∧ (madeW R s m).1.length = m ∧
    (∀ i ∈ (madeW R s m).1, i < (madeW R s m).2.length) ∧
    ∀ k, k < m → den inp ρ (madeW R s m).2 ((madeW R s m).1.getD k 0) = (ev ρ (Lin.var (s.nvars + R + k)) % W32i).toNat := by
  obtain ⟨ext, ok, len, lt, dn⟩ := termsOf_step (mk := wAtom) (val := fun r => (ev ρ r % W32i).toNat)
    (inp := inp) (ρ := ρ) (nv := s.nvars + R + m) (T0 := s.terms)
    ((List.range m).map fun k => Lin.var (s.nvars + R + k)) s.tab
    (fun a ma T _ okT => wAtom_step okT (by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ma
      have := List.mem_range.mp hk
      exact bounded_var (by omega)))
    (Ext.refl _) (wf.words.ok.mono (by omega))
  refine ⟨ext, ok, ?_, lt, ?_⟩
  · have := len
    simp only [List.length_map, List.length_range] at this
    exact this
  · intro k hk
    have := dn k (by simpa using hk)
    simp only [List.getElem_map, List.getElem_range] at this
    exact this

/-- What a promise speaks of is among the words written. -/
theorem CallPromise.mem_of {α : Type} {p : CallPromise} {l : List α} {x : α} (h : x ∈ p.of l) : x ∈ l :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem CallPromise.of_map {α β : Type} (p : CallPromise) (f : α → β) (l : List α) : p.of (l.map f) = (p.of l).map f := by
  simp only [CallPromise.of, List.map_drop, List.map_take]

/-- The facts a call adds speak of unknowns in use and of terms in the table. -/
theorem promiseFacts_wf {ps : List CallPromise} {n t nv t' : Nat} {ids : List Nat} {b : Bool}
    (le : n ≤ nv) (let' : t ≤ t') (hkeys : ∀ p ∈ ps, ∀ k ∈ p.keys, k.wf n t) (lt : ∀ i ∈ ids, i < t') :
    ∀ k ∈ promiseFacts ps ids b, k.wf nv t' := by
  intro k mk
  obtain ⟨p, mp, rfl⟩ := List.mem_map.mp mk
  exact ⟨fun k' mk' => Key.wf_mono le let' (hkeys p mp k' mk'), fun i mi => lt i (CallPromise.mem_of mi)⟩

/-- What the promises of a call say of the words `nums` it has written: each definition gives of its things the words
the promise speaks of (or their bytes). -/
def PromisesSay (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (T : List Node) (ps : List CallPromise) (nums : List Nat) (bytes : Bool) : Prop :=
  ∀ p ∈ ps, ∃ d, findDef ctx.defs p.g = some d ∧ d.params.length = p.keys.length ∧
    Value ctx.defs (d.params.zip (p.keys.map (Key.val ctx s0 ρ T))) d.body
      (if bytes then .list (wordBytes (p.of nums)) else .list ((p.of nums).map Val.word))

/-- The facts a call adds are so, where the promises are and `ids` are the terms of the words written. -/
theorem promiseFacts_hold {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {T T' : List Node} {n : Nat} {ps : List CallPromise}
    {ids nums : List Nat} {bytes : Bool}
    (hkeys : ∀ p ∈ ps, ∀ k ∈ p.keys, k.wf n T.length) (a : Agree n ρ ρ') (hw : WFT T)
    (ha : ∀ (j : Nat) (r : Row), T[j]? = some (Node.atom r) → bounded n r) (e : Ext T T')
    (emap : ids.map (fun i => den (inpOf ctx s0) ρ' T' i) = nums)
    (hsay : PromisesSay ctx s0 ρ T ps nums bytes) :
    ∀ k ∈ promiseFacts ps ids bytes, k.holds ctx s0 ρ' T' := by
  intro k mk
  obtain ⟨p, mp, rfl⟩ := List.mem_map.mp mk
  have ekeys : p.keys.map (Key.val ctx s0 ρ' T') = p.keys.map (Key.val ctx s0 ρ T) :=
    List.map_congr_left fun k mk => Key.val_mono (hkeys p mp k mk) a hw ha e
  have eof : (p.of ids).map (fun i => den (inpOf ctx s0) ρ' T' i) = p.of nums := by rw [← CallPromise.of_map, emap]
  obtain ⟨d, hd, hlen, hval⟩ := hsay p mp
  refine ⟨d, hd, hlen, ?_⟩
  cases bytes
  · have e2 : (p.of ids).map (fun i => Val.word (den (inpOf ctx s0) ρ' T' i)) = (p.of nums).map Val.word := by
      rw [← eof, List.map_map]; rfl
    simpa [ekeys, e2] using hval
  · simpa [ekeys, eof] using hval

/-- What the unknowns are when `nums` are the values of those from `n` on. -/
def newWords (n : Nat) (ρ : Nat → Int) (nums : List Nat) : Nat → Int := fun k => if n ≤ k ∧ k < n + nums.length then (nums.getD (k - n) 0 : Int) else ρ k

theorem newWords_agree (n : Nat) (ρ : Nat → Int) (nums : List Nat) : Agree n ρ (newWords n ρ nums) := fun k hk => by
  show ρ k = if n ≤ k ∧ k < n + nums.length then (nums.getD (k - n) 0 : Int) else ρ k
  rw [if_neg (by omega)]

theorem newWords_at (n : Nat) (ρ : Nat → Int) (nums : List Nat) {k : Nat} (hk : k < nums.length) : newWords n ρ nums (n + k) = nums.getD k 0 := by
  show (if n ≤ n + k ∧ n + k < n + nums.length then (nums.getD (n + k - n) 0 : Int) else ρ (n + k)) = nums.getD k 0
  rw [if_pos (by omega), Nat.add_sub_cancel_left]

/-- New words are known, the numbers `nums`, and of them what the promises say: what the state said stays so. -/
theorem afterCallWords_sound {ctx : Ctx} {s0 : State} {ρ ρ1 : Nat → Int} {s : Sym} {st : State} (wf : WF ctx s) (c : Contract) (hm : c.regs = ctx.nreg) (sp : Int) (ag : Agree s.nvars ρ ρ1)
    (H : Holds ctx s0 ρ1 (s.afterCall c sp) st) {nums : List Nat} (hlt : ∀ v ∈ nums, v < W32) {ps : List CallPromise} (hkeys : ∀ p ∈ ps, ∀ k ∈ p.keys, k.wf s.nvars s.terms.length) {bytes : Bool}
    (hsay : PromisesSay ctx s0 ρ s.terms ps nums bytes) {m : Nat} (hlen : nums.length = m) :
    ∃ ρ', Agree (s.nvars + c.regs) ρ1 ρ' ∧ Holds ctx s0 ρ' (s.afterCallWords c sp m ps bytes).2 st ∧ WF ctx (s.afterCallWords c sp m ps bytes).2 ∧
      (s.afterCallWords c sp m ps bytes).1.length = m ∧ (∀ i ∈ (s.afterCallWords c sp m ps bytes).1, i < (s.afterCallWords c sp m ps bytes).2.terms.length) ∧
      (∀ k, k < m → den (inpOf ctx s0) ρ' (s.afterCallWords c sp m ps bytes).2.terms ((s.afterCallWords c sp m ps bytes).1.getD k 0) = nums.getD k 0) ∧
      Ext s.terms (s.afterCallWords c sp m ps bytes).2.terms := by
  have wt := afterCall_wf wf c hm sp
  have ag1 := newWords_agree (s.nvars + c.regs) ρ1 nums
  have C0 := Carried.unknowns H wt ag1 (Nat.le_add_right (s.nvars + c.regs) m)
  obtain ⟨ext, ok, len, lt, dn⟩ := madeW_table wf c.regs m (inpOf ctx s0) (newWords (s.nvars + c.regs) ρ1 nums)
  have C1 := Carried.terms C0.holds C0.wf (t' := (termsOf wAtom ((List.range m).map fun k => Lin.var (s.nvars + c.regs + k)) s.tab).2) ext ok
  have new : ∀ f ∈ ((List.range m).map fun k => ranged32 (s.nvars + c.regs + k)).flatten, ∃ k, k < m ∧ (f = Lin.var (s.nvars + c.regs + k) ∨ f = Lin.sub (Lin.const (W32i - 1)) (Lin.var (s.nvars + c.regs + k))) := fun f hf => by
    obtain ⟨l, hl, hf⟩ := List.mem_flatten.mp hf
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    exact ⟨k, List.mem_range.mp hk, by simpa [ranged32] using hf⟩
  have small : ∀ k, k < m → nums.getD k 0 < W32 := fun k hk => hlt _ (getD_mem _ _ (by omega))
  have H2 := C1.holds.more _ fun f hf => by
    obtain ⟨k, hk, hf⟩ := new f hf
    have := small k hk
    unfold W32 at this
    rcases hf with rfl | rfl
    · rw [holds_iff, ev_var, newWords_at _ _ _ (by omega)]; omega
    · rw [holds_iff, ev_sub, ev_const, ev_var, newWords_at _ _ _ (by omega)]; unfold W32i; omega
  have W2 := C1.wf.more _ fun f hf => by
    obtain ⟨k, hk, hf⟩ := new f hf
    have : s.nvars + c.regs + k < s.nvars + c.regs + m := by omega
    rcases hf with rfl | rfl
    · exact bounded_var this
    · exact bounded_sub (bounded_const _ _) (bounded_var this)
  have hden : ∀ k, k < m → den (inpOf ctx s0) (newWords (s.nvars + c.regs) ρ1 nums) (madeW c.regs s m).2 ((madeW c.regs s m).1.getD k 0) = nums.getD k 0 := fun k hk => by
    rw [dn k hk, ev_var, newWords_at _ _ _ (by omega)]
    have := small k hk
    unfold W32 at this
    unfold W32i
    omega
  have agree : Agree s.nvars ρ (newWords (s.nvars + c.regs) ρ1 nums) := Agree.trans (Nat.le_add_right _ _) ag ag1
  refine ⟨newWords (s.nvars + c.regs) ρ1 nums, ag1,
    { H2 with known := fun k mk => (List.mem_append.mp mk).elim (promiseFacts_hold (T := s.terms) hkeys agree wf.words.table wf.words.atoms ext ?_ hsay k) (H2.known k) },
    { W2 with known := fun k mk => (List.mem_append.mp mk).elim (promiseFacts_wf (Nat.le_trans (Nat.le_add_right _ c.regs) (Nat.le_add_right _ _)) ext.le hkeys lt k) (W2.known k), words := W2.words.mono rfl rfl (Nat.le_refl _) },
    len, lt, hden, ext⟩
  apply List.ext_getElem
  · rw [List.length_map]; exact len.trans hlen.symm
  · intro k h1 h2
    rw [List.length_map] at h1
    exact (List.getElem_map ..).trans ((congrArg (den _ _ _) (getD_of_lt _ 0 h1).symm).trans ((hden k (by omega)).trans (getD_of_lt _ 0 h2)))

/-- **What is so when a function has returned that wrote words for this one**: `plan` says where, what is promised of them, and what else is so. -/
theorem AtCall.wrote {ctx : Ctx} {p q : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} {c : Contract} {d : Nat} {entry : State} {sp : Int} (A : AtCall ctx q s0 ρ s st c d entry sp)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {plan : CallW} (tab : plan.tab = s.tab) {run : String} {r : Nat}
    (houts : c.outs = [(run, r, plan.t.n)]) (K : plan.t.Ok ctx s0 sp (entry.reg r)) (hkeys : ∀ p ∈ plan.promises, ∀ k ∈ p.keys, k.wf s.nvars s.terms.length)
    {s2 : State} (post : c.leaves ctx.defs entry s2 (st.reg RSP))
    (hsay : PromisesSay ctx s0 ρ s.terms plan.promises ((List.range (plan.t.n / 4)).map fun k => load s2.mem (entry.reg r + 4 * k) 4) plan.bytes)
    (hsays : ∀ y ∈ plan.says, y.wf s.nvars s.terms.length ∧ y.good ctx s0 ρ plan.t.o (plan.t.o + plan.t.n) ∧
      ∀ k : Nat, k < plan.t.n → y.so ctx s0 ρ s.terms plan.t.o (plan.t.o + k) (s2.mem (entry.reg r + k))) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (s.afterCallW c sp plan) s2 ∧ ρ' (s.nvars + c.retReg) = s2.reg c.retReg ∧
      s.nvars + c.regs ≤ (s.afterCallW c sp plan).nvars ∧ CallMarkEffect ctx s0 c entry ρ s ρ' (s.afterCallW c sp plan) := by
  have Hafter := A.after E H wf post
  obtain ⟨t, ps, tb, bytes, says⟩ := plan
  dsimp only at tab houts K hkeys hsay hsays
  subst tab
  obtain ⟨pos, n4, ins, low, addr⟩ := K
  have i0 : t.a.inside ctx s0 t.o := by have := ins 0 pos; rwa [Int.ofNat_zero, Int.add_zero] at this
  have add : ∀ k : Nat, t.a.addr ctx s0 (t.o + k) = entry.reg r + k := fun k => by rw [addr]; exact E.addr_add i0
  have outside : ∀ {x}, (∀ k : Nat, k < t.n → x ≠ t.a.addr ctx s0 (t.o + k)) → c.inOut entry x = false := fun {x} hx => by
    simp only [Contract.inOut, houts, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases g : entry.reg r ≤ x
    · right; intro g2; exact hx (x - entry.reg r) (by omega) (by rw [add]; omega)
    · exact Or.inl g
  -- the words, and what is known of them
  obtain ⟨ρ', ag', H1, W1, len, lt, hden, ext⟩ := afterCallWords_sound wf c A.enter.regs sp (afterRho_agree c.regs s.nvars ρ s2) Hafter
    (nums := (List.range (t.n / 4)).map fun k => load s2.mem (entry.reg r + 4 * k) 4)
    (fun v mv => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp mv; exact load_lt s2.mem _ 4) hkeys hsay (m := t.n / 4) (by simp)
  have ag : Agree s.nvars ρ ρ' := Agree.trans (Nat.le_add_right _ _) (afterRho_agree c.regs s.nvars ρ s2) ag'
  have hret' : ρ' (s.nvars + c.retReg) = s2.reg c.retReg := by
    have hr := (retReg_spec c).1
    rw [← ag' _ (by omega)]; exact afterRho_new c.regs s.nvars ρ s2 hr
  have hlen : ev ρ' (Lin.const (t.n : Int)) = t.n := ev_const ..
  have ins' : ∀ k : Nat, k < t.n → t.a.inside ctx s0 (ev ρ' (Lin.const t.o) + k) := fun k hk => by rw [ev_const]; exact ins k hk
  refine ⟨ρ', ⟨ag, Nat.le_trans (Nat.le_add_right _ c.regs) (Nat.le_add_right _ _), ?_, ?_⟩, hret', Nat.le_add_right _ _, fun m m' hm hc Mm => ?_⟩
  · refine Holds.write (mem := s2.mem) (n := t.n) E H1 hlen ins' (fun y hy => ?_) (fun y hy => ?_) (fun k hk y hy => ?_) (fun o m b hb all => ?_)
    · simp only [ev_const] at hy; simp [beforeWrites, outside hy]
    · rw [Piece.ev_hi]
      dsimp only
      rw [ev_const, ev_const]
      rcases List.mem_cons.mp hy with rfl | hy
      · trivial
      · exact Says.good_agree (hsays y hy).1 ag (hsays y hy).2.1
    · dsimp only
      rw [ev_const, add]
      rcases List.mem_cons.mp hy with rfl | hy
      · intro j hj
        have ek : ((t.o + (k : Int) - t.o) / 4).toNat = k / 4 := by omega
        have ek' : ((t.o + (k : Int) - t.o) % 4).toNat = k % 4 := by omega
        rw [ek] at hj
        have := hden (k / 4) (by omega)
        rw [List.getD_eq_getElem?_getD, hj, getD_of_lt _ _ (by simp; omega), List.getElem_map, List.getElem_range] at this
        rw [ek']
        show _ = den _ _ _ j / _ % _
        rw [show den (inpOf ctx s0) ρ' (s.afterCallWords c sp (t.n / 4) ps bytes).2.terms j = _ from this, load_byteAt_gen 4 _ (k % 4) s2.mem (by omega)]
        congr 2; omega
      · exact Says.so_mono (hsays y hy).1 ag wf.words.table wf.words.atoms ext ((hsays y hy).2.2 k hk)
    · change _ ∈ c.boundsAt t.o at hb
      unfold Contract.boundsAt at hb
      rw [houts] at hb
      dsimp only at hb
      obtain ⟨⟨x, k, size, bd⟩, hb', e⟩ := List.mem_filterMap.mp hb
      dsimp only at e
      split at e
      · next hk =>
        injection e with e; injection e with e1 e; injection e with e2 e3; subst e1 e2 e3
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
        obtain ⟨rfl, fit⟩ := hk
        rw [add]
        exact post.2.2.2.2.2.2.2.2.2.1 x k size bd hb' r t.n (by rw [houts]; exact List.mem_cons_self ..) fit
      · cases e
  · exact W1.write ⟨bounded_const .., bounded_const .., fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact lt
      · exact Says.wf_mono (Nat.le_trans (Nat.le_add_right _ c.regs) (Nat.le_add_right _ _)) ext.le (hsays y hy).1⟩
  · refine MemMarksOk.write (n := t.n) (m := fun x => if c.inOut entry x then m x else m' x) E H1 hlen ins' (fun y hy => ?_) (fun hq k hk => ?_)
      (A.marks E H wf ag rfl hm Mm)
    · simp only [ev_const] at hy; simp [outside hy]
    · dsimp only
      rw [ev_const]
      refine hc hq _ (A.inFrame _ (E.above_call A.here A.low A.le (ins k hk) fun ha => by have := low ha; omega)) ?_
      rw [add]
      simp only [Contract.inOut, houts, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq]; omega

/-! ## A call that writes words of the frame

The called function is given a part of this function's frame to write (and to read). After it, each word
of the part is a new unknown, and two words make the number of a cell of the frame. -/

/-- What `callPromise` has looked up. -/
theorem callPromise_spec {ctx : Ctx} {s : Sym} {T : Tab} {env : List (String × WVal)} {lo n : Nat} {g : String} {args : SExpr} {p : CallPromise}
    (h : callPromise ctx s T env lo n g args = .ok p) :
    own.contains g = false ∧ g ≠ "len" ∧ ∃ vs d keys, p = ⟨lo, n, g, keys⟩ ∧
      wevalList (weval ctx T { s with tab := T } WFUEL env) args = some vs ∧ findDef ctx.defs g = some d ∧
      flatKeys T (vs.map (byteNum ctx s)) = some keys ∧ (∀ k ∈ keys, k.wf s.nvars T.list.length) ∧ d.params.length = keys.length := by
  unfold callPromise at h
  split at h
  next => cases h
  next hg =>
    have hg' : own.contains g = false ∧ g ≠ "len" := by simpa using hg
    split at h
    next vs d hwl hfd =>
      split at h
      next keys hfk =>
        split at h
        next => cases h
        next hok =>
          split at h
          next hdl =>
            injection h with h
            have hok' : keys.all (Key.ok s.nvars T.list.length) = true := by rw [← Tab.size_eq_length]; simpa using hok
            exact ⟨hg'.1, hg'.2, vs, d, keys, h.symm, hwl, hfd, hfk, fun k mk => Key.ok_wf (List.all_eq_true.mp hok' k mk), by simpa using hdl⟩
          next => cases h
      next => cases h
    next => cases h

/-- What `callPromises` has looked up of its first clause, and of the others. -/
theorem callPromises_cons {ctx : Ctx} {s : Sym} {T : Tab} {env : List (String × WVal)} {n : Nat} {e : EnsureW} {es : List EnsureW} {ps : List CallPromise}
    (h : callPromises ctx s T env n (e :: es) = .ok ps) :
    ∃ g args p ps', ps = p :: ps' ∧ (e.first % 4 = 0 ∧ e.size n % 4 = 0 ∧ 0 < e.size n ∧ e.first + e.size n ≤ n) ∧
      e.value = .call "bytes_of" (.cons (.call g args) .nil) ∧
      callPromise ctx s T env (e.first / 4) (e.size n / 4) g args = .ok p ∧ callPromises ctx s T env n es = .ok ps' := by
  unfold callPromises at h
  split at h
  next => cases h
  next hr =>
    split at h
    next g args hv =>
      split at h
      next p ps' hp hps =>
        injection h with h
        have hr' : e.first % 4 = 0 ∧ e.size n % 4 = 0 ∧ ¬e.size n = 0 ∧ e.first + e.size n ≤ n := by simpa using hr
        exact ⟨g, args, p, ps', h.symm, ⟨hr'.1, hr'.2.1, by omega, hr'.2.2.2⟩, hv, hp, hps⟩
      next => cases h
      next => cases h
    next => cases h

/-- What the promises of a call are used with is in order. -/
theorem callPromises_wf {ctx : Ctx} {s : Sym} {T : Tab} {env : List (String × WVal)} {n : Nat} : ∀ {es : List EnsureW} {ps : List CallPromise},
    callPromises ctx s T env n es = .ok ps → ∀ p ∈ ps, ∀ k ∈ p.keys, k.wf s.nvars T.list.length
  | [], ps, h, p, mp => by
    simp only [callPromises] at h
    injection h with h
    subst h
    cases mp
  | e :: es, ps, h, p, mp => by
    obtain ⟨g, args, p0, ps', rfl, _, _, hp, hps⟩ := callPromises_cons h
    rcases List.mem_cons.mp mp with rfl | mp
    · obtain ⟨_, _, _, _, _, rfl, _, _, _, hk, _⟩ := callPromise_spec hp
      exact hk
    · exact callPromises_wf hps p mp

/-- An address in a run of a fixed count given to read is in no run given to write. -/
theorem fixed_notOut {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {x : String} {r n : Nat}
    (h : (x, r, n) ∈ ctx.contract.fixeds) {a : Nat} (h1 : s0.reg r ≤ a) (h2 : a < s0.reg r + n) :
    ctx.contract.inOut s0 a = false := by
  unfold Contract.inOut
  rw [List.any_eq_false]
  intro ⟨x', r', n'⟩ hm
  have := (E.fixed h).2.2.2 x' r' n' hm
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Bytes that are the bytes of words: four a word, each byte the word's. -/
theorem wordBytes_get : ∀ (nums : List Nat) (l : List Nat), l.map (fun (b : Nat) => Val.int b) = wordBytes nums →
    l.length = 4 * nums.length ∧ ∀ k, k < nums.length → ∀ bb, bb < 4 → l.getD (4 * k + bb) 0 = nums.getD k 0 / 256 ^ bb % 256
  | [], l, h => by
    cases l with
    | nil => exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | cons a l' => simp [wordBytes] at h
  | d :: rest, l, h => by
    match l, h with
    | [], h => simp [wordBytes] at h
    | [_], h => simp [wordBytes] at h
    | [_, _], h => simp [wordBytes] at h
    | [_, _, _], h => simp [wordBytes] at h
    | a :: b :: c :: e :: l', h =>
      simp only [wordBytes, List.map_cons, List.cons.injEq, Val.int.injEq] at h
      obtain ⟨ha, hb, hc, he, hl⟩ := h
      obtain ⟨len, hk⟩ := wordBytes_get rest l' hl
      refine ⟨by simp [len]; omega, ?_⟩
      intro k hk' bb hbb
      cases k with
      | zero =>
        match bb, hbb with
        | 0, _ => simp; omega
        | 1, _ => simp; omega
        | 2, _ => simp; omega
        | 3, _ => simp; omega
      | succ k =>
        have := hk k (by simpa using hk') bb hbb
        rw [show 4 * (k + 1) + bb = (4 * k + bb) + 1 + 1 + 1 + 1 by omega]
        simpa using this

/-- The bytes a function's contract says its run holds, where they are `bytes_of` of a use of a definition:
the definition, used with the values of the things there, gives words below 2^32, and the bytes are theirs. -/
theorem bytes_of_call {defs : List Def} {env : List (String × Val)} {g : String} {args : SExpr} {l : List Nat}
    (hown : own.contains g = false) (hlen : g ≠ "len")
    (hv : Value defs env (.call "bytes_of" (.cons (.call g args) .nil)) (.bytes l)) :
    ∃ (fuel : Nat) (as : List Val) (d : Def) (nums : List Nat), evalList (evalSpec defs fuel env) args = some as ∧
      findDef defs g = some d ∧ d.params.length = as.length ∧
      evalSpec defs fuel (d.params.zip as) d.body = some (.list (nums.map Val.word)) ∧
      (∀ v ∈ nums, v < W32) ∧ l.map (fun (b : Nat) => Val.int b) = wordBytes nums := by
  obtain ⟨fuel, hf⟩ := hv
  cases fuel with
  | zero => simp [evalSpec] at hf
  | succ f1 =>
    simp only [evalSpec, evalList] at hf
    cases h1 : evalSpec defs f1 env (.call g args) with
    | none => simp [h1] at hf
    | some v1 =>
      simp only [h1] at hf
      have o1 : own.contains "bytes_of" = true := by decide
      have o2 : ("bytes_of" == "len") = false := by decide
      simp only [o1, o2, Bool.false_eq_true, ↓reduceIte] at hf
      cases v1 with
      | list ws =>
        cases ho : ofWords ws with
        | none => simp [builtin, ho] at hf
        | some bs =>
          simp [builtin, ho, Val.bytes] at hf
          obtain ⟨nums, e1, e2, e3⟩ := ofWords_spec ho
          subst e1
          cases f1 with
          | zero => simp [evalSpec] at h1
          | succ f2 =>
            simp only [evalSpec] at h1
            cases ha : evalList (evalSpec defs f2 env) args with
            | none => simp [ha] at h1
            | some as =>
              have hl : (g == "len") = false := by simpa using hlen
              simp only [ha, hl, hown, Bool.false_eq_true, ↓reduceIte] at h1
              cases hd : findDef defs g with
              | none => simp [hd] at h1
              | some d =>
                simp only [hd] at h1
                split at h1
                next hp =>
                  exact ⟨f2, as, d, nums, ha, rfl, by simpa using hp, h1, e2, by rw [← hf, e3]⟩
                next => simp at h1
      | _ => simp [builtin] at hf

/-- A byte of four that are all bytes: the byte at its place of the number the four are. -/
theorem load4_byteAt (mem : Nat → Byte) (a bb : Nat) (hbb : bb < 4) (h : ∀ k, k < 4 → (mem (a + k)).val < 256) :
    load mem a 4 / 256 ^ bb % 256 = mem (a + bb) := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  rw [Nat.add_zero] at h0
  rw [load4]
  have e2 : a + 1 + 1 = a + 2 := by omega
  have e3 : a + 1 + 1 + 1 = a + 3 := by omega
  rw [e3, e2]
  have hbb' : bb = 0 ∨ bb = 1 ∨ bb = 2 ∨ bb = 3 := by omega
  rcases hbb' with rfl | rfl | rfl | rfl
  · simp only [Nat.pow_zero, Nat.div_one, Nat.add_zero]; omega
  · simp only [Nat.pow_one]; omega
  · rw [show (256 : Nat) ^ 2 = 65536 from rfl]; omega
  · rw [show (256 : Nat) ^ 3 = 16777216 from rfl]; omega

private theorem nums_eq_of_bytes {mem : Nat → Byte} {base n : Nat} {nums l : List Nat}
    (hn4 : n % 4 = 0) (hnums : nums.length = n / 4) (hlt : ∀ v ∈ nums, v < W32)
    (hlb : l.map (fun (b : Nat) => Val.int b) = wordBytes nums) (hll : l.length = n)
    (hlm : ∀ k (hk : k < n), (mem (base + k)).val = l[k]'(hll ▸ hk)) :
    nums = (List.range (n / 4)).map fun k => load mem (base + 4 * k) 4 := by
  obtain ⟨hl4, hlget⟩ := wordBytes_get nums l hlb
  apply List.ext_getElem
  · simp [hnums]
  · intro k h1 h2
    have hk : k < n / 4 := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    have hlt_k : nums[k] < 4294967296 := hlt nums[k] (List.getElem_mem h1)
    symm
    apply load4_of_bytes mem (base + 4 * k) nums[k] hlt_k
    intro bb hbb
    have hlt' : 4 * k + bb < l.length := by omega
    have hm := hlm (4 * k + bb) (by omega)
    rw [show base + (4 * k + bb) = base + 4 * k + bb by omega] at hm
    rw [hm, ← getD_of_lt l 0 hlt', hlget k (by omega) bb hbb, getD_of_lt nums 0 h1]

/-- The things a definition is used with, as the evaluator gives them, are what the keys found for them stand for. -/
theorem args_keys {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} {T : Tab} {env : List (String × WVal)} {env' : List (String × Val)} {args : SExpr} {vs : List WVal} {keys : List Key}
    (HT : Holds ctx s0 ρ { s with tab := T } st) (wfT : WF ctx { s with tab := T }) (henv : EnvDen ctx s0 ρ T.list env env')
    (hwl : wevalList (weval ctx T { s with tab := T } WFUEL env) args = some vs) (hfk : flatKeys T (vs.map (byteNum ctx s)) = some keys)
    {f2 : Nat} {as : List Val} (has : evalList (evalSpec ctx.defs f2 env') args = some as) : as = keys.map (Key.val ctx s0 ρ T.list) := by
  obtain ⟨B, hB⟩ := held_bound HT
  obtain ⟨as', eas, das⟩ := wevalList_sound (ev' := evalSpec ctx.defs (WFUEL + B) env')
    (fun e' v' hv' => weval_sound HT wfT hB WFUEL env _ e' v' hv' henv) args vs hwl
  have a1 := evalList_mono (ev' := evalSpec ctx.defs (max f2 (WFUEL + B)) env') (fun a v hh => evalSpec_mono ctx.defs f2 hh _ (Nat.le_max_left _ _)) args has
  have a2 := evalList_mono (ev' := evalSpec ctx.defs (max f2 (WFUEL + B)) env') (fun a v hh => evalSpec_mono ctx.defs (WFUEL + B) hh _ (Nat.le_max_right _ _)) args eas
  rw [a1] at a2; injection a2 with a2
  rw [a2]; exact flatKeys_den wfT (byteNums_sound HT das) hfk

/-- Of one clause of the called function's contract, `bytes_of (g args)`: `l` being the bytes it gives, they are those of
some words, and those words are what `g` gives of the things `keys` stands for. -/
theorem postW_plain {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} {c : Contract} {s1 : State}
    {T : Tab} {g : String} {keys : List Key} {env : List (String × WVal)} {args : SExpr} {vs : List WVal} {d : Def} {n : Nat} {l : List Nat}
    (HT : Holds ctx s0 ρ { s with tab := T } st) (wfT : WF ctx { s with tab := T })
    (henv : EnvDen ctx s0 ρ T.list env (c.envW s1))
    (hown : own.contains g = false) (hglen : g ≠ "len")
    (hwl : wevalList (weval ctx T { s with tab := T } WFUEL env) args = some vs)
    (hfd : findDef ctx.defs g = some d) (hfk : flatKeys T (vs.map (byteNum ctx s)) = some keys)
    (hll : l.length = n) (hn4 : n % 4 = 0)
    (hval : Value ctx.defs (c.envW s1) (.call "bytes_of" (.cons (.call g args) .nil)) (.bytes l)) :
    ∃ nums : List Nat, nums.length = n / 4 ∧ (∀ v ∈ nums, v < W32) ∧
      l.map (fun (b : Nat) => Val.int b) = wordBytes nums ∧
      Value ctx.defs (d.params.zip (keys.map (Key.val ctx s0 ρ T.list))) d.body (.list (nums.map Val.word)) := by
  obtain ⟨f2, as2, d2, nums, ha2, hd2, hlen2, hev2, hlt, hlb⟩ := bytes_of_call hown hglen hval
  rw [hfd] at hd2; injection hd2 with hd2; subst hd2
  obtain ⟨hl4, _⟩ := wordBytes_get nums l hlb
  exact ⟨nums, by omega, hlt, hlb, f2, by rw [← args_keys HT wfT henv hwl hfk ha2]; exact hev2⟩

/-- **What the clauses of the called function's contract say of the words it has written.** The run it writes begins at
the address in `r` and memory then holds the words `nums` there. Of each promise: its definition gives of its things
the words it speaks of. -/
theorem promises_say {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} {c : Contract} {s1 s2 : State}
    {T : Tab} {env : List (String × WVal)} {run : String} {r n : Nat} {nums : List Nat}
    (HT : Holds ctx s0 ρ { s with tab := T } st) (wfT : WF ctx { s with tab := T }) (henv : EnvDen ctx s0 ρ T.list env (c.envW s1))
    (houts : c.outs = [(run, r, n)])
    (hnums : nums = (List.range (n / 4)).map fun k => load s2.mem (s1.reg r + 4 * k) 4) :
    ∀ {es : List EnsureW} {ps : List CallPromise}, callPromises ctx s T env n es = .ok ps → (∀ e ∈ es, e.holds c ctx.defs s1 s2) →
      ∀ p ∈ ps, ∃ d, findDef ctx.defs p.g = some d ∧ d.params.length = p.keys.length ∧
        Value ctx.defs (d.params.zip (p.keys.map (Key.val ctx s0 ρ T.list))) d.body (.list ((p.of nums).map Val.word))
  | [], ps, h, _, p, mp => by
    simp only [callPromises] at h
    injection h with h
    subst h
    cases mp
  | e :: es, ps, h, hes, p, mp => by
    obtain ⟨g, args, p0, ps', rfl, ⟨hf4, hs4, _, hfit⟩, hv, hp, hps⟩ := callPromises_cons h
    rcases List.mem_cons.mp mp with rfl | mp
    · obtain ⟨hown, hglen, vs, d, keys, rfl, hwl, hfd, hfk, _, hdl⟩ := callPromise_spec hp
      obtain ⟨r_, n_, l, hrm, hval, hll, _, hlm⟩ := hes e (List.mem_cons_self ..)
      rw [houts] at hrm
      simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hrm
      obtain ⟨_, rfl, rfl⟩ := hrm
      rw [hv] at hval
      obtain ⟨nums', hnums', hlt', hlb', hv'⟩ := postW_plain HT wfT henv hown hglen hwl hfd hfk hll hs4 hval
      refine ⟨d, hfd, hdl, ?_⟩
      have heq : nums' = CallPromise.of ⟨e.first / 4, e.size n_ / 4, g, keys⟩ nums := by
        rw [nums_eq_of_bytes hs4 hnums' hlt' hlb' hll (fun k hk => hlm k (by omega)), hnums]
        apply List.ext_getElem
        · simp only [CallPromise.of, List.length_map, List.length_range, List.length_take, List.length_drop]; omega
        · intro k h1 h2
          simp only [CallPromise.of, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
          congr 1
          omega
      rw [← heq]
      exact hv'
    · exact promises_say HT wfT henv houts hnums hps (fun e' m => hes e' (List.mem_cons_of_mem _ m)) p mp

/-- What a call of a function that writes a run may be taken by: shown from where the runs lie. (`fixeds`: also where there are none.) -/
theorem AtCall.preW {ctx : Ctx} {p q : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} {c : Contract} {d : Nat} {entry : State} {sp : Int} (A : AtCall ctx q s0 ρ s st c d entry sp)
    (H : Holds ctx s0 ρ s st) (hq : q.fits) {items rest : Items} (hbounds : callBoundsOk s c items = .ok ((), rest))
    {t : Target} {run : String} {r : Nat} (houts : c.outs = [(run, r, t.n)]) (K : t.Ok ctx s0 sp (entry.reg r))
    (hio : c.inouts = [] ∨ c.inouts = [(run, r, t.n)] ∧ Handed ctx s0 (ctx.contract.perm s0).read (st.reg RSP) (entry.reg r) t.n)
    (regions : ∀ r l, (r, l) ∈ c.regions → Placed ctx s0 sp t (entry.reg r) (l.val entry))
    (fixeds : ∀ x r n, (x, r, n) ∈ c.fixeds → Placed ctx s0 sp t (entry.reg r) n) :
    c.pre q entry ∧ (∀ a, (c.perm entry).read a = true → (ctx.contract.perm s0).read a = true) ∧
    (∀ a, (c.perm entry).write a = true → (ctx.contract.perm s0).write a = true) := by
  have hs : -(ctx.contract.stackAt s0 : Int) ≤ sp := by have := A.low; omega
  have single : ∀ {x r' m}, (x, r', m) ∈ c.outs → r' = r ∧ m = t.n := fun {x r' m} hm => by
    rw [houts, List.mem_singleton] at hm; injection hm with _ hm; injection hm with h1 h2; exact ⟨h1, h2⟩
  refine A.pre E H hq hbounds (fun r l m => (regions r l m).handed E A.here) (fun x r n m => (fixeds x r n m).handed E A.here) (fun x r' m hm => ?_)
    (fun x r' m hm => by obtain ⟨rfl, rfl⟩ := single hm; exact K.handed E A.here) (by rw [houts]; exact List.pairwise_singleton _ _)
    (fun x r' m hm r'' l m' => by obtain ⟨rfl, rfl⟩ := single hm; exact ((regions r'' l m').apart E hs K).symm)
    (fun x r' n m x' r'' n' m' => by obtain ⟨rfl, rfl⟩ := single m'; exact (fixeds x r' n m).apart E hs K)
  rcases hio with hio | ⟨hio, h⟩
  · rw [hio] at hm; cases hm
  · rw [hio, List.mem_singleton] at hm; injection hm with _ hm; injection hm with h1 h2; subst h1 h2; exact h

theorem frameFill_shape (cw : Int) : ∀ (count k : Nat) (s : Sym), (frameFill s cw count k).2.shape = s.shape
  | 0, _, _ => rfl
  | count + 1, k, s => by
    unfold frameFill
    split
    · exact frameFill_shape cw count (k + 1) s
    · exact frameFill_shape cw count (k + 1) _

/-- Where a called function writes, and the words that it finds there (`e`: the state in which it starts). -/
theorem wordTarget_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s s1 : Sym} {st e : State} {c : Contract} {sp : Int} {rsp : Nat} {given : Bool} {r n : Nat} {t : Target} {ids : List Nat}
    (N : Entered ctx s0 ρ s st c e) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hsp : s.sp = some sp) (low : -(ctx.contract.stackAt s0 : Int) ≤ sp) (hrsp : (rsp : Int) = s0.reg RSP + sp) (hr : r ∈ c.argRegs)
    (h : wordTarget ctx s sp given r n = .ok (t, ids, s1)) :
    t.n = n ∧ t.Ok ctx s0 sp (e.reg r) ∧ (∃ ρ', Carried ctx s0 ρ s ρ' s1 st ∧ (∃ nv tab, s1 = { s with nvars := nv, tab := tab }) ∧
      (given = true → ∀ {T : Tab}, Ext s1.terms T.list → (List.range n).map (fun k => Val.int (e.mem (e.reg r + k))) = wordBytes (ids.map (den (inpOf ctx s0) ρ' T.list)))) ∧
    (given = true → Handed ctx s0 (ctx.contract.perm s0).read rsp (e.reg r) n) := by
  have hx := N.reg r hr
  unfold wordTarget at h
  split at h
  · next o hfa =>
    split at h
    · next hc =>
      obtain ⟨h1, h2, h8, pos⟩ := hc
      injection h with h; injection h with e1 h; injection h with e2 e3; subst e1 e2 e3
      have ecw := ev_isConst (ρ := ρ) hfa
      rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at ecw
      have hst := E.stackAt
      have ad : e.reg r = Area.frame.addr ctx s0 o := by simp only [Area.addr, Area.base]; omega
      have ins : ∀ k : Nat, k < n → Area.frame.inside ctx s0 (o + k) := fun k hk => ⟨by omega, by omega⟩
      have i0 : Area.frame.inside ctx s0 o := ⟨by omega, by omega⟩
      refine ⟨rfl, ⟨pos, by show n % 4 = 0; omega, ins, fun _ => h1, ad⟩, ?_, fun _ => Or.inl ⟨by omega, by omega, pos⟩⟩
      obtain ⟨ρ', C, _, same, len, g⟩ := frameFill_sound E o (n / 4) 0 H wf
      refine ⟨ρ', C, same, fun _ {T} ext => ?_⟩
      have all := wordBytes_range e.mem ((frameFill s o (n / 4) 0).1.map (den (inpOf ctx s0) ρ' T.list)) (e.reg r) (fun q hq b hb => by
        rw [List.length_map] at hq
        obtain ⟨lt, g⟩ := g q (by omega)
        rw [Nat.zero_add] at g
        have hq' : q < ((frameFill s o (n / 4) 0).1.map (den (inpOf ctx s0) ρ' T.list)).length := by rw [List.length_map]; exact hq
        have hm := N.mem .frame _ (ins (4 * q + b) (by omega)) fun _ sp' h' => by rw [hsp] at h'; injection h' with h'; omega
        rw [E.addr_add i0, ← ad, ← Nat.add_assoc] at hm
        rw [getD_of_lt _ _ hq', List.getElem_map, ← getD_of_lt _ 0 hq, den_ext C.wf.words.table ext lt, ← g, show o + 4 * (q : Int) = o + ((4 * q : Nat) : Int) by omega, E.addr_add i0, ← ad, hm]
        exact (load_byteAt_gen 4 _ b st.mem hb).symm)
      rw [List.length_map, len, show 4 * (n / 4) = n by omega] at all
      exact all
    · cases h
  · split at h
    · next w o ids' hf =>
      injection h with h; injection h with e1 h; injection h with e2 e3; subst e1 e2 e3
      have hp : outPart ctx s r n = some (w, o) ∧ (given = true → runWords ctx s r n = some (w, o, ids')) := by
        cases given with
        | true => simp only [↓reduceIte] at hf; exact ⟨(runWords_spec hf).1, fun _ => hf⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hf
          obtain ⟨⟨w', o'⟩, hp, e⟩ := Option.map_eq_some_iff.mp hf
          injection e with e1 e; injection e with e2 e3; subst e1 e2
          exact ⟨hp, nofun⟩
      obtain ⟨x, b, size, hout, h0, h1, n4, pos, hev⟩ := outPart_spec hp.1
      rw [hev ρ, H.entry b (outs_lt (List.mem_of_getElem? hout))] at hx
      have ad : e.reg r = (Area.out w).addr ctx s0 o := by simp only [Area.addr, Area.base, hout]; omega
      refine ⟨rfl, ⟨pos, n4, fun k hk => ⟨x, b, size, hout, by dsimp only at hk ⊢; omega, by dsimp only at hk ⊢; omega⟩, nofun, ad⟩, ⟨ρ, Carried.here H wf, ⟨_, _, rfl⟩, fun hg {T} ext => ?_⟩, fun hg => ?_⟩
      · exact words_found E N H wf ext (runWords_spec (hp.2 hg)).2.2 n4 (fun _ => ad) nofun
      · exact Handed.inout E hout ((runWords_spec (hp.2 hg)).2.1 hout) (by omega) (by omega)
    · cases h

/-! ## Eight bytes of a number stored as two words of a run -/

theorem callW_spec {ctx : Ctx} {s : Sym} {c : Contract} {t : Target} {ids : List Nat} {plan : CallW} (h : callW ctx s c t ids = .ok plan) :
    ∃ env, calleeW ctx c s ids t c.args c.argRegs = some env ∧ plan.t = t ∧ plan.bytes = false ∧ plan.says = [] ∧
      plan.tab = (termsOf intern (partNodes ctx s c.args c.argRegs) s.tab).2 ∧ callPromises ctx s plan.tab env t.n c.ensuresW = .ok plan.promises ∧
      ∀ p ∈ plan.promises, ∀ k ∈ p.keys, k.wf s.nvars plan.tab.list.length := by
  unfold callW at h
  dsimp only at h
  split at h
  · cases h
  · next env he =>
    split at h
    · next ps hps => injection h with h; subst h; exact ⟨env, he, rfl, rfl, rfl, rfl, hps, callPromises_wf hps⟩
    · cases h

/-- **A call, by contract, of a function that writes a run of words for its caller**, into a run or into the frame. -/
theorem symCallW'_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s' : Sym} {c : Contract}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symCallW' ctx s c items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {q : Program} (hq : q.fits) {d : Nat} {entry : State} (W : Enter ctx q s0 st c d entry) (X : CallExtra ctx s0 st c d entry) :
    CallTaken ctx q s0 ρ s st c d entry s' := by
  unfold symCallW' at h
  cases hsp : s.sp with
  | none => simp only [hsp] at h; exact (refuse_ok h).elim
  | some sp =>
  rcases houts : c.outs with _ | ⟨⟨run, r, n⟩, _ | ⟨o2, more⟩⟩
  · simp only [hsp, houts] at h; exact (refuse_ok h).elim
  · simp only [hsp, houts] at h
    split at h
    · exact (refuse_ok h).elim
    next hsame =>
    obtain ⟨⟨himp, _⟩, _⟩ : ((¬c.inouts = [(run, r, n)] → c.inouts = []) ∧ ¬c.ensuresW = []) ∧ ∀ e ∈ c.ensuresW, e.run = run := by simpa using hsame
    have A := atCall E H hsp W X
    have hr : r ∈ c.argRegs := outsIn_mem c.args c.argRegs run r n (show (run, r, n) ∈ c.outs by rw [houts]; exact List.mem_cons_self ..)
    cases ht : wordTarget ctx s sp (c.inouts == [(run, r, n)]) r n with
    | error what => simp only [ht] at h; exact (refuse_ok h).elim
    | ok x =>
    obtain ⟨t, ids, s1⟩ := x
    simp only [ht] at h
    cases hplan : callW ctx s1 c t ids with
    | error what => simp only [hplan] at h; exact (refuse_ok h).elim
    | ok plan =>
    simp only [hplan] at h
    obtain ⟨_, _, hbounds, h⟩ := V.bind_ok h
    have hs' := V.pure_ok h; injection hs' with hs' _; subst hs'
    obtain ⟨tn, K, ⟨ρ1, C1, same, found⟩, reads⟩ := wordTarget_sound E A.entered H wf hsp (by have := A.low; omega) A.here hr ht
    subst tn
    obtain ⟨env, hce, et, eb, es, eT, hps, hkeys⟩ := callW_spec hplan
    have hsp1 : s1.sp = some sp := by obtain ⟨_, _, e⟩ := same; rw [e]; exact hsp
    have shape : ({ s1 with tab := plan.tab } : Sym).shape = s.shape := by obtain ⟨_, _, e⟩ := same; rw [e]; rfl
    have A1 := atCall E C1.holds hsp1 W X
    obtain ⟨extT, okT⟩ := inputs_table C1.wf (partNodes ctx s1 c.args c.argRegs) (partNodes_inputs c.args c.argRegs)
    rw [← eT] at extT okT
    have CT := Carried.terms C1.holds C1.wf extT okT
    have A2 := atCall E CT.holds (show ({ s1 with tab := plan.tab } : Sym).sp = some sp from hsp1) W X
    obtain ⟨henv, hregions, hfixeds⟩ := calleeW_given E A1.entered C1.holds C1.wf hsp1 extT c.args c.argRegs (fun _ m => m) (fun x' r' n' m => by
      have m : (x', r', n') ∈ c.inouts := m
      by_cases hio : c.inouts = [(run, r, t.n)]
      · rw [hio, List.mem_singleton] at m; injection m with _ m; injection m with e1 e2; subst e1 e2
        exact found (by rw [hio]; simp) extT
      · rw [himp hio] at m; cases m) hce
    obtain ⟨pre, read, write⟩ := A1.preW E C1.holds hq hbounds houts K (by
      by_cases hio : c.inouts = [(run, r, t.n)]
      · exact Or.inr ⟨hio, reads (by rw [hio]; simp)⟩
      · exact Or.inl (himp hio)) hregions hfixeds
    refine CallTaken.before (s1 := { s1 with tab := plan.tab }) (ρ1 := ρ1) ⟨A.slot, A.writeSlot E, pre, read, write, fun s2 post => ?_⟩ (C1.then CT) wf shape
    obtain ⟨ρ2, C2, _, _, marks⟩ := A2.wrote E CT.holds CT.wf (plan := plan) rfl (by rw [et]; exact houts) (by rw [et]; exact K) hkeys post
      (by rw [eb, et]; exact fun p' mp => promises_say CT.holds CT.wf henv houts rfl hps post.2.2.2.2.2.2.1.2 p' mp) (by rw [es]; nofun)
    exact ⟨ρ2, C2, marks⟩
  · simp only [hsp, houts] at h; exact (refuse_ok h).elim

theorem callTouch_shape (ctx : Ctx) (s : Sym) (c : Contract) : (callTouch ctx s c).shape = s.shape := by
  unfold callTouch
  induction List.range ctx.contract.outs.length generalizing s with
  | nil => rfl
  | cons w more ih => rw [List.foldl_cons, ih]; exact Sym.touch_shape ctx s w

theorem callTouch_reg (ctx : Ctx) (s : Sym) (c : Contract) : (callTouch ctx s c).reg = s.reg := by
  unfold callTouch
  induction List.range ctx.contract.outs.length generalizing s with
  | nil => rfl
  | cons w more ih =>
    rw [List.foldl_cons, ih]
    unfold Sym.touch
    split
    · rfl
    · exact Sym.touchThese_reg _ _ _

theorem callTouch_carried {ctx : Ctx} {s0 : State} {st : State} (c : Contract) {ρ : Nat → Int} {s : Sym} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (callTouch ctx s c) st := by
  unfold callTouch
  induction List.range ctx.contract.outs.length generalizing s ρ with
  | nil => exact ⟨ρ, Carried.here H wf⟩
  | cons w more ih =>
    obtain ⟨ρ1, C, _⟩ := Sym.touch_sound H wf w
    obtain ⟨ρ2, C2⟩ := ih C.holds C.wf
    exact ⟨ρ2, C.then C2⟩

/-- Before such a call the words of the runs and of the parts of the frame are put into the table. -/
theorem CallTaken.touched {ctx : Ctx} {q : Program} {s0 : State} {ρ : Nat → Int} {s s' : Sym} {st : State} {c : Contract} {d : Nat} {entry : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (h : ∀ {ρ1}, Holds ctx s0 ρ1 (callFrameTouch (callTouch ctx s c) c) st → WF ctx (callFrameTouch (callTouch ctx s c) c) →
      CallTaken ctx q s0 ρ1 (callFrameTouch (callTouch ctx s c) c) st c d entry s') :
    CallTaken ctx q s0 ρ s st c d entry s' := by
  obtain ⟨ρ1, T⟩ := callTouch_carried c H wf
  obtain ⟨ρ2, G⟩ := callFrameTouch_carried c T.holds T.wf
  exact (h G.holds G.wf).before (T.then G) wf ((callFrameTouch_shape c _).trans (callTouch_shape ctx s c))

theorem symCallW_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s' : Sym} {c : Contract}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symCallW ctx s c items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {q : Program} (hq : q.fits) {d : Nat} {entry : State} (W : Enter ctx q s0 st c d entry) (X : CallExtra ctx s0 st c d entry) :
    CallTaken ctx q s0 ρ s st c d entry s' :=
  CallTaken.touched H wf fun H1 wf1 => symCallW'_sound E h H1 wf1 hq W X

/-! ## A call of a function that writes a run of bytes -/

/-- A promise of all the words speaks of all of them. -/
theorem CallPromise.of_all {α : Type} {n : Nat} {g : String} {keys : List Key} {l : List α} (h : l.length = n) :
    CallPromise.of ⟨0, n, g, keys⟩ l = l := by
  simp only [CallPromise.of, List.drop_zero, ← h, List.take_length]

/-- Of one promise, of all the words: what its definition gives is all the words (or their bytes). -/
theorem PromisesSay.one {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {T : List Node} {n : Nat} {g : String} {keys : List Key} {nums : List Nat} {bytes : Bool}
    (hn : nums.length = n)
    (h : ∃ d, findDef ctx.defs g = some d ∧ d.params.length = keys.length ∧
      Value ctx.defs (d.params.zip (keys.map (Key.val ctx s0 ρ T))) d.body (if bytes then .list (wordBytes nums) else .list (nums.map Val.word))) :
    PromisesSay ctx s0 ρ T [⟨0, n, g, keys⟩] nums bytes :=
  fun p mp => by rw [List.mem_singleton] at mp; subst mp; rw [CallPromise.of_all hn]; exact h

theorem callB_spec {ctx : Ctx} {s : Sym} {sp : Int} {c : Contract} {plan : CallW} (h : callB ctx s sp c = .ok plan) :
    ∃ (run : String) (r n : Nat) (e : Ensure) (env : List (String × WVal)) (g : String) (args : SExpr) (p : CallPromise),
      (c.fixeds = [] ∧ c.inouts = [] ∧ c.result = none ∧ c.outs = [(run, r, n)] ∧ c.ensures = [e] ∧ e.run = run ∧ e.lo = .num 0 ∧ e.hi = .num (n : Int) ∧ e.value = .call g args) ∧
      byteTarget ctx s sp r n = some plan.t ∧ calleeW ctx c s [] plan.t c.args c.argRegs = some env ∧ callPromise ctx s s.tab env 0 (n / 4) g args = .ok p ∧
      plan.promises = [p] ∧ plan.tab = s.tab ∧ plan.bytes = true ∧ plan.says = callSays ctx s c plan.t p := by
  unfold callB at h
  split at h
  · cases h
  next hc =>
  have hc : ((c.fixeds = [] ∧ c.inouts = []) ∧ c.ensuresW = []) ∧ c.result = none := by simpa using hc
  rcases houts : c.outs with _ | ⟨⟨run, r, n⟩, _ | ⟨o2, more⟩⟩
  · simp only [houts] at h; cases h
  · rcases hens : c.ensures with _ | ⟨e, _ | ⟨e2, more⟩⟩
    · simp only [houts, hens] at h; cases h
    · simp only [houts, hens] at h
      split at h
      · cases h
      next hr =>
      have hr : (e.run = run ∧ e.lo = .num 0) ∧ e.hi = .num (n : Int) := by simpa using hr
      cases ht : byteTarget ctx s sp r n with
      | none => simp only [ht] at h; cases h
      | some t =>
        simp only [ht] at h
        cases hce : calleeW ctx c s [] t c.args c.argRegs with
        | none => simp only [hce] at h; cases h
        | some env =>
          simp only [hce] at h
          split at h
          · next g args hv =>
            cases hp : callPromise ctx s s.tab env 0 (n / 4) g args with
            | error what => simp only [hp] at h; cases h
            | ok p =>
              simp only [hp] at h
              injection h with h; subst h
              exact ⟨run, r, n, e, env, g, args, p, ⟨hc.1.1.1, hc.1.1.2, hc.2, rfl, rfl, hr.1.1, hr.1.2, hr.2, hv⟩, ht, hce, hp, rfl, rfl, rfl, rfl⟩
          · cases h
    · simp only [houts, hens] at h; cases h
  · simp only [houts] at h; cases h

theorem Target.ok_out {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st e : State} {c : Contract} {sp : Int} {r n w : Nat} {o : Int}
    (N : Entered ctx s0 ρ s st c e) (H : Holds ctx s0 ρ s st) (hr : r ∈ c.argRegs) (h : outPart ctx s r n = some (w, o)) : (⟨.out w, o, n⟩ : Target).Ok ctx s0 sp (e.reg r) := by
  have _ := E
  obtain ⟨x, b, size, hout, h0, h1, n4, pos, hev⟩ := outPart_spec h
  have hx := N.reg r hr
  rw [hev ρ, H.entry b (outs_lt (List.mem_of_getElem? hout))] at hx
  exact ⟨pos, n4, fun k hk => ⟨x, b, size, hout, by dsimp only at hk ⊢; omega, by dsimp only at hk ⊢; omega⟩, nofun, by simp only [Area.addr, Area.base, hout]; omega⟩

theorem Target.ok_frame {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st e : State} {c : Contract} {sp : Int} {r n : Nat} {o : Int}
    (N : Entered ctx s0 ρ s st c e) (H : Holds ctx s0 ρ s st) (low : -(ctx.contract.stackAt s0 : Int) ≤ sp) (hr : r ∈ c.argRegs) (h : frameAt s r = some o) (h1 : sp ≤ o) (h2 : o + (n : Int) ≤ 0)
    (n4 : n % 4 = 0) (pos : 0 < n) : (⟨.frame, o, n⟩ : Target).Ok ctx s0 sp (e.reg r) := by
  have hx := N.reg r hr
  have hst := E.stackAt
  have ecw := ev_isConst (ρ := ρ) h
  rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at ecw
  exact ⟨pos, n4, fun k hk => ⟨by dsimp only at hk ⊢; omega, by dsimp only at hk ⊢; omega⟩, fun _ => h1, by simp only [Area.addr, Area.base]; omega⟩

theorem byteTarget_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st e : State} {c : Contract} {sp : Int} {r n : Nat} {t : Target}
    (N : Entered ctx s0 ρ s st c e) (H : Holds ctx s0 ρ s st) (low : -(ctx.contract.stackAt s0 : Int) ≤ sp) (hr : r ∈ c.argRegs) (h : byteTarget ctx s sp r n = some t) :
    t.n = n ∧ t.Ok ctx s0 sp (e.reg r) := by
  unfold byteTarget at h
  split at h
  · next w o _ hp => injection h with h; subst h; exact ⟨rfl, Target.ok_out E N H hr hp⟩
  · next o _ hfa =>
    split at h
    · next hc => injection h with h; subst h; exact ⟨rfl, Target.ok_frame E N H low hr hfa hc.1 hc.2.1 (by omega) hc.2.2.2.2.1⟩
    · cases h
  · cases h

/-- An expression that is a number of the text has that number as its value. -/
theorem value_num {defs : List Def} {env : List (String × Val)} {k a : Int} (h : Value defs env (.num k) (.int a)) : a = k := by
  obtain ⟨fuel, hf⟩ := h
  cases fuel with
  | zero => simp [evalSpec] at hf
  | succ f =>
    simp only [evalSpec] at hf
    split at hf
    · injection hf with hf; injection hf with hf; exact hf.symm
    · cases hf

/-- A use of a definition, with its value: the definition, used with the values of the things there, gives it. -/
theorem call_def {defs : List Def} {env : List (String × Val)} {g : String} {args : SExpr} {v : Val}
    (hown : own.contains g = false) (hlen : g ≠ "len") (hv : Value defs env (.call g args) v) :
    ∃ (fuel : Nat) (as : List Val) (d : Def), evalList (evalSpec defs fuel env) args = some as ∧
      findDef defs g = some d ∧ d.params.length = as.length ∧ evalSpec defs fuel (d.params.zip as) d.body = some v := by
  obtain ⟨fuel, hf⟩ := hv
  cases fuel with
  | zero => simp [evalSpec] at hf
  | succ f2 =>
    simp only [evalSpec] at hf
    cases ha : evalList (evalSpec defs f2 env) args with
    | none => simp [ha] at hf
    | some as =>
      have hl : (g == "len") = false := by simpa using hlen
      simp only [ha, hl, hown, Bool.false_eq_true, ↓reduceIte] at hf
      cases hd : findDef defs g with
      | none => simp [hd] at hf
      | some d =>
        simp only [hd] at hf
        split at hf
        next hp => exact ⟨f2, as, d, ha, rfl, by simpa using hp, hf⟩
        next => simp at hf

private theorem lookup_zip_map {α β γ : Type} [BEq α] (f : β → γ) :
    ∀ (ps : List α) (vs : List β) (y : α) (v : β),
      (ps.zip vs).lookup y = some v → (ps.zip (vs.map f)).lookup y = some (f v)
  | [], _, _, _, h => by simp at h
  | _, [], _, _, h => by simp at h
  | p :: ps, w :: vs, y, v, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.lookup_cons] at h ⊢
    cases hy : (y == p)
    · simp only [hy] at h ⊢; exact lookup_zip_map f ps vs y v h
    · simp only [hy, Option.some.injEq] at h ⊢; exact congrArg f h

private theorem keyToSVal_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hreglt : ∀ b l, (b, l) ∈ ctx.contract.regions → match l with | .reg r => r < ctx.nreg | .const _ => True)
    {k : Key} {sv : SVal} (hwf : k.wf s.nvars s.terms.length) (h : keyToSVal ctx s k = some sv) :
    sv.bounded s.nvars ∧ sv.valid ctx s0 ρ ∧ semv ctx s0 ρ sv = Key.val ctx s0 ρ s.terms k := by
  cases k with
  | num r =>
    simp only [keyToSVal, Option.some.injEq] at h; subst h
    exact ⟨hwf, trivial, rfl⟩
  | span b off len =>
    simp only [keyToSVal] at h
    cases hfi : ctx.contract.regions.findIdx? (fun p => p.1 == b) with
    | none => simp only [hfi] at h; cases h
    | some idx =>
      simp only [hfi] at h
      cases hget : ctx.contract.regions[idx]? with
      | none => simp only [hget] at h; cases h
      | some br =>
        obtain ⟨b0, rlen⟩ := br
        simp only [hget] at h
        have hpred : (b0 == b) = true := by
          have := List.findIdx?_eq_some_iff_getElem.mp hfi
          obtain ⟨hlt, hp, _⟩ := this
          have hge : ctx.contract.regions[idx] = (b0, rlen) := by
            rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
          simpa [hge] using hp
        have hb0 : b0 = b := by simpa using hpred
        subst hb0
        have hmem : (b0, rlen) ∈ ctx.contract.regions := List.mem_of_getElem? hget
        split at h
        next hsame =>
          injection h with h; subst h
          have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hsame
          have hoff : ev ρ off = 0 := by rw [Lin.same_iff.mp h1, ev_const]
          have hlen : ev ρ len = rlen.val s0 := by
            rw [Lin.same_iff.mp h2]
            cases rlen with
            | const cnt => simp [RegionLen.row, RegionLen.val, ev_const]
            | reg lr =>
              have hlt := hreglt b0 (.reg lr) hmem
              simp [RegionLen.row, RegionLen.val, ev_var, H.entry lr hlt]
          refine ⟨trivial, trivial, ?_⟩
          simp only [semv, hget, Val.bytes, runBytes, Key.val, hoff, hlen, Int.toNat_zero, Nat.add_zero, Int.toNat_natCast, List.map_map]
          rfl
        next =>
          injection h with h; subst h
          refine ⟨hwf, trivial, ?_⟩
          simp only [semv, hget, Val.bytes, sliceBytes, Key.val, List.map_map]
          rfl
  | wbytes ids =>
    simp only [keyToSVal] at h
    obtain ⟨p', _, hp⟩ := List.exists_of_findSome?_eq_some h
    split at hp
    · next o _ _ =>
      split at hp
      · next hc =>
        obtain ⟨⟨v, q⟩, hv, e⟩ := Option.map_eq_some_iff.mp hp
        dsimp only at e; subst e
        have hw : wordsAt s .frame o ids.length = some ids := beq_iff_eq.mp (Bool.and_eq_true .. ▸ hc).2
        obtain ⟨g1, g2, _, bs, hs, hl, hm⟩ := H.valueAt E wf (bounded_const _ _) hv
        refine ⟨g2, g1, hs.trans ?_⟩
        have len : 4 * ids.length / 4 = ids.length := by omega
        obtain ⟨ins, all⟩ := words_bytes E H wf (Ext.refl _) (T := s.tab) (n := 4 * ids.length) (A := Area.frame.addr ctx s0 o) (by rw [len]; exact hw) (by omega) fun _ => rfl
        show Val.bytes bs = .list (wordBytes (ids.map fun i => den (inpOf ctx s0) ρ s.terms i))
        refine (congrArg Val.list ?_ : Val.list (bs.map fun (b : Nat) => Val.int b) = _).trans (congrArg Val.list all)
        apply List.ext_getElem
        · simp [hl]
        · intro k h1 h2
          have hk : k < 4 * ids.length := by simpa using h2
          have i0 : Area.frame.inside ctx s0 o := by have := ins 0 (by omega); simpa using this
          have := (hm k hk).2
          rw [ev_const, E.addr_add i0, List.getElem?_eq_getElem (by omega)] at this
          injection this with this
          simp only [List.getElem_map, List.getElem_range]; rw [this]
      · cases hp
    · cases hp
  | counter _ => simp [keyToSVal] at h
  | words _ => simp [keyToSVal] at h

private theorem listMapOption_keyToSVal {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hreglt : ∀ b l, (b, l) ∈ ctx.contract.regions → match l with | .reg r => r < ctx.nreg | .const _ => True) :
    ∀ (keys : List Key) (svals : List SVal),
      (∀ k ∈ keys, k.wf s.nvars s.terms.length) →
      listMapOption (keyToSVal ctx s) keys = some svals →
      svals.length = keys.length ∧ (∀ sv ∈ svals, sv.bounded s.nvars) ∧ (∀ sv ∈ svals, sv.valid ctx s0 ρ) ∧
        svals.map (semv ctx s0 ρ) = keys.map (Key.val ctx s0 ρ s.terms)
  | [], svals, _, h => by
    simp only [listMapOption, Option.some.injEq] at h; subst h
    exact ⟨rfl, (fun _ m => by cases m), (fun _ m => by cases m), rfl⟩
  | k :: ks, svals, hwf, h => by
    simp only [listMapOption] at h
    cases hk : keyToSVal ctx s k with
    | none => simp only [hk] at h; cases h
    | some sv =>
      simp only [hk] at h
      cases hrest : listMapOption (keyToSVal ctx s) ks with
      | none => simp only [hrest] at h; cases h
      | some svs =>
        simp only [hrest, Option.some.injEq] at h; subst h
        obtain ⟨hb1, hv1, he1⟩ := keyToSVal_sound E H wf hreglt (hwf k (List.mem_cons_self)) hk
        obtain ⟨hlen, hb2, hv2, he2⟩ := listMapOption_keyToSVal E H wf hreglt ks svs (fun k' m => hwf k' (List.mem_cons_of_mem _ m)) hrest
        refine ⟨by simp [hlen], fun sv' m => ?_, fun sv' m => ?_, by simp [he1, he2]⟩
        · rcases List.mem_cons.mp m with rfl | m
          · exact hb1
          · exact hb2 sv' m
        · rcases List.mem_cons.mp m with rfl | m
          · exact hv1
          · exact hv2 sv' m

private theorem frameArgOf_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {n : Nat}
    {x : String} {params : List String} {svals : List SVal} {k : Nat} {f : Nat}
    (hregs : ctx.nreg ≤ n)
    (hentry : ∀ r, r < ctx.nreg → (s0.reg r : Int) = ρ r)
    (hreglt : ∀ b l, (b, l) ∈ ctx.contract.regions → match l with | .reg r => r < ctx.nreg | .const _ => True)
    (hb : ∀ sv ∈ svals, sv.bounded n) (hv : ∀ sv ∈ svals, sv.valid ctx s0 ρ) {a : SExpr} {fa : Option SVal} {v : Val}
    (hfa : frameArgOf ctx x (params.zip svals) a = some fa)
    (hev : evalSpec ctx.defs f ((x, .int (k : Int)) :: params.zip (svals.map (semv ctx s0 ρ))) a = some v) :
    (∀ sv, fa = some sv → sv.bounded n ∧ sv.valid ctx s0 ρ) ∧ v = semv ctx s0 ρ (fa.getD (SVal.lin (Lin.const k))) := by
  cases f with
  | zero => simp [evalSpec] at hev
  | succ f' =>
    cases a with
    | name y =>
      simp only [frameArgOf] at hfa
      simp only [evalSpec, List.lookup_cons] at hev
      cases hy : (y == x)
      · simp only [hy, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hfa
        obtain ⟨sv, hlk, rfl⟩ := hfa
        have hmem : (y, sv) ∈ params.zip svals := lookup_mem hlk
        have hsvm : sv ∈ svals := (List.of_mem_zip hmem).2
        simp only [hy] at hev
        rw [lookup_zip_map (semv ctx s0 ρ) params svals y sv hlk] at hev
        injection hev with hv'
        exact ⟨fun sv' h => by injection h with h; subst h; exact ⟨hb sv hsvm, hv sv hsvm⟩, hv'.symm⟩
      · simp only [hy, ↓reduceIte, Option.some.injEq] at hfa; subst hfa
        simp only [hy, Option.some.injEq] at hev
        exact ⟨(fun _ h => nomatch h), by rw [← hev]; simp [Option.getD, semv, ev_const]⟩
    | num m =>
      simp only [frameArgOf, Option.some.injEq] at hfa; subst hfa
      simp only [evalSpec] at hev
      split at hev
      · injection hev with hv'; subst hv'
        exact ⟨fun sv' h => by injection h with h; subst h; exact ⟨bounded_const n m, trivial⟩, by simp [Option.getD, semv, ev_const]⟩
      · cases hev
    | call fn args =>
      cases hfn : fn == "len" with
      | false =>
        have hne : fn ≠ "len" := by simpa using hfn
        cases args <;> simp [frameArgOf, hne] at hfa
      | true =>
        have heq_fn : fn = "len" := beq_iff_eq.mp hfn
        subst heq_fn
        cases args with
        | cons a1 a2 =>
          cases a1 with
          | name y =>
            cases a2 with
            | nil =>
              simp only [frameArgOf] at hfa
              cases hy : (y == x)
              · simp only [hy, Bool.false_eq_true, ↓reduceIte] at hfa
                cases hlk : (params.zip svals).lookup y with
                | none => simp only [hlk] at hfa; cases hfa
                | some sv =>
                  simp only [hlk] at hfa
                  have hlook : ((x, Val.int (k : Int)) :: params.zip (svals.map (semv ctx s0 ρ))).lookup y = some (semv ctx s0 ρ sv) := by
                    simp only [List.lookup_cons, hy]
                    exact lookup_zip_map (semv ctx s0 ρ) params svals y sv hlk
                  cases f' with
                  | zero => simp [evalSpec, evalList] at hev
                  | succ f'' =>
                    simp only [evalSpec, evalList, hlook, beq_self_eq_true, ↓reduceIte] at hev
                    cases sv with
                    | region j =>
                      simp only [Option.map_eq_some_iff] at hfa
                      obtain ⟨p, hp, rfl⟩ := hfa
                      have hpm := List.mem_of_getElem? hp
                      have hlt := hreglt p.1 p.2 hpm
                      have hbd_r : bounded n p.2.row := by
                        cases hr : p.2 with
                        | reg r => rw [hr] at hlt; exact bounded_var (Nat.lt_of_lt_of_le hlt hregs)
                        | const c => exact bounded_const n c
                      simp only [semv, hp, Val.bytes, runBytes, List.length_map, List.length_range, Option.some.injEq] at hev
                      subst hev
                      refine ⟨fun sv' h => by injection h with h; subst h; exact ⟨hbd_r, trivial⟩, ?_⟩
                      simp only [Option.getD, semv]
                      congr 1
                      cases hr : p.2 with
                      | reg r => rw [hr] at hlt; simp [RegionLen.val, RegionLen.row, ev_var, hentry r hlt]
                      | const c => simp [RegionLen.val, RegionLen.row, ev_const]
                    | seq len f_s args_s eb =>
                      simp only [Option.some.injEq] at hfa; subst hfa
                      simp only [semv, Val.bytes, List.length_map, List.length_range, Option.some.injEq] at hev
                      subst hev
                      exact ⟨fun sv' h => by injection h with h; subst h; exact ⟨bounded_const n _, trivial⟩,
                             by simp [Option.getD, semv, ev_const]⟩
                    | lin _ | slice _ _ _ | bool _ | inRun _ | put _ _ _ | mutCall _ _ _ => simp at hfa
              · simp only [hy, ↓reduceIte] at hfa; cases hfa
            | _ => simp [frameArgOf] at hfa
          | _ => simp [frameArgOf] at hfa
        | _ => simp [frameArgOf] at hfa
    | _ => simp [frameArgOf] at hfa

private theorem frameArgsOf_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {n : Nat}
    {x : String} {params : List String} {svals : List SVal} {k : Nat} {f : Nat}
    (hregs : ctx.nreg ≤ n)
    (hentry : ∀ r, r < ctx.nreg → (s0.reg r : Int) = ρ r)
    (hreglt : ∀ b l, (b, l) ∈ ctx.contract.regions → match l with | .reg r => r < ctx.nreg | .const _ => True)
    (hb : ∀ sv ∈ svals, sv.bounded n) (hv : ∀ sv ∈ svals, sv.valid ctx s0 ρ) :
    ∀ {hargs : SExpr} {fargs : List (Option SVal)} {vs : List Val},
      frameArgsOf ctx x (params.zip svals) hargs = some fargs →
      evalList (evalSpec ctx.defs f ((x, .int (k : Int)) :: params.zip (svals.map (semv ctx s0 ρ)))) hargs = some vs →
      (∀ v, some v ∈ fargs → v.bounded n) ∧ (∀ v, some v ∈ fargs → v.valid ctx s0 ρ) ∧
        vs = (fargs.map (fun a => a.getD (SVal.lin (Lin.const k)))).map (semv ctx s0 ρ) := by
  intro hargs
  induction hargs with
  | nil =>
    intro fargs vs hfa hev
    simp only [frameArgsOf, Option.some.injEq] at hfa; subst hfa
    simp only [evalList, Option.some.injEq] at hev; subst hev
    exact ⟨(fun _ m => by cases m), (fun _ m => by cases m), rfl⟩
  | cons a rest _ ihr =>
    intro fargs vs hfa hev
    simp only [frameArgsOf] at hfa
    simp only [evalList] at hev
    cases ha : frameArgOf ctx x (params.zip svals) a with
    | none => simp only [ha] at hfa; cases hfa
    | some fa =>
      simp only [ha] at hfa
      cases hr : frameArgsOf ctx x (params.zip svals) rest with
      | none => simp only [hr] at hfa; cases hfa
      | some fas =>
        simp only [hr, Option.some.injEq] at hfa; subst hfa
        cases hva : evalSpec ctx.defs f ((x, .int (k : Int)) :: params.zip (svals.map (semv ctx s0 ρ))) a with
        | none => simp only [hva] at hev; cases hev
        | some va =>
          simp only [hva] at hev
          cases hvr : evalList (evalSpec ctx.defs f ((x, .int (k : Int)) :: params.zip (svals.map (semv ctx s0 ρ)))) rest with
          | none => simp only [hvr] at hev; cases hev
          | some vrest =>
            simp only [hvr, Option.some.injEq] at hev; subst hev
            obtain ⟨hbv1, he1⟩ := frameArgOf_sound hregs hentry hreglt hb hv ha hva
            obtain ⟨hb2, hv2, he2⟩ := ihr hr hvr
            refine ⟨fun v' m => ?_, fun v' m => ?_, by simp [he1, he2]⟩
            · rcases List.mem_cons.mp m with h | m
              · exact (hbv1 v' h.symm).1
              · exact hb2 v' m
            · rcases List.mem_cons.mp m with h | m
              · exact (hbv1 v' h.symm).2
              · exact hv2 v' m
  | _ => intro _ _ hfa _; simp [frameArgsOf] at hfa

private theorem frameArgsOf_bv {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {n : Nat}
    {x : String} {params : List String} {svals : List SVal}
    (hregs : ctx.nreg ≤ n)
    (hreglt : ∀ b l, (b, l) ∈ ctx.contract.regions → match l with | .reg r => r < ctx.nreg | .const _ => True)
    (hb : ∀ sv ∈ svals, sv.bounded n) (hv : ∀ sv ∈ svals, sv.valid ctx s0 ρ) :
    ∀ {e : SExpr} {fas : List (Option SVal)},
      frameArgsOf ctx x (params.zip svals) e = some fas →
      (∀ v, some v ∈ fas → v.bounded n) ∧ (∀ v, some v ∈ fas → v.valid ctx s0 ρ) := by
  intro e
  induction e with
  | nil => intro fas h0; simp [frameArgsOf] at h0; subst h0; exact ⟨(fun _ m => by cases m), (fun _ m => by cases m)⟩
  | cons a rest _ ihr =>
    intro fas h0
    simp only [frameArgsOf] at h0
    cases ha : frameArgOf ctx x (params.zip svals) a with
    | none => simp [ha] at h0
    | some fa =>
      cases hr : frameArgsOf ctx x (params.zip svals) rest with
      | none => simp [ha, hr] at h0
      | some frs =>
        simp only [ha, hr, Option.some.injEq] at h0; subst h0
        obtain ⟨hb2, hv2⟩ := ihr hr
        have hbv1 : ∀ v', fa = some v' → v'.bounded n ∧ v'.valid ctx s0 ρ := by
          intro v' hv'
          cases a with
          | name y =>
            simp only [frameArgOf] at ha
            cases hy : (y == x)
            · simp only [hy, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at ha
              obtain ⟨sv, hlk, hfa⟩ := ha
              rw [← hfa] at hv'; injection hv' with hv'; subst hv'
              have hsvm := (List.of_mem_zip (lookup_mem hlk)).2
              exact ⟨hb sv hsvm, hv sv hsvm⟩
            · simp only [hy, ↓reduceIte, Option.some.injEq] at ha; subst ha; cases hv'
          | num mv =>
            simp only [frameArgOf, Option.some.injEq] at ha; subst ha
            injection hv' with hv'; subst hv'
            exact ⟨bounded_const n mv, trivial⟩
          | call fn args =>
            cases hfn : fn == "len" with
            | false =>
              have hne : fn ≠ "len" := by simpa using hfn
              cases args <;> simp [frameArgOf, hne] at ha
            | true =>
              have heq_fn : fn = "len" := beq_iff_eq.mp hfn
              subst heq_fn
              cases args with
              | cons a1 a2 =>
                cases a1 with
                | name y =>
                  cases a2 with
                  | nil =>
                    simp only [frameArgOf] at ha
                    cases hy : (y == x)
                    · simp only [hy, Bool.false_eq_true, ↓reduceIte] at ha
                      cases hlk : (params.zip svals).lookup y with
                      | none => simp only [hlk] at ha; cases ha
                      | some sv =>
                        simp only [hlk] at ha
                        cases sv with
                        | region j =>
                          simp only [Option.map_eq_some_iff] at ha
                          obtain ⟨p, hp, hfa⟩ := ha
                          rw [← hfa] at hv'; injection hv' with hv'; subst hv'
                          have hlt := hreglt p.1 p.2 (List.mem_of_getElem? hp)
                          refine ⟨?_, trivial⟩
                          cases hr : p.2 with
                          | reg r => rw [hr] at hlt; exact bounded_var (Nat.lt_of_lt_of_le hlt hregs)
                          | const c => exact bounded_const n c
                        | seq len _ _ eb =>
                          simp only [Option.some.injEq] at ha; subst ha
                          injection hv' with hv'; subst hv'
                          exact ⟨bounded_const n _, trivial⟩
                        | lin _ | slice _ _ _ | bool _ | inRun _ | put _ _ _ | mutCall _ _ _ => simp at ha
                    · simp only [hy, ↓reduceIte] at ha; cases ha
                  | _ => simp [frameArgOf] at ha
                | _ => simp [frameArgOf] at ha
              | _ => simp [frameArgOf] at ha
          | _ => simp [frameArgOf] at ha
        refine ⟨fun v' m => ?_, fun v' m => ?_⟩
        · rcases List.mem_cons.mp m with h | m
          · exact (hbv1 v' h.symm).1
          · exact hb2 v' m
        · rcases List.mem_cons.mp m with h | m
          · exact (hbv1 v' h.symm).2
          · exact hv2 v' m
  | _ => intro fas h0; simp [frameArgsOf] at h0

/-- What is said of the bytes that a call has written, beside the words that they are, is so: `mem` is the memory after it, `A` their address, and the definition of the promise gives these bytes. -/
theorem callSays_sound {ctx : Ctx} {pr : Program} {s0 : State} (E : Setting ctx pr s0) {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {c : Contract} {t : Target} {p : CallPromise} (hkeys : ∀ k ∈ p.keys, k.wf s.nvars s.terms.length) {mem : Nat → Byte} {A : Nat}
    (hval : ∃ d, findDef ctx.defs p.g = some d ∧ d.params.length = p.keys.length ∧
      Value ctx.defs (d.params.zip (p.keys.map (Key.val ctx s0 ρ s.terms))) d.body (.list ((List.range t.n).map fun k => Val.int (mem (A + k))))) :
    ∀ y ∈ callSays ctx s c t p, y.wf s.nvars s.terms.length ∧ y.good ctx s0 ρ t.o (t.o + t.n) ∧ ∀ k : Nat, k < t.n → y.so ctx s0 ρ s.terms t.o (t.o + k) (mem (A + k)) := by
  have hreglt : ∀ b l, (b, l) ∈ ctx.contract.regions → match l with | .reg r => r < ctx.nreg | .const _ => True := fun b l m => by
    cases l with | reg lr => exact (regions_lt m).2 lr rfl | const _ => trivial
  intro y hy
  unfold callSays at hy
  split at hy
  · cases hy
  next vs hlm =>
  obtain ⟨hslen, hsb, hsv, hsem⟩ := listMapOption_keyToSVal E H wf hreglt p.keys vs hkeys hlm
  obtain ⟨d, hd, hdl, hv⟩ := hval
  rw [← hsem] at hv
  -- a value whose bytes are those of memory
  have value : ∀ {v : SVal}, v.bounded s.nvars → v.valid ctx s0 ρ → semv ctx s0 ρ v = .bytes ((List.range t.n).map fun k => (mem (A + k)).val) →
      (Says.value v (Lin.const t.o)).wf s.nvars s.terms.length ∧ (Says.value v (Lin.const t.o)).good ctx s0 ρ t.o (t.o + t.n) ∧
        ∀ k : Nat, k < t.n → (Says.value v (Lin.const t.o)).so ctx s0 ρ s.terms t.o (t.o + k) (mem (A + k)) := fun {v} hb hvv hs =>
    ⟨⟨hb, bounded_const _ _⟩, hvv, fun k hk bs hbs j hj c' hc => by
      have e := Val.bytes_inj (hbs.symm.trans hs)
      have ej : j = k := by rw [ev_const] at hj; omega
      subst e ej
      rw [List.getElem?_map, List.getElem?_range hk] at hc
      injection hc with hc⟩
  have hv' := hv; rw [← bytes_list] at hv'
  have whole := value (v := .mutCall t.n p.g vs) (SVal.boundedList_iff.mpr hsb)
    ⟨SVal.validList_iff.mpr hsv, by rw [hd]; exact ⟨by omega, (List.range t.n).map fun k => (mem (A + k)).val, by simp, fun b hb => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb; exact (mem _).isLt, by rw [semvList_eq]; exact hv'⟩⟩
    (by simp only [semv]; rw [semvList_eq, mutCallBytes_eq hd hv'])
  dsimp only at hy
  split at hy
  · split at hy
    · rw [List.mem_singleton] at hy; subst hy; exact whole
    · cases hy
  · cases hy
  · rcases List.mem_append.mp hy with hy | hy
    · split at hy
      · next params x h hargs hi eb hmade =>
        split at hy
        · next hcond =>
          obtain ⟨⟨hn_eq, hown⟩, hlen⟩ : (hi * eb = t.n ∧ own.contains h = false) ∧ h ≠ "len" := by simpa using hcond
          split at hy
          · next dh fargs hdh hfas =>
            split at hy
            · rw [List.mem_singleton] at hy; subst hy
              obtain ⟨_, _, heb, d', hd', hparams, _, hbody⟩ := eachOfStrided_spec hmade
              rw [hd] at hd'; injection hd' with hd'; subst hd'
              have pos : 0 < eb := by rcases heb with h | h | h | h <;> omega
              rw [hparams, ← hn_eq] at hv
              have hpt := eachOfStrided_eval_inv mem A heb hbody hv
              obtain ⟨hfab, hfav⟩ := frameArgsOf_bv wf.regs hreglt hsb hsv hfas
              -- each thing is the use of the other definition
              have each : ∀ k : Nat, k < hi → CallValue ctx s0 ρ ⟨h, fargs.map (fun a => a.getD (.lin (Lin.const (k : Int))))⟩ (.int (load mem (A + k * eb) eb)) := fun k hk => by
                obtain ⟨f2, vs', dh', hva', hdh', hplen', hev'⟩ := call_def hown hlen (hpt k hk)
                rw [hdh] at hdh'; injection hdh' with hdh'; subst hdh'
                obtain ⟨_, _, hvs⟩ := frameArgsOf_sound wf.regs (fun r hr => (H.entry r hr).symm) hreglt hsb hsv hfas hva'
                unfold CallValue
                rw [hdh, ← hvs]
                exact ⟨f2, hev'⟩
              refine value (SVal.boundedArgs_iff.mpr hfab) ⟨heb, SVal.validArgs_iff.mpr hfav, fun k hk => ⟨load mem (A + k * eb) eb, ?_, ?_⟩⟩ ?_
              · rw [show 2 ^ (8 * eb) = 256 ^ eb by rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]]; exact load_lt_pow256 mem _ _
              · have := each k hk
                unfold CallValue at this
                rw [hdh] at this ⊢
                dsimp only at this ⊢
                refine Eq.mp ?_ this
                congr 2
                rw [List.map_map]
                exact List.map_congr_left fun oa _ => by cases oa <;> simp [semv]
              · simp only [semv]
                rw [hn_eq]
                refine congrArg Val.bytes (List.map_congr_left fun k hk => ?_)
                have hk := List.mem_range.mp hk
                have hq : k / eb < hi := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hn_eq]; exact hk)
                rw [seqByteVal_eq (each _ hq), load_byteAt_gen eb _ (k % eb) mem (Nat.mod_lt k pos)]
                have : k / eb * eb + k % eb = k := by have := Nat.div_add_mod k eb; rwa [Nat.mul_comm] at this
                rw [Nat.add_assoc, this]
            · cases hy
          · cases hy
        · cases hy
      · cases hy
    · split at hy
      · rw [List.mem_singleton] at hy; subst hy; exact whole
      · cases hy

theorem envIn_words (c : Contract) (s : State) : ∀ (args : List (String × Kind)) (regs : List Nat), fixedsIn args regs = [] → inoutsIn args regs = [] → envIn c s args regs = envWIn c s args regs
  | [], _, _, _ => rfl
  | (_, k) :: _, [], _, _ => by cases k <;> rfl
  | (n, k) :: args, r :: regs, h1, h2 => by
    cases k with
    | fixed _ => cases h1
    | inout _ => cases h2
    | number => simp only [envIn, envWIn, envIn_words c s args regs h1 h2]
    | bytes _ => simp only [envIn, envWIn, envIn_words c s args regs h1 h2]
    | bytesConst _ => simp only [envIn, envWIn, envIn_words c s args regs h1 h2]
    | out _ => simp only [envIn, envWIn, envIn_words c s args regs h1 h2]

/-- What the called function's contract says of the bytes written is what the definition of the promise gives. -/
theorem bytes_say {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} {c : Contract} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {e1 s2 : State} {run : String} {r n : Nat} {e : Ensure}
    {env : List (String × WVal)} {g : String} {args : SExpr} {p : CallPromise} (henv : EnvDen ctx s0 ρ s.terms env (c.env e1)) (hres : c.result = none) (houts : c.outs = [(run, r, n)])
    (erun : e.run = run) (elo : e.lo = .num 0) (ehi : e.hi = .num (n : Int)) (hv : e.value = .call g args) (hp : callPromise ctx s s.tab env 0 (n / 4) g args = .ok p) (hens : e.holds c ctx.defs e1 s2) :
    p.lo = 0 ∧ p.n = n / 4 ∧ (∀ k ∈ p.keys, k.wf s.nvars s.terms.length) ∧ ∃ d, findDef ctx.defs p.g = some d ∧ d.params.length = p.keys.length ∧
      Value ctx.defs (d.params.zip (p.keys.map (Key.val ctx s0 ρ s.terms))) d.body (.list ((List.range n).map fun k => Val.int (s2.mem (e1.reg r + k)))) := by
  obtain ⟨hown, hglen, vs, d, keys, rfl, hwl, hfd, hfk, hkeys, hdl⟩ := callPromise_spec hp
  obtain ⟨r_, n_, a_, b_, l, hrm, hlo, hhi, hval, ha0, hab, hbn, hlm⟩ := hens
  rw [erun, houts, List.mem_singleton] at hrm
  injection hrm with _ hrm; injection hrm with e1 e2; subst e1 e2
  rw [elo] at hlo; rw [ehi] at hhi
  have ea := value_num hlo
  have eb := value_num hhi
  subst ea eb
  rw [hv, show c.envAfter e1 s2 = c.env e1 by simp only [Contract.envAfter, hres]] at hval
  have el : Val.bytes l = .list ((List.range n_).map fun k => Val.int (s2.mem (e1.reg r_ + k))) := by
    rw [← bytes_list]
    refine congrArg Val.bytes (List.ext_getElem (by simp; omega) fun k h1 h2 => ?_)
    have := hlm k h1
    rw [Int.toNat_zero, Nat.add_zero] at this
    simp only [List.getElem_map, List.getElem_range]; exact this.symm
  rw [el] at hval
  obtain ⟨f2, as2, d2, ha2, hd2, hlen2, hev2⟩ := call_def hown hglen hval
  rw [hfd] at hd2; injection hd2 with hd2; subst hd2
  exact ⟨rfl, rfl, hkeys, d, hfd, hdl, f2, by rw [← args_keys (T := s.tab) H wf henv hwl hfk ha2]; exact hev2⟩

/-- **A call, by contract, of a function that writes a run of bytes for its caller**, into a run or into the frame. -/
theorem symCallB'_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s' : Sym} {c : Contract}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symCallB' ctx s c items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {q : Program} (hq : q.fits) {d : Nat} {entry : State} (W : Enter ctx q s0 st c d entry) (X : CallExtra ctx s0 st c d entry) :
    CallTaken ctx q s0 ρ s st c d entry s' := by
  unfold symCallB' at h
  cases hsp : s.sp with
  | none => simp only [hsp] at h; exact (refuse_ok h).elim
  | some sp =>
  simp only [hsp] at h
  cases hplan : callB ctx s sp c with
  | error what =>
    simp only [hplan] at h
    cases hfo : frameOutCalleeOf c with
    | none => simp only [hfo] at h; exact (refuse_ok h).elim
    | some x =>
      obtain ⟨run, ro, n, e⟩ := x
      simp only [hfo] at h
      cases hfa : frameAt s ro with
      | none => simp only [hfa] at h; exact (refuse_ok h).elim
      | some cw =>
        simp only [hfa] at h
        split at h
        · next hc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact symCallFrameInit_sound E hfo hfa hsp hc.1.1.2 hc.1.2 h H wf hq W X
        · exact (refuse_ok h).elim
  | ok plan =>
    simp only [hplan] at h
    obtain ⟨_, _, hbounds, h⟩ := V.bind_ok h
    obtain ⟨run, r, n, e, env, g, args, p', ⟨hfx, hio, hres, houts, hens, erun, elo, ehi, hv⟩, ht, hce, hp, eps, etab, eb, esa⟩ := callB_spec hplan
    have A := atCall E H hsp W X
    have hr : r ∈ c.argRegs := outsIn_mem c.args c.argRegs run r n (show (run, r, n) ∈ c.outs by rw [houts]; exact List.mem_cons_self ..)
    obtain ⟨tn, K⟩ := byteTarget_sound E A.entered H (by have := A.low; omega) hr ht
    subst tn
    obtain ⟨henv, hregions, _⟩ := calleeW_given E A.entered H wf hsp (Ext.refl _) (T := s.tab) (t := plan.t) (ids := []) c.args c.argRegs (fun _ m => m)
      (fun x' r' n' m => by have m : (x', r', n') ∈ c.inouts := m; rw [hio] at m; cases m) hce
    rw [← envIn_words c _ c.args c.argRegs hfx hio] at henv
    obtain ⟨pre, read, write⟩ := A.preW E H hq hbounds houts K (Or.inl hio) hregions fun x r n m => by rw [hfx] at m; cases m
    refine ⟨A.slot, A.writeSlot E, pre, read, write, fun s2 post => ?_⟩
    obtain ⟨plo, pn, hkeys, hval⟩ := bytes_say (s2 := s2) H wf henv hres houts erun elo ehi hv hp (post.2.2.2.2.2.2.1.1 e (by rw [hens]; exact List.mem_cons_self ..))
    have hbytes : wordBytes ((List.range (plan.t.n / 4)).map fun k => load s2.mem (entry.reg r + 4 * k) 4) =
        (List.range plan.t.n).map fun k => Val.int (s2.mem (entry.reg r + k)) := by
      have := K.words
      have W := wordBytes_range s2.mem ((List.range (plan.t.n / 4)).map fun k => load s2.mem (entry.reg r + 4 * k) 4) (entry.reg r) (fun q' hq' b hb => by
        rw [getD_of_lt _ _ hq', List.getElem_map, List.getElem_range]; exact (load_byteAt_gen 4 _ b s2.mem hb).symm)
      rw [← W, List.length_map, List.length_range, show 4 * (plan.t.n / 4) = plan.t.n by omega]
    obtain ⟨ρ2, C2, hret2, hnv, marks⟩ := A.wrote E H wf (plan := plan) etab houts K (by rw [eps]; exact fun p1 mp => by rw [List.mem_singleton] at mp; subst mp; exact hkeys) post
      (by
        rw [eps, eb]
        obtain ⟨lo, m, g', keys⟩ := p'
        dsimp only at plo pn hval
        subst plo pn
        exact PromisesSay.one (by simp) (by simp only [↓reduceIte, hbytes]; exact hval))
      (by rw [esa]; exact callSays_sound E H wf hkeys hval)
    obtain ⟨ρ3, C3, ag3⟩ := assumeCallRet_sound E h H wf A.entered C2.holds C2.wf C2.agree hnv hret2 post.2.2.2.2.1 post.2.2.2.2.2.2.2.2.1
    exact ⟨ρ3, C3, fun m m' hm hc Mm => MemMarksOk.carry (assumeCallRet_shape h) C2.wf ag3 (marks m m' hm hc Mm)⟩

theorem symCallB_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s' : Sym} {c : Contract}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symCallB ctx s c items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {q : Program} (hq : q.fits) {d : Nat} {entry : State} (W : Enter ctx q s0 st c d entry) (X : CallExtra ctx s0 st c d entry) :
    CallTaken ctx q s0 ρ s st c d entry s' :=
  CallTaken.touched H wf fun H1 wf1 => symCallB'_sound E h H1 wf1 hq W X

/-- Rows the proof file gives and the verifier has shown join the facts (`symKnow`): what the verifier
holds is still so, of the same state of the machine and the same unknowns. (Whatever the advice is: it
only words what is printed where a proof has run out.) -/
theorem symKnow_sound {ctx : Ctx} {s0 : State} {advice : Sym → List Row} {ρ : Nat → Int} {st : State} :
    ∀ (fuel : Nat) {s s' : Sym} {items rest : Items}, symKnow advice fuel s items = .ok (s', rest) →
      Holds ctx s0 ρ s st → WF ctx s → Carried ctx s0 ρ s ρ s' st
  | 0, s, s', items, rest, h, H, wf => by
    simp only [symKnow] at h
    have hs := V.pure_ok h
    injection hs with heq _; subst s'
    exact Carried.here H wf
  | fuel + 1, s, s', items, rest, h, H, wf => by
    simp only [symKnow] at h
    obtain ⟨g, r1, _, h⟩ := V.bind_ok h
    cases g with
    | none =>
      have hs := V.pure_ok h
      injection hs with heq _; subst s'
      exact Carried.here H wf
    | some g =>
      simp only at h
      split at h
      next hb =>
        obtain ⟨_, r2, e2, h⟩ := V.bind_ok h
        have hrow : g.holds ρ := entail_sound e2 ρ H.facts
        have C := symKnow_sound fuel h
          (⟨H.entry, H.reg, H.small, H.zf, H.cf, fun g' m => by
              rcases List.mem_cons.mp m with rfl | m
              · exact hrow
              · exact H.facts g' m,
            H.bytes, H.spec, H.mem, H.words, H.known, H.pieces, H.vecIntact, H.mutBytes⟩ :
            Holds ctx s0 ρ { s with facts := g :: s.facts } st)
          ⟨wf.regs, wf.reg, wf.zf, wf.cf, fun g' m => by
              rcases List.mem_cons.mp m with rfl | m
              · exact hb
              · exact wf.facts g' m,
            wf.bytes, wf.spec, wf.words.mono rfl rfl (Nat.le_refl _), wf.known, wf.pieces, wf.mutBytes⟩
        exact ⟨C.agree, C.mono, C.holds, C.wf⟩
      next => exact (refuse_ok h).elim

/-- A call, by one of the rules (`symCall'`): see `symCall_sound`. -/
theorem symCall'_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s' : Sym} {c : Contract}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symCall' ctx s c items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {q : Program} (hq : q.fits) {d : Nat} {entry : State} (W : Enter ctx q s0 st c d entry) (X : CallExtra ctx s0 st c d entry) : CallTaken ctx q s0 ρ s st c d entry s' := by
  unfold symCall' at h
  split at h
  next scalar =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at scalar
    exact symCallPlain_sound E h H wf scalar.2 hq W X
  · split at h
    · exact symCallB_sound E h H wf hq W X
    · exact symCallW_sound E h H wf hq W X

/-- **A call, by contract.** If the verifier has gone through a call, then of the machine at the call: the
address to come back to can be written; the state the called function starts in is one its contract's
caller has seen to; what the called function may touch, this function may touch; and of every state the
contract lets it return in, what the verifier holds after the call is so, at the next instruction. (The
rows the proof file gives before the rule, `symKnow`, are shown, and only add to the facts.) -/
theorem symCall_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s' : Sym} {name : String} {c : Contract}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symCall ctx s name c items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (q : Program) (hq : q.fits) (i : Instr) (F : Fits ctx st i c) (hret : p.base + i.next < M64) :
    c.slot ≤ st.reg RSP ∧ allowed (ctx.contract.perm s0).write (st.reg RSP - c.slot) c.slot = true ∧
    c.pre q (afterCall p q i st) ∧
    (ctx.selfName = some name → ∀ d r, c.decreases = some d → c.regOf d = some r → (afterCall p q i st).reg r < s0.reg r) ∧
    (∀ a, (c.perm (afterCall p q i st)).read a = true → (ctx.contract.perm s0).read a = true) ∧
    (∀ a, (c.perm (afterCall p q i st)).write a = true → (ctx.contract.perm s0).write a = true) ∧
    ∀ s2, c.post ctx.defs (afterCall p q i st) s2 → s2.rip = p.base + i.next ∧
      ∃ ρ', Carried ctx s0 ρ s ρ' s' s2 ∧ CallMarkEffect ctx s0 c (afterCall p q i st) ρ s ρ' s' := by
  have hplain : (do callPreOk ctx s name c; let s' ← symCall' ctx s c; callDisjointOk ctx s c; pure s') items = .ok (s', rest) →
      c.slot ≤ st.reg RSP ∧ allowed (ctx.contract.perm s0).write (st.reg RSP - c.slot) c.slot = true ∧
      c.pre q (afterCall p q i st) ∧
      (ctx.selfName = some name → ∀ d r, c.decreases = some d → c.regOf d = some r → (afterCall p q i st).reg r < s0.reg r) ∧
      (∀ a, (c.perm (afterCall p q i st)).read a = true → (ctx.contract.perm s0).read a = true) ∧
      (∀ a, (c.perm (afterCall p q i st)).write a = true → (ctx.contract.perm s0).write a = true) ∧
      ∀ s2, c.post ctx.defs (afterCall p q i st) s2 → s2.rip = p.base + i.next ∧
        ∃ ρ', Carried ctx s0 ρ s ρ' s' s2 ∧ CallMarkEffect ctx s0 c (afterCall p q i st) ρ s ρ' s' := fun h' => by
    obtain ⟨_, r2, e2, h'⟩ := V.bind_ok h'
    obtain ⟨s1, r3, e3, h'⟩ := V.bind_ok h'
    obtain ⟨_, r4, e4, h'⟩ := V.bind_ok h'
    simp only [Pure.pure, V.pure, Except.ok.injEq, Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, _⟩
    obtain ⟨hex, hdec⟩ := callPreOk_sound E F H wf e2 e4
    obtain ⟨h8, hw, hpre, hread, hwrite, hpost⟩ := symCall'_sound E e3 H wf hq (.call F H.small) hex
    exact ⟨h8, hw, hpre, hdec, hread, hwrite, fun s2 post => ⟨post.1.trans (afterCall_back F.link hret h8), hpost s2 (Contract.leaves_of_post post (by rw [afterCall_rsp F.link]; omega))⟩⟩
  unfold symCall at h
  cases hmc : mutCalleeOf c with
  | some mc =>
    rcases mc with ⟨run, ro, n, e⟩
    simp only [hmc] at h
    cases hcm : callerMutAt ctx s ro n with
    | some kmb =>
      rcases kmb with ⟨a, lo, mvCur, bcCur⟩
      simp only [hcm] at h
      obtain ⟨_, r2, e2, h⟩ := V.bind_ok h
      obtain ⟨s1, r3, e3, h⟩ := V.bind_ok h
      obtain ⟨_, r4, e4, h⟩ := V.bind_ok h
      simp only [Pure.pure, V.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      obtain ⟨hex, hdec⟩ := callPreOk_sound E F H wf e2 e4
      obtain ⟨h8, hw, hpre, hread, hwrite, hpost⟩ := symCallMut_sound E hmc hcm e3 H wf hq (.call F H.small) hex
      exact ⟨h8, hw, hpre, hdec, hread, hwrite, fun s2 post => ⟨post.1.trans (afterCall_back F.link hret h8), hpost s2 (Contract.leaves_of_post post (by rw [afterCall_rsp F.link]; omega))⟩⟩
    | none =>
      simp only [hcm] at h
      split at h
      · exact (refuse_ok h).elim
      · split at h
        · exact (refuse_ok h).elim
        · exact hplain h
  | none =>
    simp only [hmc] at h
    split at h
    · exact (refuse_ok h).elim
    · split at h
      · exact (refuse_ok h).elim
      · exact hplain h

end Ode
