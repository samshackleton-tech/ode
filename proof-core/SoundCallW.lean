import SoundSpecW
import SoundFrame
/-!
# Why the verifier's yes is right, 7b: a call of a function that writes an array for its caller

The called function writes one array for its caller, and may read it; its contract says of parts of the array what
definitions give of its arguments (`symCallWrites` of Core.lean). Here: what its contract asks is so of the state it starts
in; what it may touch, this function may touch; and of every state the contract lets it return in, what the verifier holds
after the call is so: each word of the array is the new unknown made for it, and the definition, used with what the function
was given, is the bytes of those words.
-/
namespace Ode
open Arithmetic

/-! ## What the verifier looked up before the call -/

theorem outPart_spec {ctx : Ctx} {s : Sym} {r n w : Nat} {o : Int} (h : outPart ctx s r n = some (w, o)) :
    ∃ (x : String) (b size : Nat), ctx.contract.outs[w]? = some (x, b, .const size) ∧ 0 ≤ o ∧ o + n ≤ size ∧ n % 4 = 0 ∧ 0 < n ∧ ∀ ρ : Nat → Int, ev ρ (s.reg r) = ρ b + o := by
  unfold outPart at h
  split at h
  · next w' off hf =>
    split at h
    · next o' size hc hw =>
      split at h
      · next hk =>
        obtain ⟨x, b, hw⟩ := Ctx.outSize_some hw
        obtain ⟨h0, _, hs, n4, pos⟩ := hk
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

/-- A key the verifier has looked at speaks only of unknowns in use and of terms of the table. -/
theorem Key.ok_wf {n t : Nat} {k : Key} (h : k.ok n t = true) : k.wf n t := by
  cases k with
  | num r => show r.coeff.length ≤ n; simpa [Key.ok] using h
  | counter r => show r.coeff.length ≤ n; simpa [Key.ok] using h
  | word w =>
    simp only [Key.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨fun i hi => by obtain ⟨p, mp, rfl⟩ := List.mem_map.mp hi; exact h.1 p mp, h.2⟩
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

theorem getD_mem {α : Type} (l : List α) (d : α) {k : Nat} (h : k < l.length) : l.getD k d ∈ l := by
  rw [getD_of_lt l d h]; exact List.getElem_mem h

/-! ## The names of the called function -/

/-- What `regionPart` has looked up: the part lies in one of this function's runs of bytes, at the address
the register holds, and is as long as the other register says. -/
theorem regionPart_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) {r b : Nat} {lenRow off n : Row} (hr : r < ctx.nreg)
    (h : regionPart ctx s r lenRow = some (b, off, n)) :
    ∃ k lb, ctx.contract.regions[k]? = some (b, lb) ∧ n = lenRow ∧ 0 ≤ ev ρ off ∧ (st.reg r : Int) = s0.reg b + ev ρ off ∧
      ev ρ off + ev ρ lenRow ≤ lb.val s0 ∧ still ctx s.facts s.mem k off (Lin.add off lenRow) = true := by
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
      obtain ⟨c1, c2, hst⟩ := hc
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
      exact ⟨k, len, hk, rfl, g1, by omega, by omega, hst⟩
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
  (∃ c : Int, (A : Int) = s0.reg RSP + c ∧ sp ≤ c ∧ c + n ≤ 0 ∧ 0 < n ∧ t.apart .frame c n = true) ∨
  (∃ (w : Nat) (x : String) (b m : Nat) (c : Int), ctx.contract.outs[w]? = some (x, b, .const m) ∧ (x, b, .const m) ∈ ctx.contract.inouts ∧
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
  rcases h with ⟨b, l, hm, h1, h2⟩ | ⟨c, h1, h2, h3, hn, _⟩ | ⟨w, x, b, m, c, hw, hio, h1, h2, h3, _⟩
  · exact Handed.region E hm h1 h2
  · exact Or.inl ⟨by omega, by omega, hn⟩
  · exact Handed.inout E hw hio (by omega) (by show _ ≤ s0.reg b + m; omega)

theorem Placed.apart {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (one : ctx.contract.shared = []) {sp : Int} {t : Target} {A B n : Nat} (hs : -(ctx.contract.stackAt s0 : Int) ≤ sp) (K : t.Ok ctx s0 sp B)
    (h : Placed ctx s0 sp t A n) : Apart B t.n A n := by
  unfold Apart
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
    rcases h with ⟨b, l, hm, h1, h2⟩ | ⟨c, h1, h2, h3, _, h4⟩ | ⟨w, x, b, m, c, hw, hio, h1, h2, h3, _⟩
    · have := (E.regionAt hm).2; omega
    · rcases Target.apart_iff.mp h4 with h4 | h4
      · exact absurd rfl h4
      · dsimp only at h4; omega
    · have := (E.outAt (List.mem_of_getElem? hw)).2; rw [show RegionLen.val s0 (.const m) = m from rfl] at this; omega
  | out w =>
    obtain ⟨x0, b0, m0, hw0, h0, _⟩ := i0
    obtain ⟨x', b', m', hw', _, hl⟩ := i1
    rw [hw0] at hw'; injection hw' with hw'; injection hw' with _ hw'; injection hw' with _ hm; subst hm
    simp only [Area.base, hw0] at ha
    have mem0 := List.mem_of_getElem? hw0
    rcases h with ⟨b, l, hm, h1, h2⟩ | ⟨c, h1, h2, h3, _, h4⟩ | ⟨w', x, b, m, c, hw, hio, h1, h2, h3, h4⟩
    · have := E.outRegion_none one mem0 hm; omega
    · have := (E.outAt mem0).2; omega
    · by_cases e : w' = w
      · subst e
        rw [hw0] at hw; injection hw with hw; injection hw with _ hw; injection hw with e1 e2; subst e1 e2
        rcases Target.apart_iff.mp h4 with h4 | h4
        · exact absurd rfl h4
        · dsimp only at h4; omega
      · have := E.outOut hw hw0 e; rw [show RegionLen.val s0 (.const m) = m from rfl] at this; omega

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
      refine ⟨Or.inr (Or.inl ⟨o, by omega, h1, h2, hn, hap⟩), words_found E N H wf ext hw (by omega) (fun _ => by simp only [Area.addr, Area.base]; omega) fun _ sp' h' => ?_⟩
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
      exact ⟨Or.inr (Or.inr ⟨w, x, b, size, o, hout, hio hout, hx, h0, h1, hap⟩),
        words_found E N H wf ext hws n4 (fun _ => by simp only [Area.addr, Area.base, hout]; omega) nofun⟩
    · cases h

theorem regionPart_given {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st s1 : State} {c : Contract} (N : Entered ctx s0 ρ s st c s1)
    (H : Holds ctx s0 ρ s st) {T : List Node} {sp : Int} {t : Target} {r b len : Nat} {row off m : Row} (hr : r ∈ c.argRegs) (hlen : ev ρ row = len) (h : regionPart ctx s r row = some (b, off, m)) :
    Placed ctx s0 sp t (s1.reg r) len ∧ WDen ctx s0 ρ T (.span b off m) (.bytes ((List.range len).map fun k => (s1.mem (s1.reg r + k)).val)) := by
  obtain ⟨j, lb, hj, rfl, o0, hreg, fit, hst⟩ := regionPart_sound E H (N.lt r hr) h
  have hm := List.mem_of_getElem? hj
  have hx := (N.reg r hr).trans (H.reg r (N.lt r hr)).symm
  refine ⟨Or.inl ⟨b, lb, hm, by omega, by omega⟩, ?_⟩
  rw [bytes_list]
  have e : (List.range len).map (fun k => Val.int (s1.mem (s1.reg r + k))) = (List.range (ev ρ m).toNat).map fun k => Val.int (s0.mem (s0.reg b + (ev ρ off).toNat + k)) := by
    rw [hlen, Int.toNat_natCast]
    refine List.map_congr_left fun k hk => ?_
    have := List.mem_range.mp hk
    rw [show s1.reg r + k = s0.reg b + ((ev ρ off).toNat + k) by omega, N.run b lb hm _ (by omega), Nat.add_assoc,
      (E.still H.facts H.entry H.mem H.pieces hj hst (k := (ev ρ off).toNat + k) (by omega) (by omega) (by rw [ev_add]; omega)).1]
  rw [e]; exact WDen.span b off m o0 (by omega)

/-- **What a called function is given, on words.** Its names mean what they are in the state it starts in, and each run that it is given to read lies apart from what it writes. -/
theorem calleeW_given {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st s1 : State} {c : Contract} (N : Entered ctx s0 ρ s st c s1)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {sp : Int} (hsp : s.sp = some sp) {T : Tab} (wfT : WF ctx { s with tab := T }) (ext : Ext s.terms T.list) {t : Target} {ids : List Nat} :
    ∀ (args : List (String × Kind)) (regs : List Nat) {env : List (String × WVal)}, (∀ r ∈ regs, r ∈ c.argRegs) →
      (∀ x r n, (x, r, n) ∈ inoutsIn c args regs → (List.range (n.val s1)).map (fun k => Val.int (s1.mem (s1.reg r + k))) = wordBytes (ids.map (den (inpOf ctx s0) ρ T.list))) →
      calleeW ctx c s ids t args regs = some env →
      EnvDen ctx s0 ρ T.list env (envIn c s1 args regs) ∧ ∀ r l, (r, l) ∈ regionsIn c args regs → Placed ctx s0 sp t (s1.reg r) (l.val s1)
  | [], _, env, _, _, h => by simp only [calleeW, Option.some.injEq] at h; subst h; simp [envIn, EnvDen, regionsIn]
  | _ :: _, [], env, _, _, h => by simp only [calleeW, Option.some.injEq] at h; subst h; simp [envIn, EnvDen, regionsIn]
  | (x, k) :: args, r :: regs, env, hr, hio, h => by
    have ih := fun {env'} => calleeW_given E N H wf hsp wfT ext (t := t) (ids := ids) args regs (env := env') (fun r' m => hr r' (List.mem_cons_of_mem _ m))
      (fun x' r' n' m => hio x' r' n' (mem_inoutsOf.mpr (runsIn_tail (x, k) r (mem_inoutsOf.mp m))))
    have hr0 := hr r (List.mem_cons_self ..)
    have parts : ∀ {f : Option WVal} {env}, (f.bind fun v => (calleeW ctx c s ids t args regs).map ((x, v) :: ·)) = some env →
        ∃ v env', f = some v ∧ calleeW ctx c s ids t args regs = some env' ∧ env = (x, v) :: env' := fun {f env} h => by
      obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨env', he, h⟩ := Option.map_eq_some_iff.mp h
      exact ⟨v, env', hv, he, h.symm⟩
    have pick : ∀ {a b : Option WVal} {v}, (a <|> b) = some v → a = some v ∨ b = some v := fun {a b v} h => by cases a with | none => exact Or.inr h | some _ => exact Or.inl h
    have words : ∀ {n : Nat} {v : WVal}, (wordRun ctx s t r n).map WVal.ofIds = some v →
        Placed ctx s0 sp t (s1.reg r) n ∧ WDen ctx s0 ρ T.list v (.bytes ((List.range n).map fun k => (s1.mem (s1.reg r + k)).val)) := fun {n v} h => by
      obtain ⟨ids', hw, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨g1, g2⟩ := wordRun_given E N H wf hsp ext hr0 hw
      exact ⟨g1, by rw [bytes_list, g2]; exact WDen.ofIds wfT ids'⟩
    have here : ∀ {l : RegionLen} {r' l'}, (r', l') ∈ (r, l) :: regionsIn c args regs → Placed ctx s0 sp t (s1.reg r) (l.val s1) →
        ((r', l') ∈ regionsIn c args regs → Placed ctx s0 sp t (s1.reg r') (l'.val s1)) → Placed ctx s0 sp t (s1.reg r') (l'.val s1) := fun {l r' l'} m h1 h2 => by
      rcases List.mem_cons.mp m with e | m
      · injection e with e1 e2; subst e1 e2; exact h1
      · exact h2 m
    cases k with
    | number =>
      obtain ⟨env', he, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨g1, g2⟩ := ih he
      refine ⟨⟨rfl, ?_, g1⟩, g2⟩
      have := WDen.num (ctx := ctx) (s0 := s0) (ρ := ρ) (T := T.list) (s.reg r)
      rwa [← N.reg r hr0] at this
    | array md e =>
      cases hl : c.lenOf e with
      | none =>
        have same : envIn c s1 ((x, .array md e) :: args) (r :: regs) = envIn c s1 args regs := by cases md <;> simp only [envIn, hl]
        rw [same, regionsIn, runsIn_none hl]
        exact ih (by cases md <;> simpa only [calleeW, hl] using h)
      | some l =>
      have hio := hio x r l
      rw [inoutsIn, runsIn_some hl] at hio
      rw [regionsIn, runsIn_some hl]
      cases md with
      | out => rw [regionsOf_out]; exact ih h
      | read =>
        simp only [calleeW, hl, ↓reduceIte] at h
        rw [regionsOf_read]
        simp only [envIn, hl]
        obtain ⟨v, env', hv, he, rfl⟩ := parts h
        obtain ⟨g1, g2⟩ := ih he
        have g : Placed ctx s0 sp t (s1.reg r) (l.val s1) ∧ WDen ctx s0 ρ T.list v (.bytes ((List.range (l.val s1)).map fun k => (s1.mem (s1.reg r + k)).val)) := by
          rcases pick hv with hv | hv
          · obtain ⟨⟨b, off, m⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hv
            exact regionPart_given E N H hr0 (N.lenRow wf hl).1 hp
          · obtain ⟨n, hn, hv⟩ := Option.bind_eq_some_iff.mp hv
            cases l with
            | reg _ => cases hn
            | const _ => cases hn; exact words hv
        exact ⟨⟨rfl, g.2, g1⟩, fun r' l' m => here m g.1 (g2 r' l')⟩
      | inout =>
        simp only [calleeW, hl, reduceCtorEq, ↓reduceIte] at h
        rw [regionsOf_inout]
        simp only [envIn, hl]
        obtain ⟨v, env', hv, he, rfl⟩ := parts h
        cases hv
        obtain ⟨g1, g2⟩ := ih he
        exact ⟨⟨rfl, by rw [bytes_list, hio (by rw [inoutsOf_inout]; exact List.mem_cons_self ..)]; exact WDen.ofIds wfT ids, g1⟩, g2⟩

/-! ## The words at entry that a call speaks of -/

/-- With words of runs put into it, the table is still one the verifier may hold, and has grown at most. -/
theorem inputs_table {nv : Nat} {T : Tab} (ok : TableOk nv T.list) (nodes : List Node) (hn : ∀ nd ∈ nodes, ∃ j k, nd = Node.input j k) :
    Ext T.list (termsOf intern nodes T).2.list ∧ TableOk nv (termsOf intern nodes T).2.list := by
  obtain ⟨e, ok, _, _, _⟩ := termsOf_step (mk := intern) (val := fun nd => match nd with | .input _ _ => 0 | _ => 0)
    (inp := fun _ _ => 0) (ρ := fun _ => 0) (nv := nv) (T0 := T.list) nodes T
    (fun a ma T _ okT => by
      obtain ⟨j, k, rfl⟩ := hn a ma
      exact input_step okT) (Ext.refl _) ok
  exact ⟨e, ok⟩

theorem WVal.unread_inputs (v : WVal) : ∀ nd ∈ v.unread, ∃ j k, nd = Node.input j k := by
  have among : ∀ (l : List WVal), ∀ nd ∈ l.filterMap (fun v => match v with | .pword r k => some (Node.input r k) | _ => none), ∃ j k, nd = Node.input j k := fun l nd m => by
    obtain ⟨v, _, h⟩ := List.mem_filterMap.mp m
    split at h
    · injection h with h; exact ⟨_, _, h.symm⟩
    · cases h
  intro nd m
  unfold WVal.unread at m
  split at m
  · exact ⟨_, _, List.mem_singleton.mp m⟩
  · exact among _ nd m
  · exact among _ nd m
  · cases m

theorem withUnread_table {ctx : Ctx} {s : Sym} {T : Tab} {env : List (String × WVal)} {args : SExpr} {nv : Nat} (ok : TableOk nv T.list) :
    Ext T.list (withUnread ctx s T env args).list ∧ TableOk nv (withUnread ctx s T env args).list := by
  unfold withUnread
  split
  · refine inputs_table ok _ fun nd m => ?_
    obtain ⟨l, ml, m⟩ := List.mem_flatten.mp m
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ml
    exact v.unread_inputs nd m
  · exact ⟨Ext.refl _, ok⟩

/-- What `callWords` has looked up. -/
theorem callWords_spec {ctx : Ctx} {s s1 : Sym} {c : Contract} {changes : Bool} {t : Target} {parts : List (Nat × Nat × Ensure)} {plan : CallW}
    (h : callWords ctx s c changes t parts = .ok (s1, plan)) :
    ∃ ids env, wordsFound (callFrameTouch ctx (callTouch ctx s c) c) changes t = .ok (ids, s1) ∧ calleeW ctx c s1 ids t c.args c.argRegs = some env ∧
      plan.t = t ∧ callPromises ctx s1 plan.tab env parts = .ok plan.promises ∧ plan.says = callSays ctx { s1 with tab := plan.tab } t plan.promises ∧
      ∀ nv, TableOk nv s1.tab.list → Ext s1.tab.list plan.tab.list ∧ TableOk nv plan.tab.list := by
  unfold callWords at h
  split at h
  · cases h
  next ids s2 hf =>
  split at h
  · cases h
  next env he =>
  dsimp only at h
  split at h
  · next ps hps =>
    injection h with h; injection h with e1 e2; subst e1 e2
    refine ⟨ids, env, hf, he, rfl, hps, rfl, fun nv ok => ?_⟩
    dsimp only
    clear hps hf he
    generalize s2.tab = T at ok ⊢
    induction parts generalizing T with
    | nil => exact ⟨Ext.refl _, ok⟩
    | cons x more ih =>
      rw [List.foldl_cons]
      have one : Ext T.list (match x.2.2.value with | .call _ args => withUnread ctx s2 T env args | _ => T).list ∧
          TableOk nv (match x.2.2.value with | .call _ args => withUnread ctx s2 T env args | _ => T).list := by
        split
        · exact withUnread_table ok
        · exact ⟨Ext.refl _, ok⟩
      obtain ⟨g1, g2⟩ := ih _ one.2
      exact ⟨one.1.trans g1, g2⟩
  · cases h

/-! ## The state after the call -/

/-- The terms made for `m` new words, and the table with them. -/
def madeW (s : Sym) (m : Nat) : List Nat × List Node :=
  ((termsOf wAtom ((List.range m).map fun k => Lin.var (s.nvars + k)) s.tab).1,
   (termsOf wAtom ((List.range m).map fun k => Lin.var (s.nvars + k)) s.tab).2.list)

/-- The table with the terms of the new words: it has grown at most, is one the verifier may hold with the
new unknowns in use, has one term a word, each in the table. -/
theorem madeW_table {ctx : Ctx} {s : Sym} (wf : WF ctx s) (m : Nat) (inp : Nat → Nat → Nat) (ρ : Nat → Int) :
    Ext s.terms (madeW s m).2 ∧ TableOk (s.nvars + m) (madeW s m).2 ∧ (madeW s m).1.length = m ∧
    (∀ i ∈ (madeW s m).1, i < (madeW s m).2.length) ∧
    ∀ k, k < m → den inp ρ (madeW s m).2 ((madeW s m).1.getD k 0) = (ev ρ (Lin.var (s.nvars + k)) % W32i).toNat := by
  obtain ⟨ext, ok, len, lt, dn⟩ := termsOf_step (mk := wAtom) (val := fun r => (ev ρ r % W32i).toNat)
    (inp := inp) (ρ := ρ) (nv := s.nvars + m) (T0 := s.terms)
    ((List.range m).map fun k => Lin.var (s.nvars + k)) s.tab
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
theorem promiseFacts_wf {ps : List CallPromise} {n t nv t' : Nat} {ids : List Nat}
    (le : n ≤ nv) (let' : t ≤ t') (hkeys : ∀ p ∈ ps, ∀ k ∈ p.keys, k.wf n t) (lt : ∀ i ∈ ids, i < t') :
    ∀ k ∈ promiseFacts ps ids, k.wf nv t' := by
  intro k mk
  obtain ⟨p, mp, rfl⟩ := List.mem_map.mp mk
  exact ⟨fun k' mk' => Key.wf_mono le let' (hkeys p mp k' mk'), fun i mi => lt i (CallPromise.mem_of mi)⟩

/-- What the promises of a call say of the words `nums` it has written: each definition gives of its things the bytes of the words that
the promise speaks of. -/
def PromisesSay (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (T : List Node) (ps : List CallPromise) (nums : List Nat) : Prop :=
  ∀ p ∈ ps, ∃ d, findDef ctx.defs p.g = some d ∧ d.params.length = p.keys.length ∧
    Value ctx.defs (d.params.zip (p.keys.map (Key.val ctx s0 ρ T))) d.body (.list (wordBytes (p.of nums)))

/-- They say it still where the table has grown, and unknowns have been added. -/
theorem PromisesSay.mono {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {T T' : List Node} {n : Nat} {ps : List CallPromise} {nums : List Nat}
    (hkeys : ∀ p ∈ ps, ∀ k ∈ p.keys, k.wf n T.length) (a : Agree n ρ ρ') (hw : WFT T)
    (ha : ∀ (j : Nat) (r : Row), T[j]? = some (Node.atom r) → bounded n r) (e : Ext T T') (h : PromisesSay ctx s0 ρ T ps nums) : PromisesSay ctx s0 ρ' T' ps nums := fun p mp => by
  obtain ⟨d, hd, hlen, hval⟩ := h p mp
  exact ⟨d, hd, hlen, by rwa [List.map_congr_left fun k mk => Key.val_mono (hkeys p mp k mk) a hw ha e]⟩

/-- The facts a call adds are so, where the promises are and `ids` are the terms of the words written. -/
theorem promiseFacts_hold {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {T : List Node} {ps : List CallPromise} {ids nums : List Nat}
    (emap : ids.map (fun i => den (inpOf ctx s0) ρ T i) = nums) (hsay : PromisesSay ctx s0 ρ T ps nums) : ∀ k ∈ promiseFacts ps ids, k.holds ctx s0 ρ T := by
  intro k mk
  obtain ⟨p, mp, rfl⟩ := List.mem_map.mp mk
  obtain ⟨d, hd, hlen, hval⟩ := hsay p mp
  exact ⟨d, hd, hlen, by rwa [← CallPromise.of_map, emap]⟩

/-- What the unknowns are when `nums` are the values of those from `n` on. -/
def newWords (n : Nat) (ρ : Nat → Int) (nums : List Nat) : Nat → Int := fun k => if n ≤ k ∧ k < n + nums.length then (nums.getD (k - n) 0 : Int) else ρ k

theorem newWords_agree (n : Nat) (ρ : Nat → Int) (nums : List Nat) : Agree n ρ (newWords n ρ nums) := fun k hk => by
  show ρ k = if n ≤ k ∧ k < n + nums.length then (nums.getD (k - n) 0 : Int) else ρ k
  rw [if_neg (by omega)]

theorem newWords_at (n : Nat) (ρ : Nat → Int) (nums : List Nat) {k : Nat} (hk : k < nums.length) : newWords n ρ nums (n + k) = nums.getD k 0 := by
  show (if n ≤ n + k ∧ n + k < n + nums.length then (nums.getD (n + k - n) 0 : Int) else ρ (n + k)) = nums.getD k 0
  rw [if_pos (by omega), Nat.add_sub_cancel_left]

/-- New words are known, the numbers `nums`, and of them what the promises say: what the state said stays so. -/
theorem newWords_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {nums : List Nat} (hlt : ∀ v ∈ nums, v < W32)
    {ps : List CallPromise} (hkeys : ∀ p ∈ ps, ∀ k ∈ p.keys, k.wf s.nvars s.terms.length) (hsay : PromisesSay ctx s0 ρ s.terms ps nums) {m : Nat} (hlen : nums.length = m) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (s.newWords m ps).2 st ∧ (∀ i ∈ (s.newWords m ps).1, i < (s.newWords m ps).2.terms.length) ∧
      (∀ k, k < m → den (inpOf ctx s0) ρ' (s.newWords m ps).2.terms ((s.newWords m ps).1.getD k 0) = nums.getD k 0) ∧
      (∀ k, k < m → ρ' (s.nvars + k) = nums.getD k 0) ∧ Ext s.terms (s.newWords m ps).2.terms := by
  have ag := newWords_agree s.nvars ρ nums
  have C0 := Carried.unknowns H wf ag (Nat.le_add_right s.nvars m)
  obtain ⟨ext, ok, len, lt, dn⟩ := madeW_table wf m (inpOf ctx s0) (newWords s.nvars ρ nums)
  have C1 := Carried.terms C0.holds C0.wf (t' := (termsOf wAtom ((List.range m).map fun k => Lin.var (s.nvars + k)) s.tab).2) ext ok
  have small : ∀ k, k < m → nums.getD k 0 < W32 := fun k hk => hlt _ (getD_mem _ _ (by omega))
  have hden : ∀ k, k < m → den (inpOf ctx s0) (newWords s.nvars ρ nums) (madeW s m).2 ((madeW s m).1.getD k 0) = nums.getD k 0 := fun k hk => by
    rw [dn k hk, ev_var, newWords_at _ _ _ (by omega)]
    have := small k hk
    unfold W32 at this
    unfold W32i
    omega
  have below : ∀ v, s.nvars ≤ v → v < s.nvars + m → 0 ≤ newWords s.nvars ρ nums v ∧ newWords s.nvars ρ nums v < W32i := fun v h1 h2 => by
    obtain ⟨k, rfl⟩ := Nat.le.dest h1
    have := small k (by omega)
    rw [newWords_at _ _ _ (by omega)]
    unfold W32 at this; unfold W32i; omega
  refine ⟨newWords s.nvars ρ nums, ⟨ag, Nat.le_add_right _ _,
    { C1.holds with known := fun k mk => (List.mem_append.mp mk).elim (promiseFacts_hold ?_ (hsay.mono hkeys ag wf.words.table wf.words.atoms ext) k) fun mk => (List.mem_cons.mp mk).elim (fun e => e ▸ below) (C1.holds.known k) },
    { C1.wf with known := fun k mk => (List.mem_append.mp mk).elim (promiseFacts_wf (Nat.le_add_right _ _) ext.le hkeys lt k) fun mk => (List.mem_cons.mp mk).elim (fun e => e ▸ Nat.le_refl _) (C1.wf.known k), words := C1.wf.words.mono rfl rfl (Nat.le_refl _) }, ext⟩,
    lt, hden, fun k hk => newWords_at _ _ _ (by omega), ext⟩
  apply List.ext_getElem
  · rw [List.length_map]; exact len.trans hlen.symm
  · intro k h1 h2
    rw [List.length_map] at h1
    exact (List.getElem_map ..).trans ((congrArg (den _ _ _) (getD_of_lt _ 0 h1).symm).trans ((hden k (by omega)).trans (getD_of_lt _ 0 h2)))

/-- Terms that are the words which memory holds from an address on: so they are known to stand there. -/
theorem words_so {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {T : List Node} {ids : List Nat} {mem : Nat → Byte} {b n : Nat} (n4 : n % 4 = 0)
    (h : ∀ k, k < n / 4 → den (inpOf ctx s0) ρ T (ids.getD k 0) = load mem (b + 4 * k) 4) (o : Int) {k : Nat} (hk : k < n) :
    (Says.words ids).so ctx s0 ρ T o (o + k) (mem (b + k)) := fun j hj => by
  rw [show ((o + (k : Int) - o) / 4).toNat = k / 4 by omega] at hj
  have := h (k / 4) (by omega)
  rw [List.getD_eq_getElem?_getD, hj] at this
  rw [show ((o + (k : Int) - o) % 4).toNat = k % 4 by omega, show den (inpOf ctx s0) ρ T j = _ from this, load_byteAt_gen 4 _ (k % 4) mem (by omega)]
  congr 2; omega

/-- An array whose bytes are known is one of which reads may be named. -/
theorem SpanSource.of_bytes {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {v : SVal} {n : Nat} {bs : List Nat} (hl : mutValLen ctx v = some n) (va : v.valid ctx s0 ρ)
    (hs : semv ctx s0 ρ v = .bytes bs) (len : bs.length = n) (small : ∀ b ∈ bs, b < 256) : ∃ f, SpanSource ctx s0 ρ v n f ∧ ∀ k, k < n → f k = bs.getD k 0 := by
  have plain : (∃ bs, mutValLen ctx v = some n ∧ v.valid ctx s0 ρ ∧ semv ctx s0 ρ v = .bytes bs ∧ bs.length = n ∧ (∀ b ∈ bs, b < 256) ∧ (fun k => bs.getD k 0) = fun k => bs.getD k 0) :=
    ⟨bs, hl, va, hs, len, small, rfl⟩
  cases v with
  | region r =>
    simp only [mutValLen] at hl
    split at hl
    · next base m hr =>
      injection hl with hl; subst hl
      simp only [semv, hr] at hs
      have := Val.bytes_inj hs; subst this
      refine ⟨_, ⟨base, .const m, hr, rfl, rfl⟩, fun k hk => ?_⟩
      simp only [runBytes, RegionLen.val, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl
    · cases hl
  | inRun w =>
    obtain ⟨_, base, hr⟩ := Ctx.outSize_some (show ctx.outSize w = some n from hl)
    simp only [semv, hr] at hs
    have := Val.bytes_inj hs; subst this
    refine ⟨_, ⟨_, base, _, hr, rfl, rfl⟩, fun k hk => ?_⟩
    simp only [runBytes, RegionLen.val, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl
  | _ => exact ⟨fun k => bs.getD k 0, ⟨bs, hl, va, hs, len, small, rfl⟩, fun _ _ => rfl⟩

/-- **The words of the array that was written last are named**: new unknowns, of which it is known what they are. What the state said stays so. -/
theorem Sym.nameWords_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {a : Area} {lo : Int} {n : Nat} {ps : List CallPromise} (n4 : n % 4 = 0) (hin : ∀ k : Nat, k < n → a.inside ctx s0 (lo + k)) (add : ∀ k : Nat, k < n → a.addr ctx s0 (lo + k) = a.addr ctx s0 lo + k)
    (hkeys : ∀ p ∈ ps, ∀ k ∈ p.keys, k.wf s.nvars s.terms.length)
    (hsay : PromisesSay ctx s0 ρ s.terms ps ((List.range (n / 4)).map fun k => load st.mem (a.addr ctx s0 lo + 4 * k) 4)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (s.nameWords ctx a lo n ps) st ∧ ∀ m, MemMarksOk ctx s0 ρ s.mem m → MemMarksOk ctx s0 ρ' (s.nameWords ctx a lo n ps).mem m := by
  unfold Sym.nameWords
  split
  · next q older hmem =>
    split
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, hlo⟩, hlen⟩ := hc
      have elo : ∀ ρ : Nat → Int, ev ρ q.lo = lo := fun ρ => ev_isConst hlo
      have elen : ∀ ρ : Nat → Int, ev ρ q.len = n := fun ρ => ev_isConst hlen
      have mq : q ∈ s.mem := by rw [hmem]; exact List.mem_cons_self ..
      have top : ∀ {ρ : Nat → Int} {x : Int}, q.has ρ q.area x → newest ρ q.area x s.mem = some q := fun h => by rw [hmem]; exact newest_cons_has h
      have has : ∀ {ρ : Nat → Int} {k : Nat}, k < n → q.has ρ q.area (lo + k) := fun {ρ k} hk => ⟨rfl, by rw [elo]; omega, by rw [Piece.ev_hi, elo, elen]; omega⟩
      have so : ∀ k : Nat, k < n → ∀ y ∈ q.says, y.so ctx s0 ρ s.terms lo (lo + k) (st.mem (q.area.addr ctx s0 (lo + k))) := fun k hk y hy => by
        have := (H.pieces.so _ _ _ (top (has hk))).says y hy; rwa [elo] at this
      -- the words
      obtain ⟨ρ1, C1, lt, hden, hnew, ext⟩ := newWords_sound H wf (nums := (List.range (n / 4)).map fun k => load st.mem (q.area.addr ctx s0 lo + 4 * k) 4)
        (fun v mv => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp mv; exact load_lt st.mem _ 4) hkeys hsay (m := n / 4) (by simp)
      have word : ∀ k, k < n / 4 → ((List.range (n / 4)).map fun k => load st.mem (q.area.addr ctx s0 lo + 4 * k) 4).getD k 0 = load st.mem (q.area.addr ctx s0 lo + 4 * k) 4 := fun k hk => by
        rw [getD_of_lt _ _ (by simp; omega), List.getElem_map, List.getElem_range]
      dsimp only
      generalize hval : (q.says.findSome? fun x => match x with
        | .value v st => if Lin.isConst st == some lo && mutValLen ctx v == some n then some v else none
        | _ => none) = whole
      -- each is the read of four bytes of the value
      have named : ∀ (v' : Nat) (src : SVal) (o : Row) (w : Nat), (v', src, o, w) ∈ (whole.map (readsOf s.nvars n)).getD [] → (v' < s.nvars + n / 4 ∧ src.bounded (s.nvars + n / 4) ∧ bounded (s.nvars + n / 4) o) ∧
          ∃ n f, SpanSource ctx s0 ρ1 src n f ∧ 0 ≤ ev ρ1 o ∧ ev ρ1 o + (w : Int) ≤ (n : Int) ∧ validWidth w = true ∧ ρ1 v' = (loadN f (ev ρ1 o).toNat w : Int) := fun v' src o w m => by
        cases whole with
        | none => cases m
        | some v =>
          obtain ⟨k, hk, e⟩ := List.mem_map.mp m
          have hk := List.mem_range.mp hk
          injection e with e1 e; injection e with e2 e; injection e with e3 e4; subst e1 e2 e3 e4
          obtain ⟨y, my, hy⟩ := List.exists_of_findSome?_eq_some hval
          split at hy
          · next v0 start =>
            split at hy
            · next hc =>
              injection hy with hy; subst hy
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              have wy := (wf.pieces q mq).says _ my
              have va : v0.valid ctx s0 ρ := H.pieces.good q mq _ my
              obtain ⟨bs, len, small, hs⟩ := SVal.mut_bytes hc.2 va
              obtain ⟨f, src, hf⟩ := SpanSource.of_bytes hc.2 va hs len small
              refine ⟨⟨by omega, SVal.bounded_mono (Nat.le_add_right _ _) wy.1, bounded_const ..⟩, n, f, src.agree wy.1 C1.agree, by rw [ev_const]; omega, by rw [ev_const]; omega, by decide, ?_⟩
              rw [hnew k hk, word k hk, ev_const, show (4 * (k : Int)).toNat = 4 * k by omega, ← loadN_shift]
              refine congrArg _ (loadN_congr 4 fun j hj => ?_)
              rw [hf _ (by omega), getD_of_lt bs 0 (by omega), ← add _ (by omega)]
              exact so (4 * k + j) (by omega) _ my bs hs (4 * k + j) (by rw [ev_isConst hc.1]; omega) _ (List.getElem?_eq_getElem (by omega))
            · cases hy
          · cases hy
      generalize (whole.map (readsOf s.nvars n)).getD [] = spans at named ⊢
      have H1 : Holds ctx s0 ρ1 { (s.newWords (n / 4) ps).2 with spans := spans ++ s.spans } st :=
        { C1.holds with spans := fun v' src o w m => (List.mem_append.mp m).elim (fun m => (named v' src o w m).2) (C1.holds.spans v' src o w) }
      have W1 : WF ctx { (s.newWords (n / 4) ps).2 with spans := spans ++ s.spans } :=
        { C1.wf with spans := fun v' src o w m => (List.mem_append.mp m).elim (fun m => (named v' src o w m).1) (C1.wf.spans v' src o w), words := C1.wf.words.mono rfl rfl (Nat.le_refl _) }
      have at_ : ∀ k : Nat, q.area.addr ctx s0 (ev ρ1 q.lo + k) = q.area.addr ctx s0 (lo + k) := fun k => by rw [elo]
      have hin' : ∀ k : Nat, k < n → q.area.inside ctx s0 (ev ρ1 q.lo + k) := fun k hk => by rw [elo]; exact hin k hk
      refine ⟨ρ1, ⟨C1.agree, C1.mono, ?_, W1.write ⟨C1.wf.pieces q mq |>.lo, C1.wf.pieces q mq |>.len, fun y hy => ?_⟩, C1.ext⟩, fun m Mm => ?_⟩
      · refine Holds.write (q := { q with says := q.says ++ [.words (s.newWords (n / 4) ps).1] }) (mem := st.mem) E H1 (elen ρ1) hin' (fun _ _ => rfl) (fun y hy => ?_) (fun k hk y hy => ?_)
        · rcases List.mem_append.mp hy with hy | hy
          · exact C1.holds.pieces.good q mq y hy
          · rw [List.mem_singleton.mp hy]; trivial
        · dsimp only
          rw [elo]
          rcases List.mem_append.mp hy with hy | hy
          · have := (C1.holds.pieces.so _ _ _ (top (has hk))).says y hy; rwa [elo] at this
          · rw [List.mem_singleton.mp hy, add k hk]
            exact words_so n4 (fun k hk => by rw [hden k hk, word k hk]) lo hk
      · rcases List.mem_append.mp hy with hy | hy
        · exact (C1.wf.pieces q mq).says y hy
        · rw [List.mem_singleton.mp hy]; exact lt
      · have Mm1 := MemMarksOk.carry (s := s) (s' := (s.newWords (n / 4) ps).2) rfl wf C1.agree Mm
        exact MemMarksOk.write E H1 (elen ρ1) hin' (fun _ _ => rfl) (fun hq k hk => by dsimp only; rw [at_]; exact Mm1 _ _ q (top (has hk)) hq) Mm1
    · exact ⟨ρ, Carried.here H wf, fun _ Mm => Mm⟩
  · exact ⟨ρ, Carried.here H wf, fun _ Mm => Mm⟩

/-- **What is so when a function has returned that wrote words for this one**: `plan` says where, what is promised of them, and what else is so. -/
theorem AtCall.wrote {ctx : Ctx} {p q : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} {c : Contract} {quiet : Bool} {d : Nat} {entry : State} {sp : Int} (A : AtCall ctx q s0 ρ s st c d entry sp)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {plan : CallW} (tab : plan.tab = s.tab) {run : String} {r : Nat}
    (houts : c.outs = [(run, r, .const plan.t.n)]) (K : plan.t.Ok ctx s0 sp (entry.reg r)) (hkeys : ∀ p ∈ plan.promises, ∀ k ∈ p.keys, k.wf s.nvars s.terms.length)
    {s2 : State} (post : c.leaves ctx.defs entry s2 (st.reg RSP))
    (hsay : PromisesSay ctx s0 ρ s.terms plan.promises ((List.range (plan.t.n / 4)).map fun k => load s2.mem (entry.reg r + 4 * k) 4))
    (hsays : ∀ y ∈ plan.says, y.wf s.nvars s.terms.length ∧ y.good ctx s0 ρ plan.t.o (plan.t.o + plan.t.n) ∧
      ∀ k : Nat, k < plan.t.n → y.so ctx s0 ρ s.terms plan.t.o (plan.t.o + k) (s2.mem (entry.reg r + k))) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (s.afterCallW c sp plan quiet) s2 ∧ ρ' (s.nvars + c.retReg) = s2.reg c.retReg ∧
      s.nvars + c.regs ≤ (s.afterCallW c sp plan quiet).nvars ∧ CallMarkEffect ctx s0 c quiet entry ρ s ρ' (s.afterCallW c sp plan quiet) := by
  have Hafter := A.after E H wf post
  obtain ⟨t, ps, tb, says⟩ := plan
  dsimp only at tab houts K hkeys hsay hsays
  subst tab
  obtain ⟨pos, n4, ins, low, addr⟩ := K
  have i0 : t.a.inside ctx s0 t.o := by have := ins 0 pos; rwa [Int.ofNat_zero, Int.add_zero] at this
  have add : ∀ k : Nat, t.a.addr ctx s0 (t.o + k) = entry.reg r + k := fun k => by rw [addr]; exact E.addr_add i0
  have outside : ∀ {x}, (∀ k : Nat, k < t.n → x ≠ t.a.addr ctx s0 (t.o + k)) → c.inOut entry x = false := fun {x} hx => by
    simp only [Contract.inOut, houts, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    show ¬ entry.reg r ≤ x ∨ ¬ x < entry.reg r + t.n
    by_cases g : entry.reg r ≤ x
    · right; intro g2; exact hx (x - entry.reg r) (by omega) (by rw [add]; omega)
    · exact Or.inl g
  -- the words, and what is known of them
  have wt := afterCall_wf wf c A.enter.regs sp
  have ag0 := afterRho_agree c.regs s.nvars ρ s2
  obtain ⟨ρ', C1, lt, hden, _, ext⟩ := newWords_sound Hafter wt (nums := (List.range (t.n / 4)).map fun k => load s2.mem (entry.reg r + 4 * k) 4)
    (fun v mv => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp mv; exact load_lt s2.mem _ 4) (fun p mp k mk => Key.wf_mono (Nat.le_add_right _ _) (Nat.le_refl _) (hkeys p mp k mk))
    (hsay.mono hkeys ag0 wf.words.table wf.words.atoms (Ext.refl _)) (m := t.n / 4) (by simp)
  obtain ⟨ag', _, H1, W1, _⟩ := C1
  have ag : Agree s.nvars ρ ρ' := Agree.trans (Nat.le_add_right _ _) ag0 ag'
  have hret' : ρ' (s.nvars + c.retReg) = s2.reg c.retReg := by
    have hr := (retReg_spec c).1
    rw [← ag' _ (show _ < s.nvars + c.regs by omega)]; exact afterRho_new c.regs s.nvars ρ s2 hr
  have hlen : ev ρ' (Lin.const (t.n : Int)) = t.n := ev_const ..
  have ins' : ∀ k : Nat, k < t.n → t.a.inside ctx s0 (ev ρ' (Lin.const t.o) + k) := fun k hk => by rw [ev_const]; exact ins k hk
  refine ⟨ρ', ⟨ag, Nat.le_trans (Nat.le_add_right _ c.regs) (Nat.le_add_right _ _), ?_, ?_, ext⟩, hret', Nat.le_add_right _ _, fun m m' hm hc Mm => ?_⟩
  · refine Holds.write (mem := s2.mem) (n := t.n) E H1 hlen ins' (fun y hy => ?_) (fun y hy => ?_) (fun k hk y hy => ?_)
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
      · exact words_so n4 (fun k hk => by rw [hden k hk, getD_of_lt _ _ (by simp; omega), List.getElem_map, List.getElem_range]) t.o hk
      · exact Says.so_mono (hsays y hy).1 ag wf.words.table wf.words.atoms ext ((hsays y hy).2.2 k hk)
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
      simp only [Contract.inOut, houts, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq]
      show entry.reg r ≤ _ ∧ _ < entry.reg r + t.n; omega

/-! ## What the contract promises of the words -/

/-- What `callPromise` has looked up. -/
theorem callPromise_spec {ctx : Ctx} {s : Sym} {T : Tab} {env : List (String × WVal)} {lo n : Nat} {g : String} {args : SExpr} {p : CallPromise}
    (h : callPromise ctx s T env lo n g args = .ok p) :
    own.contains g = false ∧ g ≠ "len" ∧ ∃ vs d keys, p = ⟨lo, n, g, keys⟩ ∧
      wevalList (weval ctx T { s with tab := T } WFUEL env) args = some vs ∧ findDef ctx.defs g = some d ∧
      flatKeys T { s with tab := T } (vs.map (byteNum ctx s)) = some keys ∧ (∀ k ∈ keys, k.wf s.nvars T.list.length) ∧ d.params.length = keys.length := by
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

/-- What `callPromises` has looked up of its first part, and of the others. -/
theorem callPromises_cons {ctx : Ctx} {s : Sym} {T : Tab} {env : List (String × WVal)} {o m : Nat} {e : Ensure} {more : List (Nat × Nat × Ensure)} {ps : List CallPromise}
    (h : callPromises ctx s T env ((o, m, e) :: more) = .ok ps) :
    ∃ g args p ps', ps = p :: ps' ∧ o % 4 = 0 ∧ m % 4 = 0 ∧ e.value = .call g args ∧
      callPromise ctx s T env (o / 4) (m / 4) g args = .ok p ∧ callPromises ctx s T env more = .ok ps' := by
  unfold callPromises at h
  split at h
  · cases h
  next hr =>
    have hr' : o % 4 = 0 ∧ m % 4 = 0 := by simpa using hr
    split at h
    next g args hv =>
      split at h
      next p ps' hp hps => injection h with h; exact ⟨g, args, p, ps', h.symm, hr'.1, hr'.2, hv, hp, hps⟩
      next => cases h
      next => cases h
    next => cases h

/-- What the promises of a call are used with is in order. -/
theorem callPromises_wf {ctx : Ctx} {s : Sym} {T : Tab} {env : List (String × WVal)} : ∀ {parts : List (Nat × Nat × Ensure)} {ps : List CallPromise},
    callPromises ctx s T env parts = .ok ps → ∀ p ∈ ps, ∀ k ∈ p.keys, k.wf s.nvars T.list.length
  | [], ps, h, p, mp => by simp only [callPromises] at h; injection h with h; subst h; cases mp
  | (o, m, e) :: more, ps, h, p, mp => by
    obtain ⟨g, args, p0, ps', rfl, _, _, _, hp, hps⟩ := callPromises_cons h
    rcases List.mem_cons.mp mp with rfl | mp
    · obtain ⟨_, _, _, _, _, rfl, _, _, _, hk, _⟩ := callPromise_spec hp; exact hk
    · exact callPromises_wf hps p mp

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

/-- The things a definition is used with, as the evaluator gives them, are what the keys found for them stand for. -/
theorem args_keys {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} {T : Tab} {env : List (String × WVal)} {env' : List (String × Val)} {args : SExpr} {vs : List WVal} {keys : List Key}
    (HT : Holds ctx s0 ρ { s with tab := T } st) (wfT : WF ctx { s with tab := T }) (henv : EnvDen ctx s0 ρ T.list env env')
    (hwl : wevalList (weval ctx T { s with tab := T } WFUEL env) args = some vs) (hfk : flatKeys T { s with tab := T } (vs.map (byteNum ctx s)) = some keys)
    {f2 : Nat} {as : List Val} (has : evalList (evalSpec ctx.defs f2 env') args = some as) : as = keys.map (Key.val ctx s0 ρ T.list) := by
  obtain ⟨B, hB⟩ := held_bound HT
  obtain ⟨as', eas, das⟩ := wevalList_sound (ev' := evalSpec ctx.defs (2 * WFUEL + B) env')
    (fun e' v' hv' => weval_sound HT wfT hB WFUEL env _ e' v' hv' henv) args vs hwl
  have a1 := evalList_mono (ev' := evalSpec ctx.defs (max f2 (2 * WFUEL + B)) env') (fun a v hh => evalSpec_mono ctx.defs f2 hh _ (Nat.le_max_left _ _)) args has
  have a2 := evalList_mono (ev' := evalSpec ctx.defs (max f2 (2 * WFUEL + B)) env') (fun a v hh => evalSpec_mono ctx.defs (2 * WFUEL + B) hh _ (Nat.le_max_right _ _)) args eas
  rw [a1] at a2; injection a2 with a2
  rw [a2]; exact flatKeys_den HT wfT (byteNums_sound HT das) hfk

/-- What a call of a function that writes a run may be taken by: shown from where the runs lie. -/
theorem AtCall.preW {ctx : Ctx} {p q : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} {c : Contract} {d : Nat} {entry : State} {sp : Int} (A : AtCall ctx q s0 ρ s st c d entry sp)
    (H : Holds ctx s0 ρ s st) (hq : q.fits)
    {t : Target} {run : String} {r : Nat} (houts : c.outs = [(run, r, .const t.n)]) (K : t.Ok ctx s0 sp (entry.reg r))
    (hio : c.inouts = [] ∨ c.inouts = [(run, r, .const t.n)] ∧ Handed ctx s0 (ctx.contract.perm s0).read (st.reg RSP) (entry.reg r) t.n)
    (regions : ∀ r l, (r, l) ∈ c.regions → Placed ctx s0 sp t (entry.reg r) (l.val entry)) :
    c.pre q entry ∧ (∀ a, (c.perm entry).read a = true → (ctx.contract.perm s0).read a = true) ∧
    (∀ a, (c.perm entry).write a = true → (ctx.contract.perm s0).write a = true) := by
  have hs : -(ctx.contract.stackAt s0 : Int) ≤ sp := by have := A.low; omega
  have single : ∀ {x r' m}, (x, r', m) ∈ c.outs → r' = r ∧ m = .const t.n := fun {x r' m} hm => by
    rw [houts, List.mem_singleton] at hm; injection hm with _ hm; injection hm with h1 h2; exact ⟨h1, h2⟩
  refine A.pre E H hq (fun r l m => (regions r l m).handed E A.here) (fun x r' m hm => ?_)
    (fun x r' m hm => by obtain ⟨rfl, rfl⟩ := single hm; exact K.handed E A.here) (by rw [houts]; exact List.pairwise_singleton _ _)
    (fun x r' m hm r'' l m' => Or.inl (A.extra.one.elim (fun one => by obtain ⟨rfl, rfl⟩ := single hm; exact (regions r'' l m').apart E one hs K) fun one => A.extra.apart one hm m'))
  rcases hio with hio | ⟨hio, h⟩
  · rw [hio] at hm; cases hm
  · rw [hio, List.mem_singleton] at hm; injection hm with _ hm; injection hm with h1 h2; subst h1 h2; exact h

private theorem mapM_word32 {s : Sym} :
    ∀ {ids : List Nat} {vs : List SVal},
      (ids.mapM fun id => match s.tab.arr[id]? with
        | some (Node.atom r) =>
          if isWord32Row s r then some (SVal.lin r)
          else (divided s r W32i).map fun q => SVal.lin (Lin.var (q + 1))
        | _ => none) = some vs →
      ∃ rs : List Row, vs = rs.map .lin ∧ ∃ hlen : rs.length = ids.length,
        ∀ k (hk : k < ids.length), ∃ r,
          s.tab.arr[ids[k]]? = some (.atom r) ∧
          ((isWord32Row s r = true ∧ rs[k]'(hlen ▸ hk) = r) ∨
           (∃ q, divided s r W32i = some q ∧ rs[k]'(hlen ▸ hk) = Lin.var (q + 1)))
  | [], vs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, rfl, fun k hk => by cases hk⟩
  | id :: rest, vs, h => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨v0, hv0, vs', hvs', rfl⟩ := h
    cases hget : s.tab.arr[id]? with
    | none => simp [hget] at hv0
    | some nd =>
      cases nd with
      | atom r0 =>
        simp only [hget] at hv0
        split at hv0
        next hw0 =>
          injection hv0 with hv0; subst hv0
          obtain ⟨rs', rfl, hlen', hall'⟩ := mapM_word32 hvs'
          refine ⟨r0 :: rs', rfl, by simp [hlen'], fun k hk => ?_⟩
          cases k with
          | zero => exact ⟨r0, hget, Or.inl ⟨hw0, rfl⟩⟩
          | succ k' => exact hall' k' (by simpa using hk)
        next =>
          obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hv0
          obtain ⟨rs', rfl, hlen', hall'⟩ := mapM_word32 hvs'
          refine ⟨Lin.var (q + 1) :: rs', rfl, by simp [hlen'], fun k hk => ?_⟩
          cases k with
          | zero => exact ⟨r0, hget, Or.inr ⟨q, hq, rfl⟩⟩
          | succ k' => exact hall' k' (by simpa using hk)
      | _ => simp [hget] at hv0

private theorem keyToSVal_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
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
          have hoff : ev ρ off = 0 := by rw [beq_iff_eq.mp h1, ev_const]
          have hlen : ev ρ len = rlen.val s0 := by
            rw [beq_iff_eq.mp h2]; exact RegionLen.ev_row H.entry rlen (regions_lt hmem).2
          refine ⟨trivial, trivial, ?_⟩
          simp only [semv, hget, Val.bytes, runBytes, Key.val, hoff, hlen, Int.toNat_zero, Nat.add_zero, Int.toNat_natCast, List.map_map]
          rfl
        next =>
          injection h with h; subst h
          refine ⟨hwf, trivial, ?_⟩
          simp only [semv, hget, Val.bytes, sliceBytes, Key.val, List.map_map]
          rfl
  | wbytes ids =>
    simp only [keyToSVal, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h
    split at h
    · next v0 h1 =>
      injection h with h; subst h
      obtain ⟨p', _, hp⟩ := List.exists_of_findSome?_eq_some h1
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
          · intro k h1' h2'
            have hk : k < 4 * ids.length := by simpa using h2'
            have i0 : Area.frame.inside ctx s0 o := by have := ins 0 (by omega); simpa using this
            have := (hm k hk).2
            rw [ev_const, E.addr_add i0, List.getElem?_eq_getElem (by omega)] at this
            injection this with this
            simp only [List.getElem_map, List.getElem_range]; rw [this]
        · cases hp
      · cases hp
    · obtain ⟨vs, hmap, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rs, rfl, hlen, hall⟩ := mapM_word32 hmap
      have hpos32 : (0 : Int) < W32i := by decide
      have hitem : ∀ k (hk : k < rs.length),
          bounded s.nvars rs[k] ∧ 0 ≤ ev ρ rs[k] ∧ (ev ρ rs[k]).toNat < 256 ^ 4 ∧
          den (inpOf ctx s0) ρ s.terms (ids[k]'(by omega)) = (ev ρ rs[k]).toNat := fun k hk => by
        obtain ⟨r, hget, hcase⟩ := hall k (by omega)
        have hn' : s.terms[ids[k]'(by omega)]? = some (.atom r) := by
          simpa [Sym.terms, Tab.list] using hget
        have hden0 : den (inpOf ctx s0) ρ s.terms (ids[k]'(by omega)) = (ev ρ r % W32i).toNat := by
          have := den_node (inp := inpOf ctx s0) (ρ := ρ) wf.words.table hn'
          simpa [Node.value] using this
        rcases hcase with ⟨hw, hr⟩ | ⟨q, hd, hr⟩
        · rw [hr]
          have ⟨r0, ru⟩ := isWord32Row_sound H hw
          have hbd := wf.words.atoms _ _ hn'
          refine ⟨hbd, r0, by unfold W32i at ru; omega, ?_⟩
          rw [hden0, Int.emod_eq_of_lt r0 (by unfold W32i at ru ⊢; omega)]
        · rw [hr]
          obtain ⟨_, hk, _⟩ := divided_known H hd
          have hb := wf.known _ hk
          have hspec := divided_sound H hpos32 hd
          have hrem : ev ρ (Lin.var (q + 1)) = ev ρ r % W32i := by rw [ev_var]; exact hspec.2
          have hnn : 0 ≤ ev ρ r % W32i := Int.emod_nonneg _ (by omega)
          have hlt : ev ρ r % W32i < W32i := Int.emod_lt_of_pos _ hpos32
          refine ⟨bounded_var hb.2, by rw [hrem]; exact hnn, by rw [hrem]; unfold W32i at hnn hlt ⊢; omega, ?_⟩
          rw [hden0, hrem]
      have hbd : ∀ r ∈ rs, bounded s.nvars r := fun r hr => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr; exact (hitem k hk).1
      have hnn : ∀ r ∈ rs, 0 ≤ ev ρ r := fun r hr => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr; exact (hitem k hk).2.1
      have hlt : ∀ r ∈ rs, (ev ρ r).toNat < 256 ^ 4 := fun r hr => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr; exact (hitem k hk).2.2.1
      have hfl := frameList_sound (ctx := ctx) (s0 := s0) (ρ := ρ) (nv := s.nvars) (eb := 4)
        (Or.inr (Or.inr (Or.inl rfl))) hbd hnn hlt
      rw [← hlen]
      refine ⟨hfl.1, hfl.2.1, hfl.2.2.trans ?_⟩
      simp only [Key.val, Val.bytes, List.map_map, wordBytes_eq_range, List.length_map, ← hlen]
      congr 1
      refine List.map_congr_left fun k hk => ?_
      have hk' : k < rs.length * 4 := List.mem_range.mp hk
      have hd : k / 4 < rs.length := by omega
      have hdi : k / 4 < ids.length := by omega
      have hden := (hitem (k / 4) hd).2.2.2
      simp only [Function.comp_apply, List.getD, List.getElem?_map, List.getElem?_eq_getElem hd,
        List.getElem?_eq_getElem hdi, Option.map_some, Option.getD_some, hden]
  | word _ | counter _ | words _ => simp [keyToSVal] at h

private theorem listMapOption_keyToSVal {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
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
        obtain ⟨hb1, hv1, he1⟩ := keyToSVal_sound E H wf (hwf k (List.mem_cons_self)) hk
        obtain ⟨hlen, hb2, hv2, he2⟩ := listMapOption_keyToSVal E H wf ks svs (fun k' m => hwf k' (List.mem_cons_of_mem _ m)) hrest
        refine ⟨by simp [hlen], fun sv' m => ?_, fun sv' m => ?_, by simp [he1, he2]⟩
        · rcases List.mem_cons.mp m with rfl | m
          · exact hb1
          · exact hb2 sv' m
        · rcases List.mem_cons.mp m with rfl | m
          · exact hv1
          · exact hv2 sv' m

/-- What one promise says: its definition gives of its things the bytes of the words it speaks of. Memory (`mem`) holds the array from the address `A` on. -/
theorem promise_says {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} {T : Tab} {env : List (String × WVal)} {env' : List (String × Val)} {mem : Nat → Byte} {A n o m : Nat} {g : String} {args : SExpr}
    {p : CallPromise} (HT : Holds ctx s0 ρ { s with tab := T } st) (wfT : WF ctx { s with tab := T }) (henv : EnvDen ctx s0 ρ T.list env env') (hp : callPromise ctx s T env (o / 4) (m / 4) g args = .ok p)
    (o4 : o % 4 = 0) (m4 : m % 4 = 0) (fit : o + m ≤ n) (hval : Value ctx.defs env' (.call g args) (.bytes ((List.range m).map fun k => (mem (A + o + k)).val))) :
    ∃ d, findDef ctx.defs p.g = some d ∧ d.params.length = p.keys.length ∧
      Value ctx.defs (d.params.zip (p.keys.map (Key.val ctx s0 ρ T.list))) d.body (.list (wordBytes (p.of ((List.range (n / 4)).map fun k => load mem (A + 4 * k) 4)))) := by
  obtain ⟨hown, hglen, vs, d, keys, rfl, hwl, hfd, hfk, _, hdl⟩ := callPromise_spec hp
  rw [bytes_list] at hval
  obtain ⟨f2, as2, d2, ha2, hd2, _, hev2⟩ := call_def hown hglen hval
  rw [hfd] at hd2; injection hd2 with hd2; subst hd2
  refine ⟨d, hfd, hdl, f2, ?_⟩
  rw [← args_keys HT wfT henv hwl hfk ha2, hev2]
  have e := run_words mem (m / 4) (A + o)
  rw [show 4 * (m / 4) = m by omega] at e
  rw [e]; refine congrArg some (congrArg Val.list (congrArg wordBytes ?_))
  apply List.ext_getElem
  · simp only [CallPromise.of, List.length_map, List.length_range, List.length_take, List.length_drop]; omega
  · intro k h1 h2
    simp only [CallPromise.of, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    congr 1; omega

/-- **What the called function's contract says of the words it has written.** Memory (`mem`) holds the array from the address `A` on. Of each promise: its definition gives of its things
the bytes of the words it speaks of. -/
theorem promises_say {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} {T : Tab} {env : List (String × WVal)} {env' : List (String × Val)} {mem : Nat → Byte} {A n : Nat}
    (HT : Holds ctx s0 ρ { s with tab := T } st) (wfT : WF ctx { s with tab := T }) (henv : EnvDen ctx s0 ρ T.list env env') :
    ∀ {parts : List (Nat × Nat × Ensure)} {ps : List CallPromise}, callPromises ctx s T env parts = .ok ps →
      (∀ o m e, (o, m, e) ∈ parts → o + m ≤ n ∧ Value ctx.defs env' e.value (.bytes ((List.range m).map fun k => (mem (A + o + k)).val))) →
      PromisesSay ctx s0 ρ T.list ps ((List.range (n / 4)).map fun k => load mem (A + 4 * k) 4)
  | [], ps, h, _, p, mp => by simp only [callPromises] at h; injection h with h; subst h; cases mp
  | (o, m, e) :: more, ps, h, hp, p, mp => by
    obtain ⟨g, args, p0, ps', rfl, o4, m4, hv, hp0, hps⟩ := callPromises_cons h
    rcases List.mem_cons.mp mp with rfl | mp
    · obtain ⟨fit, hval⟩ := hp o m e (List.mem_cons_self ..)
      exact promise_says HT wfT henv hp0 o4 m4 fit (hv ▸ hval)
    · exact promises_say HT wfT henv hps (fun o' m' e' mm => hp o' m' e' (List.mem_cons_of_mem _ mm)) p mp

/-- What is said of the bytes that a call has written, beside the words that they are, is so: `mem` is the memory after it, `A` their address. -/
theorem callSays_sound {ctx : Ctx} {pr : Program} {s0 : State} (E : Setting ctx pr s0) {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {t : Target} {ps : List CallPromise} (hkeys : ∀ p ∈ ps, ∀ k ∈ p.keys, k.wf s.nvars s.terms.length) {mem : Nat → Byte} {A : Nat} (n4 : t.n % 4 = 0)
    (hsay : PromisesSay ctx s0 ρ s.terms ps ((List.range (t.n / 4)).map fun k => load mem (A + 4 * k) 4)) :
    ∀ y ∈ callSays ctx s t ps, y.wf s.nvars s.terms.length ∧ y.good ctx s0 ρ t.o (t.o + t.n) ∧ ∀ k : Nat, k < t.n → y.so ctx s0 ρ s.terms t.o (t.o + k) (mem (A + k)) := by
  intro y hy
  unfold callSays at hy
  split at hy
  next p =>
    split at hy
    next whole =>
      split at hy
      next vs hlm =>
        simp only [Bool.and_eq_true, beq_iff_eq] at whole
        obtain ⟨plo, pn⟩ := whole
        obtain ⟨hslen, hsb, hsv, hsem⟩ := listMapOption_keyToSVal E H wf p.keys vs (hkeys p (List.mem_cons_self ..)) hlm
        obtain ⟨d, hd, hdl, hv⟩ := hsay p (List.mem_cons_self ..)
        have all : p.of ((List.range (t.n / 4)).map fun k => load mem (A + 4 * k) 4) = (List.range (t.n / 4)).map fun k => load mem (A + 4 * k) 4 := by
          unfold CallPromise.of; rw [plo, List.drop_zero, List.take_of_length_le (by simp; omega)]
        have e := run_words mem (t.n / 4) A
        rw [show 4 * (t.n / 4) = t.n by omega] at e
        rw [all, ← e, ← hsem] at hv
        rcases List.mem_append.mp hy with hy | hy
        · exact listsBy_sound hsb hsv hd hv y hy
        · split at hy
          · -- what the definition gives, as one value
            rw [List.mem_singleton] at hy; subst hy
            rw [← bytes_list] at hv
            have va : (SVal.mutCall t.n p.g vs).valid ctx s0 ρ := ⟨SVal.validList_iff.mpr hsv, by
              rw [hd]; exact ⟨by omega, (List.range t.n).map fun k => (mem (A + k)).val, by simp, fun b hb => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb; exact (mem _).isLt, by rw [semvList_eq]; exact hv⟩⟩
            have hs : semv ctx s0 ρ (.mutCall t.n p.g vs) = .bytes ((List.range t.n).map fun k => (mem (A + k)).val) := by simp only [semv]; rw [semvList_eq, mutCallBytes_eq hd hv]
            refine ⟨⟨SVal.boundedList_iff.mpr hsb, bounded_const _ _⟩, va, fun k hk bs hbs j hj c' hc => ?_⟩
            have e := Val.bytes_inj (hbs.symm.trans hs)
            have ej : j = k := by rw [ev_const] at hj; omega
            subst e ej
            rw [List.getElem?_map, List.getElem?_range hk] at hc
            injection hc with hc
          · cases hy
      next => cases hy
    next => cases hy
  next => cases hy

/-! ## Where a called function writes, and what it finds there -/

/-- To put the words of runs into the table changes nothing of what is known. -/
theorem touches_sound {ctx : Ctx} {s0 : State} {st : State} : ∀ (l : List Nat) {ρ : Nat → Int} {s : Sym},
    (l.foldl (fun s w => s.touch ctx w) s).shape = s.shape ∧ (l.foldl (fun s w => s.touch ctx w) s).reg = s.reg ∧
      (Holds ctx s0 ρ s st → WF ctx s → ∃ ρ', Carried ctx s0 ρ s ρ' (l.foldl (fun s w => s.touch ctx w) s) st)
  | [], ρ, _ => ⟨rfl, rfl, fun H wf => ⟨ρ, Carried.here H wf⟩⟩
  | w :: more, ρ, s => by
    rw [List.foldl_cons]
    refine ⟨(touches_sound (s0 := s0) (st := st) more (ρ := ρ)).1.trans (Sym.touch_shape ctx s w), (touches_sound (s0 := s0) (st := st) more (ρ := ρ)).2.1.trans (Sym.touchThese_reg ..), fun H wf => ?_⟩
    obtain ⟨ρ1, C, _⟩ := Sym.touch_sound H wf w
    obtain ⟨ρ2, C2⟩ := (touches_sound more).2.2 C.holds C.wf
    exact ⟨ρ2, C.then C2⟩

/-- The array, as what is written: whole words of its area, at the address that the called function is given. -/
theorem Given.ok {ctx : Ctx} {p q : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st entry : State} {c : Contract} {d : Nat} {sp : Int} {r n : Nat} {parts : List (Nat × Nat × Ensure)}
    {a : Area} {lo : Int} (G : Given ctx c s sp r n parts a lo) (H : Holds ctx s0 ρ s st) (A : AtCall ctx q s0 ρ s st c d entry sp) (n4 : n % 4 = 0) : (⟨a, lo, n⟩ : Target).Ok ctx s0 sp (entry.reg r) := by
  obtain ⟨run, ho, _, hnpos, _⟩ := Contract.writes_spec G.writes
  obtain ⟨hat, htgt⟩ := arrayPlace_spec G.place
  have hro : r ∈ c.argRegs := outs_arg (x := run) (n := .const n) (by rw [ho]; exact List.mem_cons_self ..)
  have a3 := A.low; have hs := E.stackAt
  have hin : ∀ k : Nat, k < n → a.inside ctx s0 (lo + k) := fun k hk => by
    cases a with
    | out w => obtain ⟨nm, r0, size, hw, l0, l1, _⟩ := htgt; exact ⟨nm, r0, .const size, hw, by omega, by show _ < (size : Int); omega⟩
    | frame => obtain ⟨_, h1, h2⟩ := htgt; exact ⟨by omega, by omega⟩
  have i0 : a.inside ctx s0 lo := by have := hin 0 hnpos; rwa [Int.ofNat_zero, Int.add_zero] at this
  refine ⟨hnpos, n4, hin, fun ha => by dsimp only at ha; subst ha; exact htgt.2.1, ?_⟩
  have h1 := A.entered.reg r hro
  have h2 := hat H.entry
  have h3 := (E.addr i0).1
  dsimp only; omega

/-- An array that the called function changes, this function may read. -/
theorem Given.handed {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s : Sym} {c : Contract} {sp : Int} {r n A rsp : Nat} {parts : List (Nat × Nat × Ensure)}
    {a : Area} {lo : Int} (G : Given ctx c s sp r n parts a lo) (K : (⟨a, lo, n⟩ : Target).Ok ctx s0 sp A) (hr : (rsp : Int) = s0.reg RSP + sp) (ne : c.inouts ≠ []) :
    Handed ctx s0 (ctx.contract.perm s0).read rsp A n := by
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
    exact Handed.inout E hw (readable_inout hw (G.reads ne)) (by omega) (by omega)

/-- What was given is given still, where the registers hold what they held. -/
theorem Given.same {ctx : Ctx} {s s' : Sym} {c : Contract} {sp : Int} {r n : Nat} {parts : List (Nat × Nat × Ensure)} {a : Area} {lo : Int} (hr : s'.reg = s.reg)
    (G : Given ctx c s sp r n parts a lo) : Given ctx c s' sp r n parts a lo := by
  have fa : ∀ r, frameAt s' r = frameAt s r := fun r => by unfold frameAt; rw [hr]
  have ci : ∀ l : RegionLen, l.constIn s' = l.constIn s := fun l => by cases l <;> simp only [RegionLen.constIn, hr]
  exact ⟨G.writes, by unfold Sym.sp; rw [hr]; exact G.top, by unfold arrayPlace; rw [hr, fa]; exact G.place, G.reads, fun ha => by
    have := G.apart ha; unfold frameReadDisjoint at this ⊢; simpa only [fa, ci] using this⟩

/-- The words that a called function finds where it writes (`e`: the state in which it starts). -/
theorem wordsFound_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s s1 : Sym} {st e : State} {c : Contract} {sp : Int} {changes : Bool} {t : Target} {A : Nat} {ids : List Nat}
    (N : Entered ctx s0 ρ s st c e) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hsp : s.sp = some sp) (h : wordsFound s changes t = .ok (ids, s1)) :
    t.n % 4 = 0 ∧ (∃ nv tab, s1 = { s with nvars := nv, tab := tab }) ∧ ∃ ρ', Carried ctx s0 ρ s ρ' s1 st ∧
      (t.Ok ctx s0 sp A → changes = true → ∀ {T : Tab}, Ext s1.terms T.list → (List.range t.n).map (fun k => Val.int (e.mem (A + k))) = wordBytes (ids.map (den (inpOf ctx s0) ρ' T.list))) := by
  unfold wordsFound at h
  split at h
  · cases h
  next n4 =>
  have n4 : t.n % 4 = 0 := by simpa using n4
  refine ⟨n4, ?_⟩
  split at h
  · next hc => injection h with h; injection h with _ e; subst e; exact ⟨⟨_, _, rfl⟩, ρ, Carried.here H wf, fun _ hg => by simp [hg] at hc⟩
  next =>
  split at h
  · next ha =>
    injection h with h
    obtain ⟨ρ', C, _, same, len, g⟩ := frameFill_sound E t.o (t.n / 4) 0 H wf
    rw [h] at C same len g
    dsimp only at C same len g
    refine ⟨same, ρ', C, fun K _ {T} ext => ?_⟩
    obtain ⟨pos, _, ins, low, ad⟩ := K
    rw [ha] at ins ad; have low := low ha
    have i0 : Area.frame.inside ctx s0 t.o := by have := ins 0 pos; rwa [Int.ofNat_zero, Int.add_zero] at this
    have all := wordBytes_range e.mem (ids.map (den (inpOf ctx s0) ρ' T.list)) A (fun q hq b hb => by
      rw [List.length_map] at hq
      obtain ⟨lt, g⟩ := g q (by omega)
      rw [Nat.zero_add] at g
      have hq' : q < (ids.map (den (inpOf ctx s0) ρ' T.list)).length := by rw [List.length_map]; exact hq
      have hm := N.mem .frame _ (ins (4 * q + b) (by omega)) fun _ sp' h' => by rw [hsp] at h'; injection h' with h'; omega
      rw [E.addr_add i0, ← ad, ← Nat.add_assoc] at hm
      rw [getD_of_lt _ _ hq', List.getElem_map, ← getD_of_lt _ 0 hq, den_ext C.wf.words.table ext lt, ← g, show t.o + 4 * (q : Int) = t.o + ((4 * q : Nat) : Int) by omega, E.addr_add i0, ← ad, hm]
      exact (load_byteAt_gen 4 _ b st.mem hb).symm)
    rw [List.length_map, len, show 4 * (t.n / 4) = t.n by omega] at all
    exact all
  · next w ha =>
    split at h
    · next ids' hw =>
      injection h with h; injection h with e1 e2; subst e1 e2
      exact ⟨⟨_, _, rfl⟩, ρ, Carried.here H wf, fun K _ {T} ext => words_found E N H wf ext hw n4 (fun _ => K.addr) fun hf => by rw [ha] at hf; cases hf⟩
    · cases h

/-- **A call taken by words** (`callWords`), before it: what the called function finds, where what it is given lies, and, of every state in which it returns, what is promised of the words written. -/
theorem callWords_sound {ctx : Ctx} {p q : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s s1 : Sym} {st entry : State} {c : Contract} {d : Nat} {sp : Int} {r n : Nat} {parts : List (Nat × Nat × Ensure)}
    {a : Area} {lo : Int} (G : Given ctx c s sp r n parts a lo) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (W : Enter ctx q s0 st c d entry) (X : CallExtra ctx s0 st c d entry) {plan : CallW}
    (h : callWords ctx s c (!c.inouts.isEmpty) ⟨a, lo, n⟩ parts = .ok (s1, plan)) :
    plan.t = ⟨a, lo, n⟩ ∧ n % 4 = 0 ∧ s1.reg = s.reg ∧ ({ s1 with tab := plan.tab } : Sym).shape = s.shape ∧
      ∃ ρ1, Carried ctx s0 ρ s ρ1 s1 st ∧ Carried ctx s0 ρ1 s1 ρ1 { s1 with tab := plan.tab } st ∧ (∀ p ∈ plan.promises, ∀ k ∈ p.keys, k.wf s1.nvars plan.tab.list.length) ∧
        plan.says = callSays ctx { s1 with tab := plan.tab } plan.t plan.promises ∧ (∀ r l, (r, l) ∈ c.regions → Placed ctx s0 sp ⟨a, lo, n⟩ (entry.reg r) (l.val entry)) ∧
        ∀ s2, c.leaves ctx.defs entry s2 (st.reg RSP) → PromisesSay ctx s0 ρ1 plan.tab.list plan.promises ((List.range (n / 4)).map fun k => load s2.mem (entry.reg r + 4 * k) 4) := by
  obtain ⟨ids, env, hf, hce, et, hps, hsays, htab⟩ := callWords_spec h
  obtain ⟨run, ho, hres, hnpos, hparts⟩ := Contract.writes_spec G.writes
  obtain ⟨shapeT, regT, carryT⟩ : (callTouch ctx s c).shape = s.shape ∧ (callTouch ctx s c).reg = s.reg ∧ (Holds ctx s0 ρ s st → WF ctx s → ∃ ρ', Carried ctx s0 ρ s ρ' (callTouch ctx s c) st) := touches_sound _
  obtain ⟨ρa, Ca⟩ := carryT H wf
  obtain ⟨ρb, Cb⟩ := callFrameTouch_carried (ctx := ctx) c Ca.holds Ca.wf
  have C0 := Ca.then Cb
  have reg0 : (callFrameTouch ctx (callTouch ctx s c) c).reg = s.reg := (callFrameTouch_reg ctx c _).trans regT
  have shape0 : (callFrameTouch ctx (callTouch ctx s c) c).shape = s.shape := (callFrameTouch_shape ctx c _).trans shapeT
  have hsp0 : (callFrameTouch ctx (callTouch ctx s c) c).sp = some sp := by unfold Sym.sp; rw [reg0]; exact G.top
  have A0 := atCall E C0.holds hsp0 W X
  obtain ⟨n4, ⟨nv, tab, same⟩, ρ1, Cf, found⟩ := wordsFound_sound (A := entry.reg r) E A0.entered C0.holds C0.wf hsp0 hf
  have reg1 : s1.reg = s.reg := by rw [same]; exact reg0
  have hsp1 : s1.sp = some sp := by unfold Sym.sp; rw [reg1]; exact G.top
  have C1 := C0.then Cf
  have K := (G.same reg0).ok E C0.holds A0 n4
  have A1 := atCall E C1.holds hsp1 W X
  obtain ⟨extT, okT⟩ := htab s1.nvars C1.wf.words.ok
  have CT := Carried.terms C1.holds C1.wf extT okT
  obtain ⟨henv, hregions⟩ := calleeW_given E A1.entered C1.holds C1.wf hsp1 CT.wf extT c.args c.argRegs (fun _ m => m) (fun x' r' n' m => by
    have m : (x', r', n') ∈ c.inouts := m
    rcases Contract.inouts_of ho with hio | hio
    · rw [hio] at m; cases m
    · rw [hio, List.mem_singleton] at m; injection m with _ m; injection m with e1 e2; subst e1 e2
      exact found K (by rw [hio]; rfl) extT) hce
  refine ⟨et, n4, reg1, by rw [same]; exact shape0, ρ1, C1, CT, callPromises_wf hps, by rw [et]; exact hsays, hregions, fun s2 post => ?_⟩
  exact promises_say CT.holds CT.wf henv hps fun o m e hm => ⟨(hparts o m e hm).fit, (hparts o m e hm).value ho hres post.2.2.2.2.2.2.1⟩

/-- **A call of a function that writes one array for its caller, and may read it.** -/
theorem symCallWrites_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s' : Sym} {c : Contract} {quiet : Bool}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symCallWrites ctx s c quiet items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {q : Program} (hq : q.fits) {d : Nat} {entry : State} (W : Enter ctx q s0 st c d entry) (X : CallExtra ctx s0 st c d entry) :
    CallTaken ctx q s0 ρ s st c quiet d entry s' := by
  unfold symCallWrites at h
  cases hsp : s.sp with
  | none => simp only [hsp] at h; exact (refuse_ok h).elim
  | some sp =>
  cases hwr : c.writes with
  | none => simp only [hsp, hwr] at h; exact symCallDyn_sound E hsp h H wf hq W X
  | some x =>
  obtain ⟨r, n, parts⟩ := x
  simp only [hsp, hwr] at h
  cases hpl : arrayPlace ctx s sp r n with
  | none =>
    simp only [hpl] at h
    cases hf : findOut (s.reg r) ctx.contract.outs 0 with
    | none => simp only [hf, Bool.false_eq_true, ite_false] at h; exact (refuse_ok h).elim
    | some p =>
      cases p with
      | out w off =>
        cases ho : ctx.contract.outs[w]? with
        | none => simp only [hf, ho, Bool.false_eq_true, ite_false] at h; exact (refuse_ok h).elim
        | some entry =>
          simp only [hf, ho] at h
          split at h
          · exact symCallDyn_sound E hsp h H wf hq W X
          · exact (refuse_ok h).elim
      | _ => simp only [hf, Bool.false_eq_true, ite_false] at h; exact (refuse_ok h).elim
  | some x =>
  obtain ⟨a, lo⟩ := x
  simp only [hpl] at h
  split at h
  · exact (refuse_ok h).elim
  next hrd =>
  split at h
  · exact (refuse_ok h).elim
  next hdis =>
  have G : Given ctx c s sp r n parts a lo := ⟨hwr, hsp, hpl, fun ne => by simpa [ne] using hrd, fun ha => by subst ha; simpa using hdis⟩
  obtain ⟨words, r1, _, h⟩ := V.bind_ok h
  generalize hplan : (if (words && !((calleeEnv ctx c true s c.args c.argRegs).isSome && !c.inouts.isEmpty && !wordsStand s a lo n)) = true then
    callWords ctx s c (!c.inouts.isEmpty) ⟨a, lo, n⟩ parts else Except.error "not asked for") = taken at h
  cases taken with
  | ok x =>
    obtain ⟨s1, plan⟩ := x
    dsimp only at h
    have hplan : callWords ctx s c (!c.inouts.isEmpty) ⟨a, lo, n⟩ parts = .ok (s1, plan) := by
      split at hplan
      · exact hplan
      · cases hplan
    obtain ⟨et, n4, reg1, shape, ρ1, C1, CT, hkeys, hsays, hregions, hsay⟩ := callWords_sound E G H wf W X hplan
    have GT : Given ctx c { s1 with tab := plan.tab } sp r n parts a lo := G.same reg1
    have A1 := atCall E C1.holds (G.same reg1).top W X
    have A2 := atCall E CT.holds GT.top W X
    have K := GT.ok E CT.holds A2 n4
    have i0 : a.inside ctx s0 lo := by have := K.inside 0 K.pos; rwa [Int.ofNat_zero, Int.add_zero] at this
    split at h
    · -- by values; and the words are named (one promise is of all the array)
      obtain ⟨t, r2, h1, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with h2 _; subst h2
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := symCallArray_sound E GT h1 CT.holds CT.wf hq W X
      refine CallTaken.before (s1 := { s1 with tab := plan.tab }) (ρ1 := ρ1) ⟨g1, g2, g3, g4, g5, fun s2 post => ?_⟩ (C1.then CT) wf shape
      obtain ⟨ρ2, C2, marks⟩ := g6 s2 post
      have ea : entry.reg r = a.addr ctx s0 lo := K.addr
      have say := (hsay s2 post).mono hkeys C2.agree CT.wf.words.table CT.wf.words.atoms C2.ext
      rw [ea] at say
      obtain ⟨ρ3, C3, marks3⟩ := Sym.nameWords_sound E C2.holds C2.wf n4 K.inside (fun k _ => E.addr_add i0) (fun p mp k mk => Key.wf_mono C2.mono C2.ext.le (hkeys p mp k mk)) say
      exact ⟨ρ3, C2.then C3, fun m m' hm hc Mm => marks3 m' (marks m m' hm hc Mm)⟩
    · -- by words
      obtain ⟨run, ho, _, _, _⟩ := Contract.writes_spec hwr
      obtain ⟨pre, read, write⟩ := A1.preW E C1.holds hq (t := ⟨a, lo, n⟩) ho K (by
        rcases Contract.inouts_of ho with hio | hio
        · exact Or.inl hio
        · exact Or.inr ⟨hio, G.handed E K A1.here (by rw [hio]; exact List.cons_ne_nil _ _)⟩) hregions
      refine CallTaken.before (s1 := s1) (ρ1 := ρ1) ⟨A1.slot, A1.writeSlot E, pre, read, write, fun s2 post => ?_⟩ C1 wf (by rw [← shape]; rfl)
      obtain ⟨ρ2, C2, hret2, hnv, marks⟩ := A2.wrote E CT.holds CT.wf (plan := plan) (quiet := quiet) rfl (by rw [et]; exact ho) (by rw [et]; exact K) hkeys post
        (by rw [et]; exact hsay s2 post) (by rw [hsays]; exact callSays_sound E CT.holds CT.wf hkeys (by rw [et]; exact n4) (by rw [et]; exact hsay s2 post))
      obtain ⟨ρ3, C3, ag3⟩ := assumeCallRet_sound E h C1.holds C1.wf A1.entered nofun C2.holds C2.wf C2.agree hnv (CT.ext.trans C2.ext) hret2 rfl post.2.2.2.2.1 post.2.2.2.2.2.2.2.2.1
      exact ⟨ρ3, C3, fun m m' hm hc Mm => MemMarksOk.carry (assumeCallRet_shape h) C2.wf ag3 (marks m m' hm hc Mm)⟩
  | error what =>
    dsimp only at h
    split at h
    · exact symCallArray_sound E G h H wf hq W X
    · exact (refuse_ok h).elim

/-- A call, by one of the rules (`symCall'`): see `symCall_sound`. -/
theorem symCall'_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s' : Sym} {c : Contract} {quiet : Bool}
    {given : List (String × SVal)} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symCall' ctx s c quiet items = .ok ((given, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {q : Program} (hq : q.fits) {d : Nat} {entry : State} (W : Enter ctx q s0 st c d entry) (X : CallExtra ctx s0 st c d entry) :
    d ≤ st.reg RSP ∧ allowed (ctx.contract.perm s0).write (st.reg RSP - d) d = true ∧
    c.pre q entry ∧
    (∀ a, (c.perm entry).read a = true → (ctx.contract.perm s0).read a = true) ∧
    (∀ a, (c.perm entry).write a = true → (ctx.contract.perm s0).write a = true) ∧
    ∀ s2, c.leaves ctx.defs entry s2 (st.reg RSP) → ∃ ρ', Carried ctx s0 ρ s ρ' s' s2 ∧ CallMarkEffect ctx s0 c quiet entry ρ s ρ' s' ∧
      GivenAt ctx s0 c entry ρ' s'.nvars given := by
  unfold symCall' at h
  obtain ⟨⟨given1, s1⟩, _, hg, h⟩ := V.bind_ok h
  obtain ⟨t, _, hc, h⟩ := V.bind_ok h
  have := V.pure_ok h
  injection this with e _
  injection e with e1 e2
  subst e1 e2
  obtain ⟨ρ1, C, hs, G⟩ := givenAtCall_sound E hg H wf W X
  have T : CallTaken ctx q s0 ρ1 s1 st c quiet d entry s' := by
    unfold symCallRule at hc
    split at hc
    · next plain =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at plain
      have none_ : c.inouts = [] := List.sublist_nil.mp (plain.1 ▸ inoutsOf_sublist c.runs)
      exact symCallPlain_sound E hc C.holds C.wf none_ plain.1 hq W X
    · exact symCallWrites_sound E hc C.holds C.wf hq W X
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := T
  refine ⟨g1, g2, g3, g4, g5, fun s2 post => ?_⟩
  obtain ⟨ρ', C', marks⟩ := g6 s2 post
  exact ⟨ρ', C.then C', fun m m' hm hq Mm => marks m m' hm hq (MemMarksOk.carry hs wf C.agree Mm), G.carry C'.mono C'.agree⟩

/-- **A call, by contract.** If the verifier has gone through a call, then of the machine at the call: the
address to come back to can be written; the state the called function starts in is one its contract's
caller has seen to; what the called function may touch, this function may touch; and of every state the
contract lets it return in, what the verifier holds after the call is so, at the next instruction. (The
rows the proof file gives before the rule, `symKnow`, are shown, and only add to the facts.) -/
theorem symCall_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s' : Sym} {name : String} {c : Contract}
    {given : List (String × SVal)} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symCall ctx s name c items = .ok ((given, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (q : Program) (hq : q.fits) (i : Instr) (F : Fits ctx st i c) (hret : p.base + i.next < M64) :
    c.slot ≤ st.reg RSP ∧ allowed (ctx.contract.perm s0).write (st.reg RSP - c.slot) c.slot = true ∧
    c.pre q (afterCall p q i st) ∧
    (ctx.selfName = some name → ∀ d r, c.decreases = some d → c.regOf d = some r → (afterCall p q i st).reg r < s0.reg r) ∧
    (∀ a, (c.perm (afterCall p q i st)).read a = true → (ctx.contract.perm s0).read a = true) ∧
    (∀ a, (c.perm (afterCall p q i st)).write a = true → (ctx.contract.perm s0).write a = true) ∧
    ∀ s2, c.post ctx.defs (afterCall p q i st) s2 → s2.rip = p.base + i.next ∧
      ∃ ρ', Carried ctx s0 ρ s ρ' s' s2 ∧ CallMarkEffect ctx s0 c (callWritesClean ctx s c) (afterCall p q i st) ρ s ρ' s' ∧
        GivenAt ctx s0 c (afterCall p q i st) ρ' s'.nvars given := by
  unfold symCall at h
  obtain ⟨_, r2, e2, h⟩ := V.bind_ok h
  obtain ⟨⟨given1, s1⟩, r3, e3, h⟩ := V.bind_ok h
  obtain ⟨_, r4, e4, h⟩ := V.bind_ok h
  simp only [Pure.pure, V.pure, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, _⟩
  obtain ⟨hex, hdec⟩ := callPreOk_sound E F H wf e2 e4
  obtain ⟨h8, hw, hpre, hread, hwrite, hpost⟩ := symCall'_sound E e3 H wf hq (.call F H.small) hex
  exact ⟨h8, hw, hpre, hdec, hread, hwrite, fun s2 post => ⟨post.1.trans (afterCall_back F.link hret h8), hpost s2 (Contract.leaves_of_post post (by rw [afterCall_rsp F.link]; omega))⟩⟩

end Ode
