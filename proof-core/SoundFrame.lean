import SoundSpecW

/-! # A part of the frame as words

A word of the frame is a half of a cell: the cell's number modulo 2^32, or its quotient by 2^32. -/

namespace Ode
open Arithmetic

/-- Before a call the frame's words are put into the table: the registers stay as they are, and what is known stays so. -/
theorem callFrameTouch_reg (s : Sym) (c : Contract) : (callFrameTouch s c).reg = s.reg := by
  unfold callFrameTouch
  induction c.frameReads ++ c.inouts.map Prod.snd generalizing s with
  | nil => rfl
  | cons arg more ih =>
    obtain ⟨r, n⟩ := arg
    rw [List.foldl_cons, ih]
    simp only [touchFrameArg]
    split
    · split
      · exact Sym.touchThese_reg _ _ _
      · rfl
    · rfl

theorem callFrameTouch_carried {ctx : Ctx} {s0 : State} {st : State} (c : Contract) {ρ : Nat → Int} {s : Sym} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (callFrameTouch s c) st := by
  unfold callFrameTouch
  induction c.frameReads ++ c.inouts.map Prod.snd generalizing s ρ with
  | nil => exact ⟨ρ, Carried.here H wf⟩
  | cons arg more ih =>
    obtain ⟨r, n⟩ := arg
    obtain ⟨ρ1, C⟩ : ∃ ρ1, Carried ctx s0 ρ s ρ1 (touchFrameArg s (r, n)) st := by
      simp only [touchFrameArg]
      split
      · split
        · obtain ⟨ρ1, C, _⟩ := Sym.touchFrame_sound H wf _ _; exact ⟨ρ1, C⟩
        · exact ⟨ρ, Carried.here H wf⟩
      · exact ⟨ρ, Carried.here H wf⟩
    obtain ⟨ρ2, C2⟩ := ih C.holds C.wf
    exact ⟨ρ2, C.then C2⟩

theorem callFrameTouch_shape (c : Contract) (s : Sym) : (callFrameTouch s c).shape = s.shape := by
  unfold callFrameTouch
  induction c.frameReads ++ c.inouts.map Prod.snd generalizing s with
  | nil => rfl
  | cons arg more ih =>
    obtain ⟨r, n⟩ := arg
    rw [List.foldl_cons, ih]
    simp only [touchFrameArg]
    split
    · split
      · exact Sym.touchThese_shape _ _ _
      · rfl
    · rfl

theorem frameRun_spec {s : Sym} {r n : Nat} {c : Int} {ids : List Nat} (h : frameRun s r n = some (c, ids)) :
    frameAt s r = some c ∧ (∃ sp, s.sp = some sp ∧ sp ≤ c) ∧ c + n ≤ 0 ∧ 0 < n ∧ n % 8 = 0 ∧ wordsAt s .frame c (n / 4) = some ids := by
  unfold frameRun at h
  split at h
  · next c' sp hf hsp =>
    split at h
    · next hc =>
      obtain ⟨ids', hids, e⟩ := Option.map_eq_some_iff.mp h
      injection e with e1 e2; subst e1 e2
      exact ⟨hf, ⟨sp, hsp, hc.1⟩, hc.2.1, hc.2.2.1, hc.2.2.2, hids⟩
    · cases h
  · cases h

/-- A part of the frame a called function is given: the register points there, the part lies in the frame
at or above the stack pointer, in whole cells, and each of its words is the term found for it. -/
theorem frameRun_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {r n : Nat} (hr : r < ctx.nreg) {c : Int} {ids : List Nat}
    (h : frameRun s r n = some (c, ids)) :
    (∃ sp, s.sp = some sp ∧ sp ≤ c) ∧ c + n ≤ 0 ∧ n % 8 = 0 ∧ (st.reg r : Int) = s0.reg RSP + c ∧ ids.length = n / 4 ∧
      ∀ j, j < n / 4 → ids.getD j 0 < s.terms.length ∧ -(ctx.contract.stackAt s0 : Int) ≤ c + 4 * (j : Int) ∧
        load st.mem (((s0.reg RSP : Int) + c).toNat + 4 * j) 4 = den (inpOf ctx s0) ρ s.terms (ids.getD j 0) := by
  unfold frameRun at h
  split at h
  · next c' sp hf hsp =>
    split at h
    · next hc =>
      obtain ⟨ids', hids, e⟩ := Option.map_eq_some_iff.mp h
      injection e with e1 e2; subst e1 e2
      obtain ⟨hl, hlt, hw⟩ := wordsAt_sound E H wf (n / 4) 0 hids
      have hreg : (st.reg r : Int) = s0.reg RSP + c' := by
        have e := ev_isConst (ρ := ρ) hf
        rw [ev_sub, ev_var] at e
        have h1 := H.reg r hr
        have h2 := H.entry RSP ctx.rsp_lt
        omega
      refine ⟨⟨sp, hsp, hc.1⟩, hc.2.1, hc.2.2.2, hreg, hl, fun j hj => ?_⟩
      obtain ⟨ins, g⟩ := hw j hj
      rw [Nat.zero_add] at ins g
      have i0 := ins 0 (by omega)
      have hs := E.stackAt
      have low : -(ctx.contract.stackAt s0 : Int) ≤ c' + 4 * (j : Int) := by have := i0.1; omega
      have low0 : -(ctx.contract.stackAt s0 : Int) ≤ c' := by
        have := (hw 0 (by omega)).1 0 (by omega); have := this.1; omega
      refine ⟨hlt _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _), low, ?_⟩
      rw [← g]; congr 1; simp only [Area.addr, Area.base]; omega
    · cases h
  · cases h

/-- Where a part of the frame lies is where its register points. -/
theorem frameRun_at {s : Sym} {r n : Nat} {c : Int} {ids : List Nat} (h : frameRun s r n = some (c, ids)) : frameAt s r = some c := by
  unfold frameRun at h
  split at h
  · next hf _ =>
    split at h
    · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp h
      injection e with e1 _; subst e1; exact hf
    · cases h
  · cases h

/-- The words of a part of the frame that is given to a called function: a word of which nothing is known becomes a new unknown, whose value is the word
in memory there. Nothing else of the state changes. -/
theorem frameFill_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {st : State} (cw : Int) :
    ∀ (count k : Nat) {ρ : Nat → Int} {s : Sym}, Holds ctx s0 ρ s st → WF ctx s →
      ∃ ρ', Carried ctx s0 ρ s ρ' (frameFill s cw count k).2 st ∧ Ext s.terms (frameFill s cw count k).2.terms ∧
        (∃ nv tab, (frameFill s cw count k).2 = { s with nvars := nv, tab := tab }) ∧ (frameFill s cw count k).1.length = count ∧
        ∀ j, j < count → (frameFill s cw count k).1.getD j 0 < (frameFill s cw count k).2.terms.length ∧
          load st.mem (Area.frame.addr ctx s0 (cw + 4 * ((k + j : Nat) : Int))) 4 = den (inpOf ctx s0) ρ' (frameFill s cw count k).2.terms ((frameFill s cw count k).1.getD j 0)
  | 0, k, ρ, s, H, wf => ⟨ρ, Carried.here H wf, Ext.refl _, ⟨_, _, rfl⟩, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | count + 1, k, ρ, s, H, wf => by
    -- one word, and those after it
    have more : ∀ {id : Nat} {ρ1 : Nat → Int} {s1 : Sym}, Carried ctx s0 ρ s ρ1 s1 st → Ext s.terms s1.terms → (∃ nv tab, s1 = { s with nvars := nv, tab := tab }) →
        id < s1.terms.length → load st.mem (Area.frame.addr ctx s0 (cw + 4 * (k : Int))) 4 = den (inpOf ctx s0) ρ1 s1.terms id →
        ∃ ρ', Carried ctx s0 ρ s ρ' (frameFill s1 cw count (k + 1)).2 st ∧ Ext s.terms (frameFill s1 cw count (k + 1)).2.terms ∧
          (∃ nv tab, (frameFill s1 cw count (k + 1)).2 = { s with nvars := nv, tab := tab }) ∧ (id :: (frameFill s1 cw count (k + 1)).1).length = count + 1 ∧
          ∀ j, j < count + 1 → (id :: (frameFill s1 cw count (k + 1)).1).getD j 0 < (frameFill s1 cw count (k + 1)).2.terms.length ∧
            load st.mem (Area.frame.addr ctx s0 (cw + 4 * ((k + j : Nat) : Int))) 4 =
              den (inpOf ctx s0) ρ' (frameFill s1 cw count (k + 1)).2.terms ((id :: (frameFill s1 cw count (k + 1)).1).getD j 0) := fun {id ρ1 s1} C ext same hid hd => by
      obtain ⟨ρ', C2, ext2, ⟨nv, tab, e⟩, len, g⟩ := frameFill_sound E cw count (k + 1) C.holds C.wf
      obtain ⟨nv1, tab1, e1⟩ := same
      refine ⟨ρ', C.then C2, ext.trans ext2, ⟨nv, tab, by rw [e, e1]⟩, by rw [List.length_cons, len], fun j hj => ?_⟩
      cases j with
      | zero =>
        simp only [Nat.add_zero, List.getD_cons_zero]
        refine ⟨Nat.lt_of_lt_of_le hid ext2.le, hd.trans ?_⟩
        rw [den_ext (inp := inpOf ctx s0) (ρ := ρ') C.wf.words.table ext2 hid]
        exact den_agree (inp := inpOf ctx s0) C.wf.words.table (fun m r hr => ev_agree (C.wf.words.atoms m r hr) C2.agree) hid
      | succ j =>
        have := g j (by omega)
        rw [show k + 1 + j = k + (j + 1) by omega] at this
        simpa [List.getD_cons_succ] using this
    unfold frameFill
    split
    · next id hw =>
      obtain ⟨hid, _, hd⟩ := wordAt_sound E H wf hw
      exact more (Carried.here H wf) (Ext.refl _) ⟨_, _, rfl⟩ hid hd
    · have lt := load_lt st.mem (Area.frame.addr ctx s0 (cw + 4 * (k : Int))) 4
      have C0 := Carried.unknowns H wf (extend_agree ρ s.nvars (load st.mem (Area.frame.addr ctx s0 (cw + 4 * (k : Int))) 4 : Nat)) (Nat.le_succ _)
      obtain ⟨ext, ok, hid, hd⟩ := wAtom_step (inp := inpOf ctx s0) (ρ := extend ρ s.nvars (load st.mem (Area.frame.addr ctx s0 (cw + 4 * (k : Int))) 4 : Nat))
        C0.wf.words.ok (bounded_var (Nat.lt_succ_self s.nvars))
      refine more (C0.then (Carried.terms C0.holds C0.wf ext ok)) ext ⟨_, _, rfl⟩ hid ?_
      show _ = den _ _ (wAtom (Lin.var s.nvars) s.tab).2.list _
      rw [hd, ev_var, extend_new, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by unfold W32i; omega), Int.toNat_natCast]

/-- Four bytes that are the bytes of a word are that word. -/
theorem load4_of_bytes (mem : Nat → Byte) (a v : Nat) (hv : v < 4294967296)
    (h : ∀ bb, bb < 4 → (mem (a + bb)).val = v / 256 ^ bb % 256) : load mem a 4 = v := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one, Nat.pow_one, Nat.reducePow] at h0 h1 h2 h3
  simp only [load, Nat.add_assoc, Nat.reduceAdd]
  omega

end Ode
