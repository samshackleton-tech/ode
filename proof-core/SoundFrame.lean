import SoundSpecW

/-! # A part of the frame as words

A word of the frame is a half of a cell: the cell's number modulo 2^32, or its quotient by 2^32. -/

namespace Ode
open Arithmetic

theorem callFrameTouch_carried {ctx : Ctx} {s0 : State} {st : State} (c : Contract) {ρ : Nat → Int} {s : Sym} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (callFrameTouch ctx s c) st := by
  unfold callFrameTouch
  induction c.frameReads ++ c.inouts.filterMap (fun (_, r, l) => l.const?.map (r, ·)) generalizing s ρ with
  | nil => exact ⟨ρ, Carried.here H wf⟩
  | cons arg more ih =>
    obtain ⟨r, n⟩ := arg
    obtain ⟨ρ1, C⟩ : ∃ ρ1, Carried ctx s0 ρ s ρ1 (touchFrameArg ctx s (r, n)) st := by
      simp only [touchFrameArg]
      split
      · split
        · obtain ⟨ρ1, C, _⟩ := Sym.touchFrame_sound H wf _ _; exact ⟨ρ1, C⟩
        · exact ⟨ρ, Carried.here H wf⟩
      · exact ⟨ρ, Carried.here H wf⟩
    obtain ⟨ρ2, C2⟩ := ih C.holds C.wf
    exact ⟨ρ2, C.then C2⟩

theorem callFrameTouch_shape (ctx : Ctx) (c : Contract) (s : Sym) : (callFrameTouch ctx s c).shape = s.shape := by
  unfold callFrameTouch
  induction c.frameReads ++ c.inouts.filterMap (fun (_, r, l) => l.const?.map (r, ·)) generalizing s with
  | nil => rfl
  | cons arg more ih =>
    obtain ⟨r, n⟩ := arg
    rw [List.foldl_cons, ih]
    simp only [touchFrameArg]
    split
    · split
      · exact Sym.touchThese_shape ..
      · rfl
    · rfl

theorem callFrameTouch_reg (ctx : Ctx) (c : Contract) (s : Sym) : (callFrameTouch ctx s c).reg = s.reg := by
  unfold callFrameTouch
  induction c.frameReads ++ c.inouts.filterMap (fun (_, r, l) => l.const?.map (r, ·)) generalizing s with
  | nil => rfl
  | cons arg more ih =>
    obtain ⟨r, n⟩ := arg
    rw [List.foldl_cons, ih]
    simp only [touchFrameArg]
    split
    · split
      · exact Sym.touchThese_reg ..
      · rfl
    · rfl

theorem frameRun_spec {s : Sym} {r n : Nat} {c : Int} {ids : List Nat} (h : frameRun s r n = some (c, ids)) :
    frameAt s r = some c ∧ (∃ sp, s.sp = some sp ∧ sp ≤ c) ∧ c + n ≤ 0 ∧ 0 < n ∧ n % 4 = 0 ∧ wordsAt s .frame c (n / 4) = some ids := by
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

end Ode
