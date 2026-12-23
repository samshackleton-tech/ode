import SoundVec
/-!
# Words in general registers

`noteWord` gives an unknown that an operation on bits made of words the term of that word. It adds what is known
and changes nothing: the state it gives holds of whatever the state before held of.
-/
namespace Ode
open Arithmetic

theorem wOr_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {a b : Nat}
    (hinp : ∀ j k, inp j k < W32) (ok : TableOk nv t.list) (ha : a < t.list.length) (hb : b < t.list.length) :
    Step inp ρ nv t.list (wOr a b t).2.list (wOr a b t).1 (den inp ρ t.list a ||| den inp ρ t.list b) := by
  have s1 := wAnd_step (inp := inp) (ρ := ρ) ok ha hb
  unfold wOr
  dsimp only
  generalize hg : wAnd a b t = g at s1 ⊢
  obtain ⟨c, t1⟩ := g
  dsimp only at s1 ⊢
  have ha1 : a < t1.list.length := Nat.lt_of_lt_of_le ha s1.ext.le
  have hb1 : b < t1.list.length := Nat.lt_of_lt_of_le hb s1.ext.le
  have da := den_ext (inp := inp) (ρ := ρ) ok.wf s1.ext ha
  have db := den_ext (inp := inp) (ρ := ρ) ok.wf s1.ext hb
  obtain ⟨sa, la⟩ := addends_spec (inp := inp) (ρ := ρ) s1.ok.wf [(a, 1)]
  obtain ⟨sb, lb⟩ := addends_spec (inp := inp) (ρ := ρ) s1.ok.wf [(b, 1)]
  have st := wSum_step (ρ := ρ) (xs := mergeAdd (mergeAdd (addends t1 [(a, 1)]) (addends t1 [(b, 1)])) [(c, W32 - 1)]) hinp s1.ok
    (fun j mj => (mem_mergeAdd mj).elim
      (fun m => (mem_mergeAdd m).elim (la (by simpa using ha1) j) (lb (by simpa using hb1) j))
      (fun m => by simp only [List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at m; subst m; exact s1.lt))
  have hv : sumTerms (den inp ρ t1.list) (mergeAdd (mergeAdd (addends t1 [(a, 1)]) (addends t1 [(b, 1)])) [(c, W32 - 1)]) % W32 =
      den inp ρ t.list a ||| den inp ρ t.list b := by
    rw [sumTerms_mergeAdd, Nat.add_mod, sumTerms_mergeAdd, Nat.add_mod (sumTerms _ (addends t1 [(a, 1)])), sa, sb]
    simp only [sumTerms, Nat.add_zero, Nat.one_mul]
    rw [da, db, s1.den]
    have hla := den_lt (ρ := ρ) ok.wf hinp ok.rotrs a
    have hlb := den_lt (ρ := ρ) ok.wf hinp ok.rotrs b
    have hsum := nat_or_add_and (den inp ρ t.list a) (den inp ρ t.list b)
    have hlo : (den inp ρ t.list a ||| den inp ρ t.list b) < W32 := Nat.or_lt_two_pow (n := 32) hla hlb
    unfold W32 at *
    omega
  rw [hv] at st
  exact ⟨s1.ext.trans st.ext, st.ok, st.lt, st.den⟩

theorem powerBelow33_some {m : Int} {n : Nat} (h : powerBelow33 m = some n) : 0 < n ∧ n ≤ 32 ∧ m = 2 ^ n := by
  unfold powerBelow33 at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  exact ⟨hp.1, Nat.lt_succ_iff.mp (List.mem_range.mp hm), hp.2⟩

section
variable {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}

theorem two_step {x y : Row} {f : Nat → Nat → Tab → Nat × Tab} {g : Nat → Nat → Nat}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (bx : bounded s.nvars x) (yb : bounded s.nvars y)
    (hf : ∀ {t : Tab} {a b : Nat}, TableOk s.nvars t.list → a < t.list.length → b < t.list.length →
      Step (inpOf ctx s0) ρ s.nvars t.list (f a b t).2.list (f a b t).1 (g (den (inpOf ctx s0) ρ t.list a) (den (inpOf ctx s0) ρ t.list b)))
    {A B : Nat} (hA : (ev ρ x % W32i).toNat = A) (hB : (ev ρ y % W32i).toNat = B) :
    Step (inpOf ctx s0) ρ s.nvars s.terms
      (f (wAtomK s.known x s.tab).1 (wAtomK s.known y (wAtomK s.known x s.tab).2).1 (wAtomK s.known y (wAtomK s.known x s.tab).2).2).2.list
      (f (wAtomK s.known x s.tab).1 (wAtomK s.known y (wAtomK s.known x s.tab).2).1 (wAtomK s.known y (wAtomK s.known x s.tab).2).2).1
      (g A B) := by
  have s1 := wAtomK_step_of (t := s.tab) H wf (Ext.refl _) wf.words.ok bx
  have s2 := wAtomK_step_of (t := (wAtomK s.known x s.tab).2) H wf s1.ext s1.ok yb
  have s3 := hf s2.ok (Nat.lt_of_lt_of_le s1.lt s2.ext.le) s2.lt
  rw [den_ext s1.ok.wf s2.ext s1.lt, s1.den, s2.den, hA, hB] at s3
  exact ⟨(s1.ext.trans s2.ext).trans s3.ext, s3.ok, s3.lt, s3.den⟩

theorem partsNonnegAux_sound (H : Holds ctx s0 ρ s st) :
    ∀ (cs : List Int) (i : Nat), partsNonnegAux s.facts s.known cs i = true → 0 ≤ Arithmetic.dot cs (fun k => ρ (i + k))
  | [], _, _ => by simp [Arithmetic.dot]
  | c :: cs, i, h => by
    simp only [partsNonnegAux, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨hc, hr⟩ := h
    have ih := partsNonnegAux_sound H cs (i + 1) hr
    have shift : Arithmetic.dot cs (fun k => ρ (i + (k + 1))) = Arithmetic.dot cs (fun k => ρ (i + 1 + k)) := by
      apply congrArg (Arithmetic.dot cs); funext k; congr 1; omega
    simp only [Arithmetic.dot, Nat.add_zero, shift]
    refine Int.add_nonneg ?_ ih
    rcases hc with hc | ⟨h0, hv | hv⟩
    · subst hc; simp
    · exact Int.mul_nonneg h0 (inWord32_sound H.known hv).1
    · have g := plain_sound hv ρ H.facts
      rw [ev_var] at g
      exact Int.mul_nonneg h0 g

theorem partsNonneg_sound (H : Holds ctx s0 ρ s st) {r : Row} (h : partsNonneg s.facts s.known r = true) : 0 ≤ ev ρ r := by
  simp only [partsNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
  have g := partsNonnegAux_sound H r.coeff 0 h.2
  have hfn : (fun k => ρ (0 + k)) = ρ := by funext k; simp
  rw [hfn] at g
  simp only [ev]
  omega

theorem isWordRow_sound (H : Holds ctx s0 ρ s st) {r : Row} (h : isWordRow s r = true) : 0 ≤ ev ρ r ∧ ev ρ r < W32i := by
  simp only [isWordRow, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨h0, h1⟩
  · exact isWord32Row_sound H h
  · have := rowBoundedBy_sound H.facts h1
    exact ⟨partsNonneg_sound H h0, by omega⟩

/-- The term is the low half of the product that the unknown is. -/
theorem productOf_sound (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {v id : Nat} {k : Known} {t : Tab}
    (hk : k ∈ s.known) (h : productOf s v k = some (id, t)) :
    ∃ n : Nat, ρ v % W32i = (n : Int) ∧ Step (inpOf ctx s0) ρ s.nvars s.terms t.list id n := by
  have hh := H.known _ hk
  have hw := wf.known _ hk
  unfold productOf at h
  cases k with
  | bin op w x y =>
    cases op with
    | mul64 =>
      dsimp only at h
      split at h
      next c =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at c
        obtain ⟨⟨e, cx⟩, cy⟩ := c
        subst e
        obtain ⟨x0, x1⟩ := isWordRow_sound H cx
        obtain ⟨y0, y1⟩ := isWordRow_sound H cy
        injection h with h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only at h1 h2; subst h1; subst h2
        refine ⟨_, ?_, two_step (g := fun a b => a * b % W32) H wf hw.2.1 hw.2.2 (fun ok ha hb => wMul_step ok ha hb) (word_toNat x0 x1) (word_toNat y0 y1)⟩
        rw [hh.2.2]
        have hW : (W32i : Int) = ((W32 : Nat) : Int) := by decide
        rw [hW, ← Int.natCast_emod, Nat.mod_mod_of_dvd _ (by decide : W32 ∣ M64)]
      next => cases h
    | or | and | xor => cases h
  | load _ _ _ | held _ _ _ _ | div _ _ _ | use _ _ _ | record _ _ _ | word32 _ _ | rotr _ _ _ | termVal _ _ => cases h

/-- The term is the word that the unknown is. -/
theorem madeOf_sound (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {v id : Nat} {k : Known} {t : Tab}
    (hk : k ∈ s.known) (h : madeOf s v k = some (id, t)) :
    v < s.nvars ∧ ∃ n : Nat, ρ v = (n : Int) ∧ Step (inpOf ctx s0) ρ s.nvars s.terms t.list id n := by
  have hh := H.known _ hk
  have hw := wf.known _ hk
  unfold madeOf at h
  cases k with
  | bin op w x y =>
    cases op with
    | mul64 => cases h
    | xor | and | or =>
      dsimp only at h
      split at h
      next e =>
        subst e
        split at h
        next c =>
          simp only [Bool.and_eq_true] at c
          obtain ⟨x0, x1⟩ := isWordRow_sound H c.1
          obtain ⟨y0, y1⟩ := isWordRow_sound H c.2
          injection h with h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only at h1 h2; subst h1; subst h2
          refine ⟨hw.1, _, hh.2.2, two_step H wf hw.2.1 hw.2.2 ?_ (word_toNat x0 x1) (word_toNat y0 y1)⟩
          first
            | exact fun ok ha hb => wXor_step ok ha hb
            | exact fun ok ha hb => wAnd_step ok ha hb
            | exact fun ok ha hb => wOr_step (inpOf_lt ctx s0) ok ha hb
        next => cases h
      next => cases h
  | div x m q =>
    dsimp only at h
    split at h
    next c =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c
      obtain ⟨e, hm⟩ := c
      subst e; subst hm
      have hd := hh (by decide)
      split at h
      next p hp =>
        injection h with h; subst h
        obtain ⟨w, hv, hp⟩ := Option.bind_eq_some_iff.mp hp
        obtain ⟨k, hkm, hk⟩ := List.exists_of_findSome?_eq_some hp
        obtain ⟨n, hn, S⟩ := productOf_sound H wf hkm hk
        have hx : ev ρ x = ρ w := by
          split at hv
          next hc =>
            have hc0 : x.constant = 0 := by simpa using hc
            have hdot := varIdx_dot x.coeff 0 w ρ hv
            show Arithmetic.dot x.coeff ρ + x.constant = ρ w
            rw [hc0, Int.add_zero]; simpa using hdot
          next => cases hv
        exact ⟨hw.2, _, by rw [hd.2, hx]; exact hn, S⟩
      next =>
      injection h with h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only at h1 h2; subst h1; subst h2
      refine ⟨hw.2, _, ?_, wAtomK_step_of (t := s.tab) H wf (Ext.refl _) wf.words.ok hw.1⟩
      rw [hd.2]
      exact (Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))).symm
    next =>
    split at h
    next c =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at c
      obtain ⟨x0, x1⟩ := isWordRow_sound H c.2
      cases hp : powerBelow33 m with
      | none => simp only [hp] at h; cases h
      | some n =>
        obtain ⟨n0, n32, hm⟩ := powerBelow33_some hp
        have hm' : m = ((2 ^ n : Nat) : Int) := by rw [hm]; push_cast; rfl
        have pos : 0 < 2 ^ n := Nat.two_pow_pos n
        have hd := hh (by rw [hm']; exact_mod_cast pos)
        have hx : ev ρ x = ((ev ρ x).toNat : Int) := (Int.toNat_of_nonneg x0).symm
        have s1 := wAtomK_step_of (t := s.tab) H wf (Ext.refl _) wf.words.ok hw.1
        simp only [hp] at h
        split at h
        next e =>
          subst e
          split at h
          next =>
            injection h with h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only at h1 h2; subst h1; subst h2
            have s2 := wShr_step (inp := inpOf ctx s0) (ρ := ρ) (n := n) s1.ok s1.lt
            rw [s1.den, word_toNat x0 x1] at s2
            refine ⟨Nat.lt_of_succ_lt hw.2, _, ?_, ⟨s1.ext.trans s2.ext, s2.ok, s2.lt, s2.den⟩⟩
            rw [hd.1, hm', hx, Nat.shiftRight_eq_div_pow]; exact_mod_cast rfl
          next => cases h
        next e =>
          have ev' : q + 1 = v := c.1.resolve_left e
          subst ev'
          injection h with h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only at h1 h2; subst h1; subst h2
          have s2 := wAtom_step (inp := inpOf ctx s0) (ρ := ρ) (t := (wAtomK s.known x s.tab).2) (r := Lin.const (m - 1)) s1.ok (bounded_const _ _)
          have s3 := wAnd_step (inp := inpOf ctx s0) (ρ := ρ) s2.ok (Nat.lt_of_lt_of_le s1.lt s2.ext.le) s2.lt
          rw [den_ext s1.ok.wf s2.ext s1.lt, s1.den, s2.den, word_toNat x0 x1] at s3
          have hle : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) n32
          have hc : (ev ρ (Lin.const (m - 1)) % W32i).toNat = 2 ^ n - 1 := by
            rw [ev_const, hm']; unfold W32i; omega
          rw [hc, Nat.and_two_pow_sub_one_eq_mod] at s3
          refine ⟨hw.2, _, ?_, ⟨(s1.ext.trans s2.ext).trans s3.ext, s3.ok, s3.lt, s3.den⟩⟩
          rw [hd.2, hm', hx]; exact_mod_cast rfl
    next => cases h
  | rotr w x n =>
    dsimp only at h
    split at h
    next c =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      obtain ⟨e, n32⟩ := c
      subst e
      injection h with h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only at h1 h2; subst h1; subst h2
      have s1 := wAtomK_step_of (t := s.tab) H wf (Ext.refl _) wf.words.ok hw.2
      have s2 := wRotr_step (inp := inpOf ctx s0) (ρ := ρ) s1.ok s1.lt n32
      rw [s1.den] at s2
      exact ⟨hw.1, _, hh, s1.ext.trans s2.ext, s2.ok, s2.lt, s2.den⟩
    next => cases h
  | load _ _ _ | held _ _ _ _ | use _ _ _ | record _ _ _ | word32 _ _ | termVal _ _ => cases h

/-- Everything but what is known of unknowns and terms is as it was. -/
theorem noteWord_same (s : Sym) (r : Row) :
    (noteWord s r).zf = s.zf ∧ (noteWord s r).cf = s.cf ∧ (noteWord s r).muts = s.muts := by
  unfold noteWord
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl⟩

theorem noteWord_sound (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (r : Row) : Carried ctx s0 ρ s ρ (noteWord s r) st := by
  unfold noteWord
  split
  · exact Carried.here H wf
  · split
    · exact Carried.here H wf
    · rename_i v _
      split
      · exact Carried.here H wf
      · split
        next id t hf =>
          obtain ⟨k, hk, hm⟩ := List.exists_of_findSome?_eq_some hf
          obtain ⟨hv, n, hn, S⟩ := madeOf_sound H wf hk hm
          have c := Carried.terms H wf (t' := t) S.ext S.ok
          have hlt := den_lt (ρ := ρ) S.ok.wf (inpOf_lt ctx s0) S.ok.rotrs id
          have hval : ρ v = (den (inpOf ctx s0) ρ t.list id : Int) := by rw [S.den]; exact hn
          have H1 := c.holds
          have W1 := c.wf
          exact ⟨Agree.refl _ _, Nat.le_refl _,
            ⟨H1.entry, H1.data, H1.reg, H1.small, H1.zf, H1.cf, H1.frame, H1.frameW, H1.frameB, H1.frameRuns, H1.facts, H1.bytes, H1.spec,
             H1.mem, H1.wrote, H1.words, fun k mk => by
               rcases List.mem_cons.mp mk with rfl | mk
               · exact hval
               · rcases List.mem_cons.mp mk with rfl | mk
                 · intro w hw1 hw2
                   have e : w = v := by omega
                   subst e; rw [hval]; unfold W32 W32i at *; omega
                 · exact H1.known k mk,
             H1.range, H1.vecIntact, H1.muts, H1.mutBytes⟩,
            ⟨W1.base, W1.reg, W1.zf, W1.cf, W1.frame, W1.frameW, W1.frameB, W1.frameRuns, W1.facts, W1.bytes, W1.spec, W1.wrote,
             W1.words.mono rfl rfl rfl (Nat.le_refl _), fun k mk => by
               rcases List.mem_cons.mp mk with rfl | mk
               · exact ⟨hv, S.lt⟩
               · rcases List.mem_cons.mp mk with rfl | mk
                 · exact hv
                 · exact W1.known k mk,
             W1.range, W1.muts, W1.mutBytes, W1.noMutWrote, W1.noMutWroteW, W1.noMutRange⟩⟩
        next => exact Carried.here H wf

end

theorem noteSet_same (bind : Bind) (s : Sym) (stmt : Stmt) :
    (noteSet bind s stmt).zf = s.zf ∧ (noteSet bind s stmt).cf = s.cf ∧ (noteSet bind s stmt).muts = s.muts := by
  unfold noteSet
  split
  · split
    · exact noteWord_same s _
    · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem noteSet_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (bind : Bind) (stmt : Stmt)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) : Carried ctx s0 ρ s ρ (noteSet bind s stmt) st := by
  unfold noteSet
  split
  · split
    · exact noteWord_sound H wf _
    · exact Carried.here H wf
  · exact Carried.here H wf

theorem noteWords_same (ctx : Ctx) (i : Instr) (s : Sym) :
    (noteWords ctx i s).zf = s.zf ∧ (noteWords ctx i s).cf = s.cf ∧ (noteWords ctx i s).muts = s.muts := by
  unfold noteWords
  split
  · exact ⟨rfl, rfl, rfl⟩
  · generalize i.effect = l
    induction l generalizing s with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons a l ih =>
      have h := ih (noteSet i.bind s a)
      have g := noteSet_same i.bind s a
      exact ⟨h.1.trans g.1, h.2.1.trans g.2.1, h.2.2.trans g.2.2⟩

theorem noteWords_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (i : Instr)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) : Carried ctx s0 ρ s ρ (noteWords ctx i s) st := by
  unfold noteWords
  split
  · exact Carried.here H wf
  · generalize i.effect = l
    induction l generalizing s with
    | nil => exact Carried.here H wf
    | cons a l ih =>
      have c := noteSet_sound i.bind a H wf
      exact c.then (ih c.holds c.wf)

end Ode
