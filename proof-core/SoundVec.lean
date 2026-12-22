import SoundStep

/-!
# Why the verifier's yes is right, 2b: rows over vector registers

The words of a vector register are terms of a table (Core.lean, "Words"). Here: each term the verifier makes
is the word the machine computes; a load of sixteen bytes gives the words the run held at entry; a store
puts the register's words into the run.
-/

namespace Ode

open Arithmetic

/-- A table the verifier may hold, the unknowns in use being `nv`: every term is made of terms before it,
its rows speak of unknowns in use, and a word is turned by 32 bits at most. -/
structure TableOk (nv : Nat) (T : List Node) : Prop where
  wf : WFT T
  atoms : ∀ (j : Nat) (r : Row), T[j]? = some (Node.atom r) → bounded nv r
  rotrs : ∀ (j a n : Nat), T[j]? = some (Node.rotr a n) → n ≤ 32

theorem WordsWF.ok {s : Sym} (W : WordsWF s) : TableOk s.nvars s.terms := ⟨W.table, W.atoms, W.rotrs⟩

theorem TableOk.mono {nv nv' : Nat} {T : List Node} (ok : TableOk nv T) (le : nv ≤ nv') : TableOk nv' T :=
  ⟨ok.wf, fun j r h => bounded_mono le (ok.atoms j r h), ok.rotrs⟩

/-- A term made: the table has grown by it at most and is still one the verifier may hold, and the term is `v`. -/
structure Step (inp : Nat → Nat → Nat) (ρ : Nat → Int) (nv : Nat) (T T' : List Node) (i v : Nat) : Prop where
  ext : Ext T T'
  ok : TableOk nv T'
  lt : i < T'.length
  den : den inp ρ T' i = v

theorem intern_keeps {P : Node → Prop} {n : Node} {t : Tab} (hT : ∀ (j : Nat) (m : Node), t.list[j]? = some m → P m) (hn : P n) :
    ∀ (j : Nat) (m : Node), (intern n t).2.list[j]? = some m → P m := by
  intro j m h
  rcases intern_list (n := n) (t := t) (t' := (intern n t).2) (i := (intern n t).1) rfl with ⟨e, _⟩ | ⟨e, _⟩
  · rw [e] at h; exact hT j m h
  · rw [e] at h
    by_cases hj : j < t.list.length
    · rw [List.getElem?_append_left hj] at h; exact hT j m h
    · rw [List.getElem?_append_right (by omega)] at h
      cases hk : j - t.list.length with
      | zero => rw [hk] at h; simp at h; rw [← h]; exact hn
      | succ k => rw [hk] at h; simp at h

theorem step_of_made {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {n : Node} {t : Tab} {v : Nat} (ok : TableOk nv t.list)
    (m : Made inp ρ t.list (intern n t).2.list (intern n t).1 v) (ha : ∀ r, n = .atom r → bounded nv r) (hr : ∀ a k, n = .rotr a k → k ≤ 32) :
    Step inp ρ nv t.list (intern n t).2.list (intern n t).1 v :=
  ⟨m.ext,
   ⟨m.wf,
    fun j r h => intern_keeps (P := fun m => ∀ r, m = .atom r → bounded nv r) (fun j m hj r e => ok.atoms j r (e ▸ hj)) ha j _ h r rfl,
    fun j a k h => intern_keeps (P := fun m => ∀ a k, m = .rotr a k → k ≤ 32) (fun j m hj a k e => ok.rotrs j a k (e ▸ hj)) hr j _ h a k rfl⟩,
   m.lt, m.den⟩

theorem bounded_word {nv : Nat} {r : Row} (hb : bounded nv r) : bounded nv (Lin.word r) :=
  Nat.le_trans (strip_length _) (by rw [List.length_map]; exact hb)

theorem bounded_high {nv : Nat} {r : Row} (hb : bounded nv r) : bounded nv (Lin.high r) :=
  Nat.le_trans (strip_length _) (by rw [List.length_map]; exact hb)

theorem wAtom_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {r : Row} (ok : TableOk nv t.list) (hb : bounded nv r) :
    Step inp ρ nv t.list (wAtom r t).2.list (wAtom r t).1 (ev ρ r % W32i).toNat :=
  step_of_made ok (wAtom_made (t' := (wAtom r t).2) (i := (wAtom r t).1) rfl ok.wf)
    (fun r' e => by injection e with e; rw [← e]; exact bounded_word hb) (fun a k e => by cases e)

theorem knownTermVal_mem {id : Nat} : ∀ {ks : List Known} {v : Nat}, knownTermVal id ks = some v → Known.termVal v id ∈ ks
  | [], _, h => by simp [knownTermVal] at h
  | k :: rest, v, h => by
    cases k with
    | termVal v' id' =>
      simp only [knownTermVal] at h
      split at h
      next he =>
        injection h with hv; subst hv he
        exact List.mem_cons_self ..
      next => exact List.mem_cons_of_mem _ (knownTermVal_mem h)
    | load _ _ _ | or _ _ _ | and _ _ _ | xor _ _ _ | mul64 _ _ _ | held _ _ _ | heldB _ _ _ | div _ _ _ | use _ _ _ | record _ _ _ | word32 _ _ | rotr _ _ _ =>
      simp only [knownTermVal] at h
      exact List.mem_cons_of_mem _ (knownTermVal_mem h)

theorem knownVarTerm_mem {v : Nat} : ∀ {ks : List Known} {id : Nat}, knownVarTerm v ks = some id → Known.termVal v id ∈ ks
  | [], _, h => by simp [knownVarTerm] at h
  | k :: rest, id, h => by
    cases k with
    | termVal v' id' =>
      simp only [knownVarTerm] at h
      split at h
      next he =>
        injection h with hi; subst hi he
        exact List.mem_cons_self ..
      next => exact List.mem_cons_of_mem _ (knownVarTerm_mem h)
    | load _ _ _ | or _ _ _ | and _ _ _ | xor _ _ _ | mul64 _ _ _ | held _ _ _ | heldB _ _ _ | div _ _ _ | use _ _ _ | record _ _ _ | word32 _ _ | rotr _ _ _ =>
      simp only [knownVarTerm] at h
      exact List.mem_cons_of_mem _ (knownVarTerm_mem h)

private theorem inpOf_lt_vec (ctx : Ctx) (s0 : State) (j k : Nat) : inpOf ctx s0 j k < W32 := by
  unfold inpOf
  cases h : ctx.contract.wordRuns[j]? with
  | none => simp only [W32]; decide
  | some x =>
    simp only
    have hl := load_lt s0.mem (s0.reg x.2.1 + 4 * k) 4
    have h4 : (256 : Nat) ^ 4 = W32 := by decide
    rw [← h4]; exact hl

theorem load4_of_bytes_vec (mem : Nat → Byte) (a v : Nat) (hv : v < 4294967296)
    (h : ∀ bb, bb < 4 → (mem (a + bb)).val = v / 256 ^ bb % 256) : load mem a 4 = v := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one, Nat.pow_one, Nat.reducePow] at h0 h1 h2 h3
  simp only [load, Nat.add_assoc, Nat.reduceAdd, h0, h1, h2, h3]
  omega

private theorem emod_toNat_add (a b : Int) :
    ((a + b) % W32i).toNat = ((a % W32i).toNat + (b % W32i).toNat) % W32 := by
  have ha0 := Int.emod_nonneg a (by decide : W32i ≠ 0)
  have ha1 := Int.emod_lt_of_pos a (by decide : (0 : Int) < W32i)
  have hb0 := Int.emod_nonneg b (by decide : W32i ≠ 0)
  have hb1 := Int.emod_lt_of_pos b (by decide : (0 : Int) < W32i)
  rw [Int.add_emod]
  unfold W32 W32i at *
  omega

private theorem mod_merge3 {m a a' b r : Nat} (h1 : m % W32 = (a' + b) % W32) (h2 : a' % W32 = a % W32) :
    (a % W32 + (b + r) % W32) % W32 = (m + r) % W32 := by
  rw [← Nat.add_mod, Nat.add_mod m r, h1, Nat.add_mod a' b, h2, ← Nat.add_mod a b, ← Nat.add_mod (a + b) r, Nat.add_assoc]

private theorem splitTermCoeffs_spec {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {known : List Known} {t : Tab}
    (hw : WFT t.list) (hkn : ∀ v id, knownVarTerm v known = some id → id < t.list.length ∧ ρ v = (den (inpOf ctx s0) ρ t.list id : Int)) :
    ∀ (cs : List Int) (k : Nat),
      let r := splitTermCoeffs known t cs k
      (∀ j ∈ r.2.1.map Prod.fst, j < t.list.length) ∧
      r.2.2.length = cs.length ∧
      (Arithmetic.dot cs (fun i => ρ (k + i)) % W32i).toNat =
        (sumTerms (den (inpOf ctx s0) ρ t.list) r.2.1 + (Arithmetic.dot r.2.2 (fun i => ρ (k + i)) % W32i).toNat) % W32
  | [], k => by
    simp only [splitTermCoeffs, List.map_nil, List.not_mem_nil, false_implies, implies_true,
      List.length_nil, Arithmetic.dot, sumTerms, Nat.add_zero, true_and]
    rfl
  | c :: cs, k => by
    have ih := splitTermCoeffs_spec hw hkn cs (k + 1)
    cases hres : splitTermCoeffs known t cs (k + 1) with
    | mk p p2 =>
      cases p2 with
      | mk ts rem =>
        simp only [hres] at ih
        obtain ⟨ih_lt, ih_len, ih_eq⟩ := ih
        have shift_dot : ∀ (l : List Int), Arithmetic.dot l (fun i => ρ (k + (i + 1))) = Arithmetic.dot l (fun i => ρ (k + 1 + i)) := by
          intro l; apply congrArg (Arithmetic.dot l); funext i; congr 1; omega
        simp only [splitTermCoeffs, hres]
        have hcm_eq : ((c % W32i).toNat : Int) = c % W32i := by
          have := Int.emod_nonneg c (by decide : W32i ≠ 0); omega
        have hcm_lt : (c % W32i).toNat < W32 := by
          have := Int.emod_lt_of_pos c (by decide : (0 : Int) < W32i); unfold W32 W32i at *; omega
        have keep_case : (∀ j ∈ ts.map Prod.fst, j < t.list.length) ∧ (c :: rem).length = (c :: cs).length ∧
            (Arithmetic.dot (c :: cs) (fun i => ρ (k + i)) % W32i).toNat =
              (sumTerms (den (inpOf ctx s0) ρ t.list) ts + (Arithmetic.dot (c :: rem) (fun i => ρ (k + i)) % W32i).toNat) % W32 := by
          refine ⟨ih_lt, by simp [ih_len], ?_⟩
          simp only [Arithmetic.dot, Nat.add_zero, shift_dot]
          rw [emod_toNat_add, emod_toNat_add, ih_eq]
          rw [Nat.add_mod _ ((_ + _) % W32), Nat.mod_mod, ← Nat.add_mod]
          rw [Nat.add_mod (sumTerms _ ts), Nat.mod_mod, ← Nat.add_mod, Nat.add_left_comm]
        split
        next hcm =>
          cases hkv : knownVarTerm k known with
          | none => simp only [hkv]; exact keep_case
          | some id =>
            simp only [hkv]
            split
            next hid =>
              have hid' : id < t.list.length := by
                show id < t.arr.toList.length
                rw [Array.length_toList]; exact hid
              obtain ⟨_, hρk⟩ := hkn k id hkv
              obtain ⟨hadd_sum, bounds⟩ := addends_spec (inp := inpOf ctx s0) (ρ := ρ) hw [(id, (c % W32i).toNat)]
              have hadd_lt := bounds (by simpa using hid')
              simp only [sumTerms, Nat.add_zero] at hadd_sum
              refine ⟨fun j mj => (mem_mergeAdd mj).elim (hadd_lt j) (ih_lt j), by simp [ih_len], ?_⟩
              simp only [Arithmetic.dot, Nat.add_zero, Int.zero_mul, Int.zero_add, shift_dot]
              have hprod : ((c * ρ k) % W32i).toNat = ((c % W32i).toNat * den (inpOf ctx s0) ρ t.list id) % W32 := by
                let cm := (c % W32i).toNat
                let dn := den (inpOf ctx s0) ρ t.list id
                have h1 : (c * ρ k) % W32i = ((cm * dn) % W32 : Nat) := by
                  rw [hρk, Int.mul_emod, ← hcm_eq]
                  show (cm : Int) * ((dn : Int) % (W32 : Nat)) % (W32 : Nat) = ((cm * dn % W32 : Nat) : Int)
                  rw [← Int.natCast_emod, ← Int.natCast_mul, ← Int.natCast_emod]
                  congr 1
                  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
                rw [h1]; exact Int.toNat_natCast _
              rw [emod_toNat_add, hprod, ih_eq]
              exact mod_merge3 (sumTerms_mergeAdd _ _ _) hadd_sum
            next => exact keep_case
        next hcm =>
          have hcm0 : c % W32i = 0 := by
            have h0 : (c % W32i).toNat = 0 := by simpa using hcm
            have := Int.emod_nonneg c (by decide : W32i ≠ 0); omega
          refine ⟨ih_lt, by simp [ih_len], ?_⟩
          simp only [Arithmetic.dot, Nat.add_zero, Int.zero_mul, Int.zero_add, shift_dot]
          have hc0 : (c * ρ k) % W32i = 0 := by rw [Int.mul_emod, hcm0, Int.zero_mul, Int.zero_emod]
          have hdot : (c * ρ k + Arithmetic.dot cs (fun i => ρ (k + 1 + i))) % W32i =
              Arithmetic.dot cs (fun i => ρ (k + 1 + i)) % W32i := by
            rw [Int.add_emod, hc0, Int.zero_add, Int.emod_emod]
          rw [hdot]
          exact ih_eq

private theorem sumTerms_ext {inp : Nat → Nat → Nat} {ρ : Nat → Int} {T T' : List Node}
    (hw : WFT T) (he : Ext T T') : ∀ (xs : List (Nat × Nat)), (∀ j ∈ xs.map Prod.fst, j < T.length) →
    sumTerms (den inp ρ T') xs = sumTerms (den inp ρ T) xs
  | [], _ => rfl
  | (j, c) :: xs, hlt => by
    simp only [sumTerms]
    rw [den_ext hw he (hlt j (by simp)), sumTerms_ext hw he xs (fun k mk => hlt k (by simp [mk]))]

theorem word_toNat {x : Int} (h0 : 0 ≤ x) (h1 : x < W32i) : (x % W32i).toNat = x.toNat := by
  rw [Int.emod_eq_of_lt h0 h1]

theorem dropRems_sound {ρ : Nat → Int} {nv : Nat} (all : List Known) : ∀ (known : List Known) (r : Row),
    (∀ x m q, 0 < m → m % W32i = 0 → Known.div x m q ∈ known → bounded nv x ∧ ρ (q + 1) % W32i = ev ρ x % W32i) →
    (bounded nv r → bounded nv (dropRems all known r)) ∧ ev ρ (dropRems all known r) % W32i = ev ρ r % W32i
  | [], r, _ => ⟨id, rfl⟩
  | k :: more, r, hdiv => by
    have hmore := fun x m q hm0 hm i => hdiv x m q hm0 hm (List.mem_cons_of_mem k i)
    cases k with
    | div x m q =>
      simp only [dropRems]
      split
      next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨_, hm0⟩, hm⟩, hc⟩ := hc
        obtain ⟨hbx, hq⟩ := hdiv x m q hm0 hm (List.mem_cons_self ..)
        have hlt : q + 1 < r.coeff.length := by
          rcases Nat.lt_or_ge (q + 1) r.coeff.length with h | h
          · exact h
          · exact absurd (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl) hc
        have IH := dropRems_sound all more (Lin.add r (Lin.scale (r.coeff.getD (q + 1) 0) (Lin.sub x (Lin.var (q + 1))))) hmore
        refine ⟨fun hb => IH.1 (bounded_add hb (bounded_scale (r.coeff.getD (q + 1) 0)
          (bounded_sub hbx (bounded_var (Nat.lt_of_lt_of_le hlt hb))))), IH.2.trans ?_⟩
        rw [ev_add, ev_scale, ev_sub, ev_var]
        have hz : (ev ρ x - ρ (q + 1)) % W32i = 0 := by unfold W32i at *; omega
        rw [Int.add_emod, Int.mul_emod, hz, Int.mul_zero, Int.zero_emod, Int.add_zero, Int.emod_emod]
      next => exact dropRems_sound all more r hmore
    | load _ _ _ | or _ _ _ | and _ _ _ | xor _ _ _ | mul64 _ _ _ | held _ _ _ | heldB _ _ _ | use _ _ _ | record _ _ _ | word32 _ _ | rotr _ _ _ | termVal _ _ =>
      exact dropRems_sound all more r hmore

/-- An empty sum is the zero word. A single term with coefficient one
    already has the right value; no new term is needed. -/
theorem wTerms_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {xs : List (Nat × Nat)}
    (hinp : ∀ j k, inp j k < W32) (ok : TableOk nv t.list) (lt : ∀ j ∈ xs.map Prod.fst, j < t.list.length) :
    Step inp ρ nv t.list (wTerms xs t).2.list (wTerms xs t).1 (sumTerms (den inp ρ t.list) xs % W32) := by
  unfold wTerms
  split
  · simpa [sumTerms, ev_const] using wAtom_step (inp := inp) (ρ := ρ) (t := t) ok (bounded_const nv 0)
  · rename_i i
    simp only [sumTerms, Nat.one_mul, Nat.add_zero, Nat.mod_eq_of_lt (den_lt (ρ := ρ) ok.wf hinp ok.rotrs i)]
    exact ⟨Ext.refl _, ok, lt i (by simp), rfl⟩
  · exact step_of_made ok (made (inp := inp) (ρ := ρ) (t := t) (n := .add xs) rfl ok.wf lt)
      (fun _ e => by cases e) (fun _ _ e => by cases e)

/-- What is no row and the sum of the rows sum to the same word. -/
theorem splitAtoms_sound {inp : Nat → Nat → Nat} {ρ : Nat → Int} {T : List Node} {t : Tab} (hw : WFT T)
    (hn : ∀ {n : Node} {i : Nat}, t.arr[i]? = some n → T[i]? = some n) : ∀ xs : List (Nat × Nat),
    sumTerms (den inp ρ T) xs % W32 =
      (sumTerms (den inp ρ T) (splitAtoms t xs).1 + (ev ρ (Lin.word (splitAtoms t xs).2) % W32i).toNat) % W32
  | [] => by simp [splitAtoms, sumTerms, ev_word, ev_const]
  | (i, c) :: xs => by
    have ih := splitAtoms_sound (inp := inp) (ρ := ρ) hw hn xs
    rw [ev_word] at ih ⊢
    simp only [splitAtoms]
    split
    next x h =>
      have d := den_node (inp := inp) (ρ := ρ) hw (hn h)
      simp only [Node.value] at d
      simp only [sumTerms]
      rw [ev_add, ev_scale, Nat.add_mod, ih, d]
      have e : ((c : Int) * ev ρ x + ev ρ (splitAtoms t xs).2) % W32i =
          (((c * (ev ρ x % W32i).toNat % W32 + (ev ρ (splitAtoms t xs).2 % W32i).toNat : Nat) : Int)) % W32i := by
        have a0 := Int.emod_nonneg (ev ρ x) (by decide : W32i ≠ 0)
        have b0 := Int.emod_nonneg (ev ρ (splitAtoms t xs).2) (by decide : W32i ≠ 0)
        have hW : (W32 : Int) = W32i := by decide
        rw [Int.natCast_add, Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg a0, Int.toNat_of_nonneg b0, hW]
        rw [Int.add_emod ((c : Int) * ev ρ x), Int.mul_emod, Int.add_emod (_ % W32i) (_ % W32i), Int.emod_emod, Int.emod_emod,
          Int.mul_emod (c : Int) (ev ρ x % W32i), Int.emod_emod]
      rw [e]
      generalize c * (ev ρ x % W32i).toNat % W32 = p
      generalize (ev ρ (splitAtoms t xs).2 % W32i).toNat = q
      generalize sumTerms (den inp ρ T) (splitAtoms t xs).1 = z
      unfold W32 W32i
      omega
    next =>
      simp only [sumTerms]
      rw [Nat.add_mod, ih, ← Nat.add_mod, Nat.add_assoc]

theorem splitAtoms_mem {t : Tab} {j : Nat} : ∀ {xs : List (Nat × Nat)}, j ∈ (splitAtoms t xs).1.map Prod.fst → j ∈ xs.map Prod.fst
  | [], h => h
  | (i, c) :: xs, h => by
    simp only [splitAtoms] at h
    split at h
    · exact List.mem_cons_of_mem _ (splitAtoms_mem h)
    · simp only [List.map_cons, List.mem_cons] at h ⊢
      exact h.imp id splitAtoms_mem

theorem splitAtoms_bounded {nv : Nat} {t : Tab} (ok : TableOk nv t.list) : ∀ xs : List (Nat × Nat), bounded nv (splitAtoms t xs).2
  | [] => bounded_const _ _
  | (i, c) :: xs => by
    simp only [splitAtoms]
    split
    next x h => exact bounded_add (bounded_scale _ (ok.atoms i x (by simpa [Tab.list] using h))) (splitAtoms_bounded ok xs)
    next => exact splitAtoms_bounded ok xs

theorem wSum_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {xs : List (Nat × Nat)}
    (hinp : ∀ j k, inp j k < W32) (ok : TableOk nv t.list) (lt : ∀ j ∈ xs.map Prod.fst, j < t.list.length) :
    Step inp ρ nv t.list (wSum xs t).2.list (wSum xs t).1 (sumTerms (den inp ρ t.list) xs % W32) := by
  have hs := splitAtoms_sound (inp := inp) (ρ := ρ) (t := t) ok.wf (fun h => by simpa [Tab.list] using h) xs
  have hlt : ∀ j ∈ (splitAtoms t xs).1.map Prod.fst, j < t.list.length := fun j m => lt j (splitAtoms_mem m)
  have hbd := splitAtoms_bounded ok xs
  unfold wSum
  split
  next i =>
    simp only [sumTerms, Nat.one_mul, Nat.add_zero, Nat.mod_eq_of_lt (den_lt (ρ := ρ) ok.wf hinp ok.rotrs i)]
    exact ⟨Ext.refl _, ok, lt i (by simp), rfl⟩
  next =>
    generalize splitAtoms t _ = p at hs hlt hbd ⊢
    obtain ⟨ts, r⟩ := p
    dsimp only at hs hlt hbd ⊢
    rw [hs]
    split
    next h0 =>
      have hre : Lin.word r = Lin.const 0 := by simpa using h0
      have : (ev ρ (Lin.word r) % W32i).toNat = 0 := by rw [hre, ev_const]; rfl
      rw [this, Nat.add_zero]
      exact wTerms_step hinp ok hlt
    next =>
      have s1 := wAtom_step (inp := inp) (ρ := ρ) (t := t) ok hbd
      have s2 := wTerms_step (ρ := ρ) (xs := mergeAdd [((wAtom r t).1, 1)] ts) hinp s1.ok (by
        intro j mj
        rcases mem_mergeAdd mj with mj | mj
        · simp at mj; subst mj; exact s1.lt
        · exact Nat.lt_of_lt_of_le (hlt j mj) s1.ext.le)
      have hsum_ext := sumTerms_ext (inp := inp) (ρ := ρ) ok.wf s1.ext ts hlt
      refine ⟨s1.ext.trans s2.ext, s2.ok, s2.lt, ?_⟩
      rw [s2.den, sumTerms_mergeAdd, hsum_ext]
      simp only [sumTerms, Nat.one_mul, Nat.add_zero, s1.den]
      rw [ev_word, Nat.add_comm]

/-- The terms and the row left sum to the word that the row is. -/
theorem rowTerms_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {nv : Nat} {known : List Known} {t : Tab} {r : Row}
    (ok : TableOk nv t.list)
    (hkn : ∀ v id, knownVarTerm v known = some id → id < t.list.length ∧ ρ v = (den (inpOf ctx s0) ρ t.list id : Int))
    (hdiv : ∀ x m q, 0 < m → m % W32i = 0 → Known.div x m q ∈ known → bounded nv x ∧ ρ (q + 1) % W32i = ev ρ x % W32i) :
    (∀ j ∈ (rowTerms known t r).ts.map Prod.fst, j < t.list.length) ∧ (bounded nv r → bounded nv (rowTerms known t r).row) ∧
      (ev ρ r % W32i).toNat =
        (sumTerms (den (inpOf ctx s0) ρ t.list) (rowTerms known t r).ts + (ev ρ (rowTerms known t r).row % W32i).toNat) % W32 := by
  let r' := dropRems known known r
  have hr' : (bounded nv r → bounded nv r') ∧ ev ρ r' % W32i = ev ρ r % W32i := dropRems_sound known known r hdiv
  have hbw : bounded nv r → bounded nv (Lin.word r') := fun hb => bounded_word (hr'.1 hb)
  have hevw : ev ρ (Lin.word r') % W32i = ev ρ r % W32i := (ev_word ρ r').trans hr'.2
  have hspec := splitTermCoeffs_spec ok.wf hkn (Lin.word r').coeff 0
  unfold rowTerms
  dsimp only
  change _ ∧ _ ∧ _
  cases hsp : splitTermCoeffs known t (Lin.word r').coeff 0 with
  | mk pulled p2 =>
    cases p2 with
    | mk ts rem =>
      simp only [r'] at hsp
      simp only [r', hsp] at hspec ⊢
      obtain ⟨ts_lt, rem_len, dot_eq⟩ := hspec
      have hdot0 : Arithmetic.dot (Lin.word r').coeff (fun i => ρ (0 + i)) = Arithmetic.dot (Lin.word r').coeff ρ := by
        apply congrArg (Arithmetic.dot (Lin.word r').coeff); funext i; simp
      have hdotR : Arithmetic.dot rem (fun i => ρ (0 + i)) = Arithmetic.dot rem ρ := by
        apply congrArg (Arithmetic.dot rem); funext i; simp
      simp only [r'] at hdot0 hevw hbw
      rw [hdot0, hdotR] at dot_eq
      let remRow : Row := ⟨Lin.strip rem, (Lin.word (dropRems known known r)).constant⟩
      have hbRem : bounded nv r → bounded nv remRow := fun hb => Nat.le_trans (strip_length _) (by rw [rem_len]; exact hbw hb)
      have hevRem : ev ρ remRow = Arithmetic.dot rem ρ + (Lin.word (dropRems known known r)).constant := by
        show Arithmetic.dot (Lin.strip rem) ρ + _ = _
        rw [dot_strip]
      refine ⟨ts_lt, hbRem, ?_⟩
      show _ = (_ + (ev ρ remRow % W32i).toNat) % W32
      rw [← hevw]
      have e1 : ev ρ (Lin.word (dropRems known known r)) = Arithmetic.dot (Lin.word (dropRems known known r)).coeff ρ + (Lin.word (dropRems known known r)).constant := rfl
      have h1 := Int.add_emod (Arithmetic.dot (Lin.word (dropRems known known r)).coeff ρ) (Lin.word (dropRems known known r)).constant W32i
      have h2 := Int.add_emod (Arithmetic.dot rem ρ) (Lin.word (dropRems known known r)).constant W32i
      have a0 := Int.emod_nonneg (Arithmetic.dot (Lin.word (dropRems known known r)).coeff ρ) (by decide : W32i ≠ 0)
      have a1 := Int.emod_lt_of_pos (Arithmetic.dot (Lin.word (dropRems known known r)).coeff ρ) (by decide : (0 : Int) < W32i)
      have b0 := Int.emod_nonneg (Arithmetic.dot rem ρ) (by decide : W32i ≠ 0)
      have b1 := Int.emod_lt_of_pos (Arithmetic.dot rem ρ) (by decide : (0 : Int) < W32i)
      have c0 := Int.emod_nonneg (Lin.word (dropRems known known r)).constant (by decide : W32i ≠ 0)
      have c1 := Int.emod_lt_of_pos (Lin.word (dropRems known known r)).constant (by decide : (0 : Int) < W32i)
      rw [e1, hevRem, h1, h2]
      unfold W32 W32i at *
      omega

theorem wAtomK_step {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {nv : Nat} {known : List Known} {t : Tab} {r : Row}
    (ok : TableOk nv t.list) (hb : bounded nv r)
    (hkn : ∀ v id, knownVarTerm v known = some id → id < t.list.length ∧ ρ v = (den (inpOf ctx s0) ρ t.list id : Int))
    (hdiv : ∀ x m q, 0 < m → m % W32i = 0 → Known.div x m q ∈ known → bounded nv x ∧ ρ (q + 1) % W32i = ev ρ x % W32i) :
    Step (inpOf ctx s0) ρ nv t.list (wAtomK known r t).2.list (wAtomK known r t).1 (ev ρ r % W32i).toNat := by
  obtain ⟨ts_lt, hbRem, hevFull⟩ := rowTerms_sound (ctx := ctx) (s0 := s0) (t := t) (r := r) ok hkn hdiv
  have hbRem := hbRem hb
  unfold wAtomK
  dsimp only
  generalize rowTerms known t r = p at ts_lt hbRem hevFull ⊢
  obtain ⟨ts, rest⟩ := p
  dsimp only at ts_lt hbRem hevFull ⊢
  split
  next hrem0 =>
    have hre : rest = Lin.const 0 := by simpa using hrem0
    have hre0 : (ev ρ rest % W32i).toNat = 0 := by rw [hre, ev_const]; rfl
    rw [hre0, Nat.add_zero] at hevFull
    rw [hevFull]
    exact wSum_step (inpOf_lt_vec ctx s0) ok ts_lt
  next =>
    have s1 := wAtom_step (inp := inpOf ctx s0) (ρ := ρ) (t := t) ok hbRem
    have s2 := wSum_step (ρ := ρ) (xs := mergeAdd [((wAtom rest t).1, 1)] ts)
      (inpOf_lt_vec ctx s0) s1.ok (by
        intro j mj
        rcases mem_mergeAdd mj with mj | mj
        · simp at mj; subst mj; exact s1.lt
        · exact Nat.lt_of_lt_of_le (ts_lt j mj) s1.ext.le)
    have hsum_ext := sumTerms_ext (inp := inpOf ctx s0) (ρ := ρ) ok.wf s1.ext ts ts_lt
    refine ⟨s1.ext.trans s2.ext, s2.ok, s2.lt, ?_⟩
    rw [s2.den, sumTerms_mergeAdd, hsum_ext]
    simp only [sumTerms, Nat.one_mul, Nat.add_zero, s1.den]
    rw [hevFull, Nat.add_comm]

theorem wAtomK_step_of {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} {t : Tab} {r : Row}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (he : Ext s.terms t.list)
    (ok : TableOk s.nvars t.list) (hb : bounded s.nvars r) :
    Step (inpOf ctx s0) ρ s.nvars t.list (wAtomK s.known r t).2.list (wAtomK s.known r t).1 (ev ρ r % W32i).toNat := by
  apply wAtomK_step ok hb
  · intro v id hkv
    have hm := knownVarTerm_mem hkv
    have hwf := wf.known _ hm
    have hho := H.known _ hm
    exact ⟨Nat.lt_of_lt_of_le hwf.2 he.le, by rw [den_ext wf.words.table he hwf.2]; exact hho⟩
  · intro x m q hm0 hmul hm
    have hwf := wf.known _ hm
    have hho := H.known _ hm hm0
    exact ⟨hwf.1, by rw [hho.2, Int.emod_emod_of_dvd _ (Int.dvd_of_emod_eq_zero hmul)]⟩

/-- `rowTerms_sound` in a state that holds. -/
theorem rowTerms_sound_of {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} {r : Row}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    (ev ρ r % W32i).toNat =
      (sumTerms (den (inpOf ctx s0) ρ s.terms) (rowTerms s.known s.tab r).ts + (ev ρ (rowTerms s.known s.tab r).row % W32i).toNat) % W32 := by
  have he := Ext.refl s.terms
  refine (rowTerms_sound (ctx := ctx) (s0 := s0) (t := s.tab) wf.words.ok ?_ ?_).2.2
  · intro v id hkv
    have hm := knownVarTerm_mem hkv
    have hwf := wf.known _ hm
    have hho := H.known _ hm
    exact ⟨Nat.lt_of_lt_of_le hwf.2 he.le, by rw [den_ext wf.words.table he hwf.2]; exact hho⟩
  · intro x m q hm0 hmul hm
    have hwf := wf.known _ hm
    have hho := H.known _ hm hm0
    exact ⟨hwf.1, by rw [hho.2, Int.emod_emod_of_dvd _ (Int.dvd_of_emod_eq_zero hmul)]⟩

theorem wAdd_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {a b : Nat}
    (hinp : ∀ j k, inp j k < W32) (ok : TableOk nv t.list) (ha : a < t.list.length) (hb : b < t.list.length) :
    Step inp ρ nv t.list (wAdd a b t).2.list (wAdd a b t).1 ((den inp ρ t.list a + den inp ρ t.list b) % W32) := by
  obtain ⟨sa, la⟩ := addends_spec (inp := inp) (ρ := ρ) ok.wf [(a, 1)]
  obtain ⟨sb, lb⟩ := addends_spec (inp := inp) (ρ := ρ) ok.wf [(b, 1)]
  have st := wSum_step (ρ := ρ) (xs := mergeAdd (addends t [(a, 1)]) (addends t [(b, 1)])) hinp ok
    (fun j mj => (mem_mergeAdd mj).elim (la (by simpa using ha) j) (lb (by simpa using hb) j))
  rw [sumTerms_mergeAdd, Nat.add_mod, sa, sb, ← Nat.add_mod] at st
  simpa only [wAdd, sumTerms, Nat.one_mul, Nat.add_zero] using st

theorem wXor_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {a b : Nat} (ok : TableOk nv t.list)
    (ha : a < t.list.length) (hb : b < t.list.length) :
    Step inp ρ nv t.list (wXor a b t).2.list (wXor a b t).1 (den inp ρ t.list a ^^^ den inp ρ t.list b) :=
  step_of_made ok (wXor_made (t' := (wXor a b t).2) (i := (wXor a b t).1) rfl ok.wf ha hb) (fun r e => by cases e) (fun a k e => by cases e)

theorem wMul_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {a b : Nat} (ok : TableOk nv t.list)
    (ha : a < t.list.length) (hb : b < t.list.length) :
    Step inp ρ nv t.list (wMul a b t).2.list (wMul a b t).1 (den inp ρ t.list a * den inp ρ t.list b % W32) :=
  step_of_made ok (wMul_made (t' := (wMul a b t).2) (i := (wMul a b t).1) rfl ok.wf ha hb) (fun r e => by cases e) (fun a k e => by cases e)

theorem wAnd_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {a b : Nat} (ok : TableOk nv t.list)
    (ha : a < t.list.length) (hb : b < t.list.length) :
    Step inp ρ nv t.list (wAnd a b t).2.list (wAnd a b t).1 (den inp ρ t.list a &&& den inp ρ t.list b) :=
  step_of_made ok (wAnd_made (t' := (wAnd a b t).2) (i := (wAnd a b t).1) rfl ok.wf ha hb) (fun r e => by cases e) (fun a k e => by cases e)

theorem wUlt_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {a b : Nat} (ok : TableOk nv t.list)
    (ha : a < t.list.length) (hb : b < t.list.length) :
    Step inp ρ nv t.list (wUlt a b t).2.list (wUlt a b t).1 (if den inp ρ t.list a < den inp ρ t.list b then 1 else 0) := by
  unfold wUlt
  split
  next e =>
    subst e
    have z := wAtom_step (inp := inp) (ρ := ρ) (t := t) ok (bounded_const nv 0)
    simpa [ev_const] using z
  next ne =>
    exact step_of_made ok
      (made (inp := inp) (ρ := ρ) (n := .ult a b) (t := t) (t' := (intern (.ult a b) t).2) (i := (intern (.ult a b) t).1) rfl ok.wf (by
        intro j mj
        simp only [Node.parts, List.mem_cons, List.mem_nil_iff, or_false] at mj
        rcases mj with mj | mj <;> (rw [mj]; assumption)))
      (fun r e => by cases e) (fun a k e => by cases e)

theorem wSel_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {m a b : Nat} (ok : TableOk nv t.list)
    (hm : m < t.list.length) (ha : a < t.list.length) (hb : b < t.list.length) :
    Step inp ρ nv t.list (wSel m a b t).2.list (wSel m a b t).1
      (if den inp ρ t.list m = 0 then den inp ρ t.list b else den inp ρ t.list a) := by
  unfold wSel
  split
  next e =>
    have el : t.list[m]? = some (.atom (Lin.word (Lin.const 0))) := by simpa [Tab.list] using e
    have dm : den inp ρ t.list m = 0 := by
      rw [den_node ok.wf el]
      simp [Node.value, ev_word, ev_const]
    rw [if_pos dm]
    exact ⟨Ext.refl _, ok, hb, rfl⟩
  next ne =>
    exact step_of_made ok
      (made (inp := inp) (ρ := ρ) (n := .sel m a b) (t := t) (t' := (intern (.sel m a b) t).2) (i := (intern (.sel m a b) t).1) rfl ok.wf (by
        intro j mj
        simp only [Node.parts, List.mem_cons, List.mem_nil_iff, or_false] at mj
        rcases mj with mj | mj | mj <;> (rw [mj]; assumption)))
      (fun r e => by cases e) (fun a k e => by cases e)

theorem wAddConst_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {a k : Nat} (ok : TableOk nv t.list)
    (ha : a < t.list.length) (hinp : ∀ j k, inp j k < W32) :
    Step inp ρ nv t.list (wAddConst a k t).2.list (wAddConst a k t).1 ((den inp ρ t.list a + k) % W32) := by
  unfold wAddConst
  split
  next k0 =>
    subst k0
    rw [Nat.add_zero, Nat.mod_eq_of_lt (den_lt ok.wf hinp ok.rotrs a)]
    exact ⟨Ext.refl _, ok, ha, rfl⟩
  next kn =>
    split
    next r e =>
      have el : t.list[a]? = some (.atom r) := by simpa [Tab.list] using e
      have z := wAtom_step (inp := inp) (ρ := ρ) (t := t) (r := Lin.add r (Lin.const k)) ok
        (bounded_add (ok.atoms a r el) (bounded_const nv k))
      have da : den inp ρ t.list a = (ev ρ r % W32i).toNat := by rw [den_node ok.wf el]; rfl
      have e2 : (ev ρ (Lin.add r (Lin.const k)) % W32i).toNat = ((ev ρ r % W32i).toNat + k) % W32 := by
        rw [ev_add, ev_const]
        unfold W32i W32
        omega
      rw [da, ← e2]; exact z
    next =>
      have s1 := wAtom_step (inp := inp) (ρ := ρ) (t := t) (r := Lin.const k) ok (bounded_const nv k)
      have s2 := wAdd_step (inp := inp) (ρ := ρ) (t := (wAtom (Lin.const k) t).2) (a := a) (b := (wAtom (Lin.const k) t).1) hinp s1.ok
        (Nat.lt_of_lt_of_le ha s1.ext.le) s1.lt
      refine ⟨s1.ext.trans s2.ext, s2.ok, s2.lt, ?_⟩
      rw [s2.den, den_ext ok.wf s1.ext ha, s1.den, ev_const]
      unfold W32i W32
      omega

theorem wRotr_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {a n : Nat} (ok : TableOk nv t.list)
    (ha : a < t.list.length) (hn : n ≤ 32) :
    Step inp ρ nv t.list (wRotr a n t).2.list (wRotr a n t).1 (rotr (den inp ρ t.list a) n) :=
  step_of_made ok (wRotr_made (t' := (wRotr a n t).2) (i := (wRotr a n t).1) rfl ok.wf ha) (fun r e => by cases e)
    (fun a k e => by injection e with _ e; rw [← e]; exact hn)

theorem input_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {j k : Nat} (ok : TableOk nv t.list) :
    Step inp ρ nv t.list (intern (.input j k) t).2.list (intern (.input j k) t).1 (inp j k) :=
  step_of_made ok (made (t' := (intern (.input j k) t).2) (i := (intern (.input j k) t).1) rfl ok.wf (by intro x mx; simp [Node.parts] at mx))
    (fun r e => by cases e) (fun a k e => by cases e)

/-- The terms made for a list, one after another: each is what it is to be (`val`), in the table at the end. -/
theorem termsOf_step {α : Type} {mk : α → Tab → Nat × Tab} {val : α → Nat} {inp : Nat → Nat → Nat} {ρ : Nat → Int}
    {nv : Nat} {T0 : List Node} :
    ∀ (xs : List α) (T : Tab), (∀ a ∈ xs, ∀ T : Tab, Ext T0 T.list → TableOk nv T.list → Step inp ρ nv T.list (mk a T).2.list (mk a T).1 (val a)) →
      Ext T0 T.list → TableOk nv T.list →
      Ext T.list (termsOf mk xs T).2.list ∧ TableOk nv (termsOf mk xs T).2.list ∧ (termsOf mk xs T).1.length = xs.length ∧
      (∀ i ∈ (termsOf mk xs T).1, i < (termsOf mk xs T).2.list.length) ∧
      ∀ k (hk : k < xs.length), den inp ρ (termsOf mk xs T).2.list ((termsOf mk xs T).1.getD k 0) = val xs[k]
  | [], T, _, _, ok => ⟨Ext.refl T.list, ok, rfl, (fun i m => nomatch m), (fun k hk => absurd hk (Nat.not_lt_zero k))⟩
  | a :: as, T, hmk, e, ok => by
    have S := hmk a (List.mem_cons_self ..) T e ok
    obtain ⟨e2, ok2, len, lt, dn⟩ := termsOf_step as (mk a T).2 (fun b mb => hmk b (List.mem_cons_of_mem _ mb)) (e.trans S.ext) S.ok
    refine ⟨S.ext.trans e2, ok2, by simp [termsOf, len], ?_, ?_⟩
    · intro i mi
      simp only [termsOf, List.mem_cons] at mi
      rcases mi with rfl | mi
      · exact Nat.lt_of_lt_of_le S.lt e2.le
      · exact lt i mi
    · intro k hk
      cases k with
      | zero =>
        show den inp ρ (termsOf mk as (mk a T).2).2.list (mk a T).1 = val a
        rw [den_ext S.ok.wf e2 S.lt]; exact S.den
      | succ k => exact dn k (by simpa using hk)

/-! ## The state, with more terms -/

theorem Holds.terms {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {t' : Tab} (e : Ext s.terms t'.list) : Holds ctx s0 ρ { s with tab := t' } st :=
  ⟨H.entry, H.data, H.reg, H.small, H.zf, H.cf, H.frame,
   fun o i m => by
     obtain ⟨h1, h2, h3⟩ := H.frameW o i m
     exact ⟨h1, h2, h3.trans (den_ext wf.words.table e (wf.frameW o i m)).symm⟩,
   H.frameB, H.frameRuns,
   H.facts, H.bytes, H.spec, H.mem, H.wrote,
   ⟨fun x ids hx k hk => by
      have lt := (wf.words.vec x ids hx).2
      have eq : ids.getD k 0 = ids[k] := by simp [List.getD, List.getElem?_eq_getElem hk]
      show st.vec x k = den (inpOf ctx s0) ρ t'.list (ids.getD k 0)
      rw [den_ext wf.words.table e (by rw [eq]; exact lt _ (List.getElem_mem hk))]
      exact H.words.vec x ids hx k hk,
    H.words.intact,
    fun w j i m x r n ho => by
      obtain ⟨h1, h2⟩ := H.words.wrote w j i m x r n ho
      refine ⟨h1, fun b hb => ?_⟩
      show st.mem _ = den (inpOf ctx s0) ρ t'.list i / 256 ^ b % 256
      rw [den_ext wf.words.table e (wf.words.wrote w j i m)]
      exact h2 b hb,
    fun o ids hs => ⟨(H.words.spill o ids hs).1, fun k hk => by
      have lt := (wf.words.spill o ids hs).2.2
      have hc : ids.getD k 0 = ids[k] := by simp [List.getD, List.getElem?_eq_getElem hk]
      show Ode.load st.mem _ 4 = den (inpOf ctx s0) ρ t'.list (ids.getD k 0)
      rw [den_ext wf.words.table e (by rw [hc]; exact lt _ (List.getElem_mem hk))]
      exact (H.words.spill o ids hs).2 k hk⟩⟩,
   fun k m => Known.holds_mono (wf.known k m) (Agree.refl _ _) wf.words.table wf.words.atoms e (H.known k m), H.range, H.vecIntact, H.muts, H.mutBytes⟩

theorem WF.terms {s : Sym} (wf : WF ctx s) {t' : Tab} (e : Ext s.terms t'.list) (ok : TableOk s.nvars t'.list) : WF ctx { s with tab := t' } :=
  ⟨wf.base, wf.reg, wf.zf, wf.cf, wf.frame,
   fun o i m => Nat.lt_of_lt_of_le (wf.frameW o i m) e.le,
   wf.frameB, wf.frameRuns,
   wf.facts, wf.bytes, wf.spec, wf.wrote,
   ⟨ok.wf, ok.atoms, fun x ids h => ⟨(wf.words.vec x ids h).1, fun i mi => Nat.lt_of_lt_of_le ((wf.words.vec x ids h).2 i mi) e.le⟩,
    ok.rotrs, fun w j i h => Nat.lt_of_lt_of_le (wf.words.wrote w j i h) e.le,
    fun o ids hs => by
      obtain ⟨bo, len, lt⟩ := wf.words.spill o ids hs
      exact ⟨bo, len, fun i mi => Nat.lt_of_lt_of_le (lt i mi) e.le⟩⟩,
   fun k m => Known.wf_mono (Nat.le_refl _) e.le (wf.known k m), wf.range, wf.muts, wf.mutBytes, wf.noMutWrote, wf.noMutWroteW, wf.noMutRange⟩

theorem Carried.terms {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {t' : Tab} (e : Ext s.terms t'.list) (ok : TableOk s.nvars t'.list) : Carried ctx s0 ρ s ρ { s with tab := t' } st :=
  ⟨Agree.refl _ _, Nat.le_refl _, H.terms wf e, wf.terms e ok⟩

/-! ## What an EFFECT names -/

theorem lt4 {k : Nat} (h : k < 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega

theorem list4 {α : Type} : ∀ {l : List α}, l.length = 4 → ∃ a b c d, l = [a, b, c, d]
  | [a, b, c, d], _ => ⟨a, b, c, d, rfl⟩
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | _ :: _ :: _ :: _ :: _ :: _, h => by simp at h

/-- A vector register the verifier knows the words of: the machine's four low lanes of it are those terms. -/
theorem symVec_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} {bind : Bind} {e : Expr} {l : List Nat}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (h : symVec bind s e = some l) :
    ∃ r, l.length = 4 ∧ (∀ i ∈ l, i < s.terms.length) ∧ vecArg bind st e = some [st.vec r 0, st.vec r 1, st.vec r 2, st.vec r 3] ∧
      ∀ k, k < 4 → st.vec r k = den (inpOf ctx s0) ρ s.terms (l.getD k 0) := by
  cases e with
  | name n =>
    simp only [symVec] at h
    cases hv : vecOf bind n with
    | none => simp [hv] at h
    | some r =>
      simp only [hv, Option.bind_some] at h
      cases hi : s.vec.lookup r with
      | none => simp [hi] at h
      | some ids =>
        simp only [hi, Option.map_some, Option.some.injEq] at h
        subst l
        obtain ⟨len, lt⟩ := wf.words.vec r ids hi
        refine ⟨r, by rw [List.length_take]; omega, fun i m => lt i (List.mem_of_mem_take m), by simp only [vecArg, hv]; rfl, ?_⟩
        intro k hk
        have dn := H.words.vec r ids hi k (by omega)
        simpa only [List.getD, List.getElem?_take_of_lt hk] using dn
  | number _ => simp [symVec] at h
  | lane _ _ => simp [symVec] at h
  | call _ _ => simp [symVec] at h

theorem symLane_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} {bind : Bind} {e : Expr} {i : Nat}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (h : symLane bind s e = some i) :
    i < s.terms.length ∧ ∃ v, laneArg bind st e = some v ∧ v = den (inpOf ctx s0) ρ s.terms i := by
  cases e with
  | lane n k =>
    simp only [symLane] at h
    split at h
    next hk =>
      cases hv : vecOf bind n with
      | none => simp [hv] at h
      | some r =>
        simp only [hv, Option.bind_some] at h
        cases hl : s.vec.lookup r with
        | none => simp [hl] at h
        | some l =>
          simp only [hl, Option.bind_some] at h
          have e : l.getD k 0 = i := by simp [List.getD, h]
          refine ⟨(wf.words.vec r l hl).2 i (List.mem_of_getElem? h), st.vec r k, by simp [laneArg, hv], ?_⟩
          have len := (wf.words.vec r l hl).1
          rw [← e]; exact H.words.vec r l hl k (by omega)
    next => cases h
  | number _ => simp [symLane] at h
  | name _ => simp [symLane] at h
  | call _ _ => simp [symLane] at h

theorem number_not_vector {n : String} (h : isNumberLetter n = true) : isVectorLetter n = false := by
  simp only [isNumberLetter, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((rfl | rfl) | rfl) | rfl) | rfl <;> decide

/-- A number of the table in an EFFECT: the machine has the same number; it is no vector register. -/
theorem symNumber_sound {perm : Perm} {bind : Bind} {st : State} {e : Expr} {k : Int} (h : symNumber bind e = some k) :
    0 ≤ k ∧ k < 2 ^ 64 ∧ value perm bind st e = some k.toNat ∧ vecArg bind st e = none := by
  cases e with
  | number n =>
    simp only [symNumber] at h
    split at h
    next lt =>
      injection h with h; subst h
      exact ⟨Int.natCast_nonneg n, by exact_mod_cast lt, by simp [value], rfl⟩
    next => cases h
  | name n =>
    simp only [symNumber] at h
    split at h
    next hl =>
      cases hb : (bind.lookup n).bind readInt with
      | none => simp [hb] at h
      | some i =>
        simp only [hb, Option.map_some] at h
        injection h with h; subst h
        have h1 := Int.emod_nonneg i (show (M64 : Int) ≠ 0 by decide)
        have h2 := Int.emod_lt_of_pos i (show (0 : Int) < (M64 : Int) by decide)
        refine ⟨h1, by rw [M64_cast] at h2; exact h2, by simp [value, hl, hb], ?_⟩
        have hne : (n == "xmm0") = false := by
          unfold isNumberLetter at hl
          cases h0 : (n == "xmm0")
          · rfl
          · have : n = "xmm0" := by simpa using h0
            subst this; simp at hl
        simp [vecArg, vecOf, hne, number_not_vector hl]
    next => cases h
  | lane _ _ => simp [symNumber] at h
  | call _ _ => simp [symNumber] at h

/-- A general register (or `on16(sp)` on AArch64) in an EFFECT: the machine's number in it is the row's. -/
theorem symReg_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} {bind : Bind} {e : Expr} {x : Row}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (h : symReg ctx bind s e = some x) :
    ∃ xa, value (ctx.contract.perm ctx.pieces s0) bind st e = some xa ∧ xa < M64 ∧ (xa : Int) = ev ρ x ∧ bounded s.nvars x := by
  cases e with
  | name n =>
    simp only [symReg] at h
    split at h
    next => cases h
    next hl =>
      cases hr : ctx.regOf bind n with
      | none => simp [hr] at h
      | some r =>
        simp only [hr, Option.map_some] at h
        injection h with h; subst h
        obtain ⟨hr', lt⟩ := Ctx.regOf_some hr
        exact ⟨st.reg r, by simp [value, hl, hr', flagVal_none_regOf hr'], H.small r, H.reg r lt, wf.reg r lt⟩
  | number _ => simp [symReg] at h
  | lane _ _ => simp [symReg] at h
  | call f args =>
    by_cases hf : f = "on16"
    · subst hf
      rcases args with _ | ⟨a, _ | ⟨_, _⟩⟩
      · simp [symReg] at h
      · cases a with
        | name n =>
          simp only [symReg] at h
          split at h
          next => cases h
          next hl =>
            cases hr : ctx.regOf bind n with
            | none => simp [hr] at h
            | some r =>
              simp only [hr] at h
              cases hc : Lin.isConst (Lin.sub (s.reg r) (Lin.var RSP)) with
              | none => simp [hc] at h
              | some c =>
                simp only [hc] at h
                split at h
                next hcond =>
                  injection h with h; subst h
                  obtain ⟨hr', lt⟩ := Ctx.regOf_some hr
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  have e := ev_isConst (ρ := ρ) hc
                  rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt, ← H.reg r lt] at e
                  have al := E.aligned hcond.1
                  have hz : st.reg r % 16 = 0 := by omega
                  refine ⟨st.reg r, ?_, H.small r, H.reg r lt, wf.reg r lt⟩
                  simp [value, values, hl, hr', flagVal_none_regOf hr', memSize, prim, hz]
                next => cases h
        | number _ => simp [symReg] at h
        | lane _ _ => simp [symReg] at h
        | call _ _ => simp [symReg] at h
      · simp [symReg] at h
    · rcases args with _ | ⟨a, _ | ⟨_, _⟩⟩
      · simp [symReg, hf] at h
      · cases a <;> simp [symReg, hf] at h
      · simp [symReg, hf] at h

theorem wordAddress_sound {ctx : Ctx} {p : Program} {s0 st : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {bind : Bind} {b n : Expr} {x : Row} {k : Int}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hx : symReg ctx bind s b = some x) (hk : symNumber bind n = some k) :
    ∃ xb, values (ctx.contract.perm ctx.pieces s0) bind st [b, n] = some [xb, k.toNat] ∧
      ∀ A : Nat, (A : Int) = ev ρ (Lin.add (signed x) (signed (Lin.const k))) → A < M64 → (xb + k.toNat) % M64 = A := by
  obtain ⟨xb, vb, xb_lt, xb_ev, _⟩ := symReg_sound E H wf hx
  obtain ⟨k0, k_lt, vn, _⟩ := symNumber_sound (perm := ctx.contract.perm ctx.pieces s0) (st := st) hk
  refine ⟨xb, values_two vb vn, ?_⟩
  have sgx := signed_ev ρ x
  have sgk := signed_ev ρ (Lin.const k)
  rw [ev_const] at sgk
  intro A hA hlt
  rw [ev_add] at hA
  unfold M64 at xb_lt hlt ⊢
  omega

theorem symWordAddr_sound {ctx : Ctx} {p : Program} {s0 st : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {bind : Bind} {args : List Expr} {addr : Row}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (h : symWordAddr ctx bind s args = some addr) :
    ∃ vs, values (ctx.contract.perm ctx.pieces s0) bind st args = some vs ∧ bounded s.nvars addr ∧
      ∀ A : Nat, (A : Int) = ev ρ addr → A < M64 → sumList vs % M64 = A := by
  rcases args with _ | ⟨b, _ | ⟨n, _ | ⟨i, _ | ⟨_, _⟩⟩⟩⟩
  · simp [symWordAddr] at h
  · simp [symWordAddr] at h
  · cases hx : symReg ctx bind s b <;> cases hk : symNumber bind n <;> simp [symWordAddr, hx, hk] at h
    subst addr
    obtain ⟨xb, vs, ha⟩ := wordAddress_sound E H wf hx hk
    obtain ⟨_, _, _, _, bx⟩ := symReg_sound E H wf hx
    exact ⟨_, vs, bounded_add (bounded_signed bx) (bounded_signed (bounded_const _ _)),
      by simpa only [sumList, Nat.add_zero] using ha⟩
  · cases hx : symReg ctx bind s b <;> cases hk : symNumber bind n <;> cases hy : symReg ctx bind s i <;> simp [symWordAddr, hx, hk, hy] at h
    subst addr
    rename_i x k y
    obtain ⟨xb, vb, xb_lt, xb_ev, bx⟩ := symReg_sound E H wf hx
    obtain ⟨yb, vi, yb_lt, yb_ev, by'⟩ := symReg_sound E H wf hy
    obtain ⟨k0, k_lt, vn, _⟩ := symNumber_sound (perm := ctx.contract.perm ctx.pieces s0) (st := st) hk
    refine ⟨[xb, k.toNat, yb], by simp [values, vb, vn, vi],
      bounded_add (bounded_add (bounded_signed bx) (bounded_signed (bounded_const _ _))) (bounded_signed by'), ?_⟩
    have sgx := signed_ev ρ x
    have sgy := signed_ev ρ y
    have sgk := signed_ev ρ (Lin.const k)
    rw [ev_const] at sgk
    intro A hA hlt
    simp only [ev_add] at hA
    simp only [sumList, Nat.add_zero]
    unfold M64 at xb_lt yb_lt hlt ⊢
    omega
  · simp [symWordAddr] at h

/-! ## Read a run of words -/

theorem runAt_spec {r : Nat} : ∀ {l : List (String × Nat × Nat)} {k j : Nat}, runAt r l k = some j →
    k ≤ j ∧ ∃ x n, l[j - k]? = some (x, r, n)
  | [], _, _, h => by simp [runAt] at h
  | (x, r', n) :: more, k, j, h => by
    simp only [runAt] at h
    split at h
    next e =>
      injection h with h; subst h; subst e
      exact ⟨Nat.le_refl _, x, n, by simp⟩
    next =>
      obtain ⟨le, x', n', hj⟩ := runAt_spec h
      refine ⟨by omega, x', n', ?_⟩
      have : j - k = (j - (k + 1)) + 1 := by omega
      rw [this]; simpa using hj

/-- The terms for a load stand for the words in memory when those bytes still have their entry values. -/
theorem loadWords_terms {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {j : Nat} {x : String} {r n c width : Nat} (hj : ctx.contract.wordRuns[j]? = some (x, r, n))
    (hmem : ∀ k, k < 4 * width → st.mem (s0.reg r + c + k) = s0.mem (s0.reg r + c + k)) (hc : c % 4 = 0) :
    let made := termsOf intern ((List.range width).map fun i => Node.input j (c / 4 + i)) s.tab
    Carried ctx s0 ρ s ρ { s with tab := made.2 } st ∧ made.1.length = width ∧
    (∀ i ∈ made.1, i < made.2.list.length) ∧
    ∀ k, k < width → load st.mem (s0.reg r + c + 4 * k) 4 = den (inpOf ctx s0) ρ made.2.list (made.1.getD k 0) := by
  dsimp only
  obtain ⟨e, ok, len, lt, dn⟩ := termsOf_step (mk := intern)
    (val := fun nd => match nd with | .input j k => inpOf ctx s0 j k | _ => 0)
    (inp := inpOf ctx s0) (ρ := ρ) (nv := s.nvars) (T0 := s.terms) ((List.range width).map fun i => Node.input j (c / 4 + i)) s.tab
    (by
      intro a ma T eT okT
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ma
      exact input_step okT)
    (Ext.refl _) wf.words.ok
  refine ⟨Carried.terms H wf e ok, by simpa using len, lt, ?_⟩
  intro k hk
  rw [dn k (by simpa using hk)]
  simp only [List.getElem_map, List.getElem_range]
  unfold inpOf
  rw [hj]
  have e4 : 4 * (c / 4 + k) = c + 4 * k := by omega
  simp only [e4]
  rw [← Nat.add_assoc]
  apply load_congr
  intro y hy1 hy2
  have := hmem (y - (s0.reg r + c)) (by omega)
  have ey : s0.reg r + c + (y - (s0.reg r + c)) = y := by omega
  rw [ey] at this; exact this

/-- Eight bytes are two words: the low one and 2^32 times the high one. -/
theorem load_halves_vec (mem : Nat → Byte) (a : Nat) : load mem a 8 = load mem a 4 + 4294967296 * load mem (a + 4) 4 := by
  simp only [load, Nat.add_assoc, Nat.reduceAdd]
  omega

theorem frameCellWords_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st)
    (wf : WF ctx s) {o : Int} {lo hi : Row} (h : frameCellWords s o = some (lo, hi)) :
    -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 8 ≤ 0 ∧
    bounded s.nvars lo ∧ bounded s.nvars hi ∧
    (load st.mem ((s0.reg RSP : Int) + o).toNat 4 : Int) = ev ρ lo % W32i ∧
    (load st.mem (((s0.reg RSP : Int) + o).toNat + 4) 4 : Int) = ev ρ hi % W32i := by
  have h4 : (256 : Nat) ^ 4 = 4294967296 := by decide
  unfold frameCellWords at h
  cases hf : s.frame.find? (fun cell => cell.1 == o) with
  | none => simp [hf] at h
  | some p =>
    obtain ⟨o', x⟩ := p
    simp only [hf] at h
    split at h
    next hk =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hm := List.mem_of_find?_eq_some hf
      have ho : o' = o := by have := List.find?_some hf; simpa using this
      subst ho
      obtain ⟨g1, g2, g3⟩ := H.frame _ _ hm
      have bx : bounded s.nvars x := wf.frame _ _ hm
      have bh : bounded s.nvars (Lin.high x) := bounded_high bx
      have ⟨h0, h1⟩ := isWord32Row_sound H hk
      have eh := ev_high ρ x
      have e := load_halves_vec st.mem ((s0.reg RSP : Int) + o').toNat
      have lt1 := load_lt st.mem ((s0.reg RSP : Int) + o').toNat 4
      have lt2 := load_lt st.mem (((s0.reg RSP : Int) + o').toNat + 4) 4
      rw [h4] at lt1 lt2
      refine ⟨g1, g2, bx, bh, ?_, ?_⟩
      · rw [e] at g3; rw [← g3]; unfold W32i; omega
      · rw [e] at g3; unfold W32i at h1 eh ⊢; omega
    next => simp at h

theorem framePairRows_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st)
    (wf : WF ctx s) (hst : ctx.contract.stackAt s0 ≤ s0.reg RSP) :
    ∀ (pairs : Nat) (o : Int) {rows : List Row}, framePairRows s o pairs = some rows →
      rows.length = 2 * pairs ∧
      (∀ r ∈ rows, bounded s.nvars r) ∧
      ∀ k, k < 2 * pairs →
        -(ctx.contract.stackAt s0 : Int) ≤ o + 4 * (k : Int) ∧ o + 4 * (k : Int) + 4 ≤ 0 ∧
        (load st.mem (((s0.reg RSP : Int) + o).toNat + 4 * k) 4 : Int) = ev ρ (rows.getD k (Lin.const 0)) % W32i
  | 0, o, rows, h => by
    simp only [framePairRows, framePairs, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ m => absurd m (by simp), fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | pairs + 1, o, rows, h => by
    simp only [framePairRows, framePairs] at h
    cases hc : frameCellWords s o with
    | none => simp [hc] at h
    | some lh =>
      obtain ⟨lo, hi⟩ := lh
      cases hr : framePairRows s (o + 8) pairs with
      | none => simp only [framePairRows] at hr; simp [hc, hr] at h
      | some rest =>
        simp only [framePairRows] at hr; simp only [hc, hr, Option.some.injEq] at h; subst h
        obtain ⟨g1, g2, blo, bhi, hlo, hhi⟩ := frameCellWords_sound H wf hc
        obtain ⟨rlen, rbd, rmem⟩ := framePairRows_sound H wf hst pairs (o + 8) hr
        refine ⟨by simp [rlen]; omega, ?_, ?_⟩
        · intro r mr
          rcases List.mem_cons.mp mr with rfl | mr
          · exact blo
          · rcases List.mem_cons.mp mr with rfl | mr
            · exact bhi
            · exact rbd r mr
        · intro k hk
          match k with
          | 0 => refine ⟨by omega, by omega, by simpa using hlo⟩
          | 1 => refine ⟨by omega, by omega, by simpa using hhi⟩
          | k + 2 =>
            obtain ⟨m1, m2, m3⟩ := rmem k (by omega)
            have e1 : ((s0.reg RSP : Int) + (o + 8)).toNat + 4 * k = ((s0.reg RSP : Int) + o).toNat + 4 * (k + 2) := by omega
            rw [e1] at m3
            refine ⟨by omega, by omega, ?_⟩
            simpa [List.getD] using m3

theorem knownLoadOf_mem {v : Nat} : ∀ {ks : List Known} {p : Nat × Nat}, knownLoadOf v ks = some p → Known.load v p.1 p.2 ∈ ks
  | [], _, h => by simp [knownLoadOf] at h
  | k :: rest, p, h => by
    cases k with
    | load v' j c0 =>
      simp only [knownLoadOf] at h
      split at h
      next heq => injection h with hp; subst heq hp; exact List.mem_cons_self ..
      next => exact List.mem_cons_of_mem _ (knownLoadOf_mem h)
    | or _ _ _ | and _ _ _ | xor _ _ _ | mul64 _ _ _ | held _ _ _ | heldB _ _ _ | div _ _ _ | use _ _ _ | record _ _ _ | word32 _ _ | rotr _ _ _ | termVal _ _ =>
      simp only [knownLoadOf] at h
      exact List.mem_cons_of_mem _ (knownLoadOf_mem h)

theorem frameCellNodes_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st)
    {o : Int} {lo hi : Node} (h : frameCellNodes s o = some (lo, hi)) :
    -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 8 ≤ 0 ∧
    (∃ j k, lo = .input j k ∧ load st.mem ((s0.reg RSP : Int) + o).toNat 4 = inpOf ctx s0 j k) ∧
    (∃ j k, hi = .input j k ∧ load st.mem (((s0.reg RSP : Int) + o).toNat + 4) 4 = inpOf ctx s0 j k) := by
  have h4 : (256 : Nat) ^ 4 = 4294967296 := by decide
  unfold frameCellNodes at h
  cases hf : s.frame.find? (fun cell => cell.1 == o) with
  | none => simp [hf] at h
  | some cell =>
    obtain ⟨o', x⟩ := cell
    simp only [hf] at h
    cases hc0 : (x.constant == 0) with
    | false => simp [hc0] at h
    | true =>
      have hx0 : x.constant = 0 := beq_iff_eq.mp hc0
      simp only [hc0, ↓reduceIte] at h
      cases hvi : varIdx x.coeff 0 with
      | none => simp [hvi] at h
      | some v =>
        simp only [hvi, Option.bind_some] at h
        cases hkl : knownLoadOf v s.known with
        | none => simp [hkl] at h
        | some jc =>
          obtain ⟨j, c0⟩ := jc
          simp only [hkl] at h
          split at h
          next hm4 =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hm := List.mem_of_find?_eq_some hf
            have ho : o' = o := by have := List.find?_some hf; simpa using this
            subst ho
            obtain ⟨g1, g2, g3⟩ := H.frame _ _ hm
            have hdot := varIdx_dot x.coeff 0 v ρ hvi
            have hevx : ev ρ x = ρ v := by
              show Arithmetic.dot x.coeff ρ + x.constant = ρ v
              rw [hx0, Int.add_zero]; simpa using hdot
            obtain ⟨xn, r, n, hfj, hcn, hρv⟩ := H.known _ (knownLoadOf_mem hkl)
            have hjj : (ctx.contract.fixeds ++ ctx.contract.inouts)[j]? = some (xn, r, n) := by
              rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hfj).1]; exact hfj
            have hwr := wordRuns_of hjj
            have heq8 : load st.mem ((s0.reg RSP : Int) + o').toNat 8 = load s0.mem (s0.reg r + c0) 8 :=
              Int.ofNat.inj (g3.trans (hevx.trans hρv))
            have e1 := load_halves_vec st.mem ((s0.reg RSP : Int) + o').toNat
            have e2 := load_halves_vec s0.mem (s0.reg r + c0)
            have lt1 := load_lt st.mem ((s0.reg RSP : Int) + o').toNat 4
            have lt2 := load_lt s0.mem (s0.reg r + c0) 4
            rw [h4] at lt1 lt2
            have hi_eq : load st.mem (((s0.reg RSP : Int) + o').toNat + 4) 4 = load s0.mem (s0.reg r + c0 + 4) 4 := by omega
            have lo_eq : load st.mem ((s0.reg RSP : Int) + o').toNat 4 = load s0.mem (s0.reg r + c0) 4 := by omega
            have hc0_eq : 4 * (c0 / 4) = c0 := by omega
            have hc1_eq : 4 * (c0 / 4 + 1) = c0 + 4 := by omega
            refine ⟨g1, g2, ⟨j, c0 / 4, rfl, ?_⟩, ⟨j, c0 / 4 + 1, rfl, ?_⟩⟩
            · unfold inpOf; rw [hwr, hc0_eq]; exact lo_eq
            · unfold inpOf; rw [hwr, hc1_eq]; simpa only [Nat.add_assoc] using hi_eq
          next => simp at h

theorem framePairNodes_sound {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} (H : Holds ctx s0 ρ s st)
    (hst : ctx.contract.stackAt s0 ≤ s0.reg RSP) :
    ∀ pairs (o : Int) {nodes : List Node}, framePairNodes s o pairs = some nodes →
      nodes.length = 2 * pairs ∧
      ∀ k, k < 2 * pairs → -(ctx.contract.stackAt s0 : Int) ≤ o + 4 * (k : Int) ∧ o + 4 * (k : Int) + 4 ≤ 0 ∧
        ∃ j idx, nodes.getD k (.input 0 0) = .input j idx ∧ load st.mem (((s0.reg RSP : Int) + o).toNat + 4 * k) 4 = inpOf ctx s0 j idx
  | 0, _, _, h => by simp only [framePairNodes, framePairs, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ hk => by omega⟩
  | pairs + 1, o, _, h => by
    simp only [framePairNodes, framePairs] at h
    cases hc : frameCellNodes s o with
    | none => simp [hc] at h
    | some lh =>
      obtain ⟨lo, hi⟩ := lh
      cases hr : framePairNodes s (o + 8) pairs with
      | none => simp only [framePairNodes] at hr; simp [hc, hr] at h
      | some rest =>
        simp only [framePairNodes] at hr; simp only [hc, hr, Option.some.injEq] at h; subst h
        obtain ⟨g1, g2, hlo, hhi⟩ := frameCellNodes_sound H hc
        obtain ⟨rlen, rmem⟩ := framePairNodes_sound H hst pairs (o + 8) hr
        refine ⟨by simp [rlen]; omega, fun k hk => ?_⟩
        match k with
        | 0 => exact ⟨by omega, by omega, by simpa using hlo⟩
        | 1 => exact ⟨by omega, by omega, by simpa using hhi⟩
        | k + 2 =>
          obtain ⟨m1, m2, j, idx, hn, hmem⟩ := rmem k (by omega)
          have e1 : ((s0.reg RSP : Int) + (o + 8)).toNat + 4 * k = ((s0.reg RSP : Int) + o).toNat + 4 * (k + 2) := by omega
          rw [e1] at hmem
          exact ⟨by omega, by omega, j, idx, by simpa [List.getD] using hn, hmem⟩

theorem frameWIds_sound {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hstack : ctx.contract.stackAt s0 ≤ s0.reg RSP) :
    ∀ (count k : Nat) (o : Int) {ids : List Nat}, frameWIds s.frameW o count k = some ids →
      ids.length = count ∧ (∀ i ∈ ids, i < s.terms.length) ∧
      ∀ j, j < count → -(ctx.contract.stackAt s0 : Int) ≤ o + 4 * ((k + j : Nat) : Int) ∧
        o + 4 * ((k + j : Nat) : Int) + 4 ≤ 0 ∧
        load st.mem (((s0.reg RSP : Int) + o + 4 * (k : Int)).toNat + 4 * j) 4 =
          den (inpOf ctx s0) ρ s.terms (ids.getD j 0)
  | 0, _, _, ids, h => by
    simp only [frameWIds, collectFrom, Option.some.injEq] at h; subst h
    exact ⟨rfl, (fun _ m => by cases m), fun _ hj => by omega⟩
  | count + 1, k, o, ids, h => by
    simp only [frameWIds, collectFrom] at h
    cases hf : s.frameW.find? (fun e => e.1 == o + 4 * (k : Int)) with
    | none => simp only [hf, Option.map_none] at h; cases h
    | some p =>
      cases hr : frameWIds s.frameW o count (k + 1) with
      | none => simp only [frameWIds] at hr; simp only [hf, hr, Option.map_some] at h; cases h
      | some rest =>
        simp only [frameWIds] at hr; simp only [hf, hr, Option.map_some, Option.some.injEq] at h; subst h
        have hmem := List.mem_of_find?_eq_some hf
        have heq : p.1 = o + 4 * (k : Int) := by simpa using List.find?_some hf
        obtain ⟨h1, h2, h3⟩ := H.frameW p.1 p.2 hmem
        have hlt := wf.frameW p.1 p.2 hmem
        obtain ⟨rlen, rlt, rmem⟩ := frameWIds_sound H wf hstack count (k + 1) o hr
        refine ⟨by simp [rlen], fun i mi => ?_, fun j hj => ?_⟩
        · rcases List.mem_cons.mp mi with rfl | mi
          · exact hlt
          · exact rlt i mi
        · cases j with
          | zero =>
            simp only [Nat.add_zero, Nat.mul_zero, List.getD, List.getElem?_cons_zero, Option.getD_some]
            rw [heq] at h1 h2 h3
            refine ⟨by omega, by omega, ?_⟩
            have e : ((s0.reg RSP : Int) + o + 4 * (k : Int)).toNat = ((s0.reg RSP : Int) + (o + 4 * (k : Int))).toNat := by omega
            rw [e]; exact h3
          | succ j =>
            obtain ⟨b1, b2, b3⟩ := rmem j (by omega)
            have ek : k + (j + 1) = k + 1 + j := by omega
            rw [ek]
            refine ⟨b1, b2, ?_⟩
            have e : ((s0.reg RSP : Int) + o + 4 * (k : Int)).toNat + 4 * (j + 1) =
                     ((s0.reg RSP : Int) + o + 4 * ((k + 1 : Nat) : Int)).toNat + 4 * j := by omega
            rw [e]
            simpa only [List.getD, List.getElem?_cons_succ] using b3

private theorem symLoadRegionWords_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s1 : Sym}
    {addr : Row} {l : List Nat} {width : Nat} {items rest : Items} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (nonempty : 0 < width) (a : Nat)
    (ha : ∀ A : Nat, (A : Int) = ev ρ addr → A < M64 → a = A)
    (h : (match findRegion addr ctx.contract.regions 0 with
      | some (.region k off) =>
        match Lin.isConst off, ctx.contract.regions[k]? with
        | some c, some (_, l) =>
          if 0 ≤ c ∧ c % 4 = 0 then do
            entail s.facts (Lin.sub l.row (Lin.const (c + 4 * width)))
            let j := ctx.contract.fixeds.length + ctx.contract.inouts.length + k
            let made := termsOf intern ((List.range width).map fun m => Node.input j (c.toNat / 4 + m)) s.tab
            pure (made.1, { s with tab := made.2 })
          else refuse (if width = 4 then "sixteen bytes that are not four words of the run"
                       else if width = 1 then "four bytes that are not a word of the run"
                       else if width = 2 then "eight bytes that are not two words of the run"
                       else "sixty-four bytes that are not sixteen words of the run")
        | _, _ => refuse s!"{if width = 4 then "sixteen" else if width = 1 then "four" else if width = 2 then "eight" else "sixty-four"} bytes at a place of a run that is no number"
      | _ => refuse s!"{if width = 4 then "sixteen" else if width = 1 then "four" else if width = 2 then "eight" else "sixty-four"} bytes that are of no run of words given to read") items = .ok ((l, s1), rest)) :
    allowed (ctx.contract.perm ctx.pieces s0).read a (4 * width) = true ∧ Carried ctx s0 ρ s ρ s1 st ∧ l.length = width ∧
    (∀ i ∈ l, i < s1.terms.length) ∧
    ∀ k, k < width → load st.mem (a + 4 * k) 4 = den (inpOf ctx s0) ρ s1.terms (l.getD k 0) := by
  cases hfr : findRegion addr ctx.contract.regions 0 with
  | none => simp only [hfr] at h; exact (refuse_ok h).elim
  | some w =>
    cases w with
    | out _ _ | frame _ | data _ => simp only [hfr] at h; exact (refuse_ok h).elim
    | region k off =>
      simp only [hfr] at h
      cases hc : Lin.isConst off with
      | none => simp only [hc] at h; exact (refuse_ok h).elim
      | some c =>
        cases hrg : ctx.contract.regions[k]? with
        | none => simp only [hc, hrg] at h; exact (refuse_ok h).elim
        | some rl =>
          obtain ⟨r, lr⟩ := rl
          simp only [hc, hrg] at h
          split at h
          next hcond =>
            obtain ⟨hc0, hc4⟩ := hcond
            obtain ⟨r_, o_, b0, l0, hw, _, hk, hsub⟩ := findRegion_spec hfr
            injection hw with er eo; subst er eo
            have hk' : ctx.contract.regions[k]? = some (b0, l0) := by simpa using hk
            rw [hk'] at hrg; injection hrg with hpair; injection hpair with eb el; subst eb el
            have hm := List.mem_of_getElem? hk'
            obtain ⟨hr_lt, hl_lt⟩ := regions_lt hm
            obtain ⟨rfit, rapart⟩ := E.regionAt hm
            obtain ⟨_, _, he, hp⟩ := V.bind_ok h
            have hlen_ge := entail_sound he ρ H.facts
            have hlr_ev : ev ρ l0.row = l0.val s0 := l0.ev_row (fun l' hl' => H.entry l' hl') (fun l' hl' => hl_lt l' hl')
            rw [ev_sub, ev_const, hlr_ev] at hlen_ge
            have := V.pure_ok hp
            injection this with h1 _
            injection h1 with h1 h2
            subst h1 h2
            have hr : ρ b0 = s0.reg b0 := H.entry b0 hr_lt
            have eoff := ev_isConst (ρ := ρ) hc
            rw [hsub, ev_sub, ev_var, hr] at eoff
            have hA : a = s0.reg b0 + c.toNat := ha (s0.reg b0 + c.toNat) (by omega) (by unfold M64 at rfit ⊢; omega)
            have hmem : ∀ m, m < 4 * width → st.mem (s0.reg b0 + c.toNat + m) = s0.mem (s0.reg b0 + c.toNat + m) := by
              intro m hm'
              apply H.mem
              · simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
              · exact E.region_notOut hm (by omega) (by omega)
            obtain ⟨cr, len, lt, dn⟩ := loadWords_terms (ρ := ρ) H wf (wordRuns_of_region hk') hmem (by omega)
            refine ⟨allowed_of _ _ _ ?_, cr, len, lt, ?_⟩
            · intro y hy1 hy2
              simp only [Contract.perm, Bool.or_eq_true]
              left; left; right
              exact List.any_eq_true.mpr ⟨(b0, l0), hm, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
            · intro m hm'
              rw [hA]; exact dn m hm'
          next => exact (refuse_ok h).elim

theorem wroteWIds_sound {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {w base : Nat} {x : String} {r n : Nat}
    (hw : ctx.contract.outs[w]? = some (x, r, n)) :
    ∀ (count k : Nat) {ids : List Nat}, wroteWIds s.wroteW w base count k = some ids →
      ids.length = count ∧
      (∀ i ∈ ids, i < s.terms.length) ∧
      ∀ j, j < count → load st.mem (s0.reg r + 4 * (base + k + j)) 4 = den (inpOf ctx s0) ρ s.terms (ids.getD j 0)
  | 0, _, _, h => by
    simp only [wroteWIds, collectFrom, Option.some.injEq] at h; subst h
    exact ⟨rfl, (fun _ m => nomatch m), (fun _ hj => by omega)⟩
  | count + 1, k, _, h => by
    simp only [wroteWIds, collectFrom] at h
    cases hf : s.wroteW.find? (fun e => e.1 == w && e.2.1 == base + k) with
    | none => simp [hf] at h
    | some e =>
      simp only [hf, Option.map_some] at h
      cases hr : wroteWIds s.wroteW w base count (k + 1) with
      | none => simp only [wroteWIds] at hr; simp [hr] at h
      | some rest =>
        simp only [wroteWIds] at hr; simp only [hr, Option.some.injEq] at h; subst h
        have hmem := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        obtain ⟨he1, he2⟩ := hpred
        have hlt_id : e.2.2 < s.terms.length := wf.words.wrote e.1 e.2.1 e.2.2 hmem
        have ⟨_, hbytes⟩ := H.words.wrote e.1 e.2.1 e.2.2 hmem x r n (by rw [he1]; exact hw)
        have hdn_lt := den_lt (ρ := ρ) wf.words.table (inpOf_lt_vec ctx s0) wf.words.rotrs e.2.2
        have hld0 : load st.mem (s0.reg r + 4 * (base + k)) 4 = den (inpOf ctx s0) ρ s.terms e.2.2 := by
          apply load4_of_bytes_vec _ _ _ (by unfold W32 at hdn_lt; exact hdn_lt)
          intro bb hbb
          have := hbytes bb hbb
          rw [he2] at this
          simpa using this
        obtain ⟨rlen, rlt, rmem⟩ := wroteWIds_sound H wf hw count (k + 1) hr
        refine ⟨by simp [rlen], fun i mi => ?_, fun j hj => ?_⟩
        · rcases List.mem_cons.mp mi with rfl | mi
          · exact hlt_id
          · exact rlt i mi
        · cases j with
          | zero => simpa using hld0
          | succ j' =>
            have := rmem j' (by omega)
            have hidx : base + k + (j' + 1) = base + (k + 1) + j' := by omega
            rw [hidx]; simpa using this

theorem symLoadWords_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s1 : Sym} {addr : Row} {l : List Nat}
    {items rest : Items} {ρ : Nat → Int} {st : State} {width : Nat}
    (h : symLoadWords ctx s addr width items = .ok ((l, s1), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (nonempty : 0 < width) (a : Nat)
    (ha : ∀ A : Nat, (A : Int) = ev ρ addr → A < M64 → a = A) :
    allowed (ctx.contract.perm ctx.pieces s0).read a (4 * width) = true ∧ Carried ctx s0 ρ s ρ s1 st ∧ l.length = width ∧
    (∀ i ∈ l, i < s1.terms.length) ∧
    ∀ k, k < width → load st.mem (a + 4 * k) 4 = den (inpOf ctx s0) ρ s1.terms (l.getD k 0) := by
  simp only [symLoadWords] at h
  cases hf : findOut addr ctx.contract.fixeds 0 with
  | some w0 =>
    obtain ⟨j, off, x, r, n, rfl, _, hj, ho⟩ := findOut_spec hf
    simp only [hf] at h
    have hj' : ctx.contract.fixeds[j]? = some (x, r, n) := by simpa using hj
    simp only [hj'] at h
    cases hc : Lin.isConst off with
    | none => simp only [hc] at h; exact (refuse_ok h).elim
    | some c =>
      simp only [hc] at h
      split at h
      next hcond =>
        have := V.pure_ok h
        injection this with h1 _
        injection h1 with h1 h2
        subst h1 h2
        obtain ⟨c0, cm, cn⟩ := hcond
        have hm := List.mem_of_getElem? hj'
        obtain ⟨f1, f2, f3, f4⟩ := E.fixedAt hm
        have hr : ρ r = s0.reg r := H.entry r (fixeds_lt hm)
        have eoff := ev_isConst (ρ := ρ) hc
        rw [ho, ev_sub, ev_var, hr] at eoff
        have hA : a = s0.reg r + c.toNat := ha (s0.reg r + c.toNat) (by omega) (by unfold M64 at f1 ⊢; omega)
        have hjj : (ctx.contract.fixeds ++ ctx.contract.inouts)[j]? = some (x, r, n) := by
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj').1]; exact hj'
        have hstack := E.stack
        have hmem : ∀ k, k < 4 * width → st.mem (s0.reg r + c.toNat + k) = s0.mem (s0.reg r + c.toNat + k) := by
          intro k hk
          apply H.mem
          · simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          · unfold Contract.inOut
            rw [List.any_eq_false]
            intro ⟨x', r', n'⟩ hm'
            have := f4 x' r' n' hm'
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            omega
        obtain ⟨cr, len, lt, dn⟩ := loadWords_terms (ρ := ρ) H wf (wordRuns_of hjj) hmem (by omega)
        refine ⟨allowed_of _ _ _ ?_, cr, len, lt, ?_⟩
        · intro y hy1 hy2
          simp only [Contract.perm, Bool.or_eq_true]
          left; right
          unfold Contract.inFixed
          simp only [Bool.or_eq_true]
          left
          exact List.any_eq_true.mpr ⟨(x, r, n), hm, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
        · intro k hk
          rw [hA]; exact dn k hk
      next => exact (refuse_ok h).elim
  | none =>
    simp only [hf] at h
    cases hf2 : findOut addr ctx.contract.outs 0 with
    | none =>
      simp only [hf2] at h
      cases hc : Lin.isConst (Lin.sub addr (Lin.var RSP)) with
      | none => simp only [hc] at h; exact symLoadRegionWords_sound E H wf nonempty a ha h
      | some o =>
        cases hsp : s.sp with
        | none => simp only [hc, hsp] at h; exact symLoadRegionWords_sound E H wf nonempty a ha h
        | some sp =>
          simp only [hc, hsp] at h
          split at h
          next hcond =>
            obtain ⟨hso, ho0⟩ := hcond
            cases hpr : (if width % 2 = 0 then framePairRows s o (width / 2) else none) with
            | none =>
              simp only [hpr] at h
              cases hpn : (if width % 2 = 0 then framePairNodes s o (width / 2) else none) with
              | some nodes =>
                simp only [hpn] at h
                have hw2 : width % 2 = 0 := by
                  by_cases hw : width % 2 = 0
                  · exact hw
                  · simp [hw] at hpn
                simp only [hw2, ↓reduceIte] at hpn
                have := V.pure_ok h
                injection this with h1 _
                injection h1 with h1 h2
                subst h1 h2
                obtain ⟨nlen, nmem⟩ := framePairNodes_sound H E.stackAt (width / 2) o hpn
                have hlen : nodes.length = width := by omega
                have h2w : 2 * (width / 2) = width := by omega
                have hbound0 : -(ctx.contract.stackAt s0 : Int) ≤ o := by
                  have := (nmem 0 (by omega)).1; omega
                have hrsp : ρ RSP = s0.reg RSP := H.entry RSP (by unfold Ctx.nreg Contract.regs RSP; split <;> omega)
                have eoff := ev_isConst (ρ := ρ) hc
                rw [ev_sub, ev_var, hrsp] at eoff
                have hsmall := E.small RSP
                have hstack := E.stackAt
                have hA : a = ((s0.reg RSP : Int) + o).toNat := ha ((s0.reg RSP : Int) + o).toNat (by omega) (by unfold M64 at hsmall ⊢; omega)
                obtain ⟨e, ok, tlen, tlt, tdn⟩ := termsOf_step (mk := intern)
                  (val := fun nd => match nd with | .input j idx => inpOf ctx s0 j idx | _ => 0)
                  (inp := inpOf ctx s0) (ρ := ρ) (nv := s.nvars) (T0 := s.terms) nodes s.tab
                  (fun nd mnd T _ okT => by
                    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp mnd
                    obtain ⟨_, _, j, idx, hnd, _⟩ := nmem k (by omega)
                    have hnd' : nd = .input j idx := by
                      rw [← hget]; simpa [List.getD, List.getElem?_eq_getElem hk] using hnd
                    subst hnd'
                    exact input_step okT)
                  (Ext.refl _) wf.words.ok
                refine ⟨allowed_of _ _ _ ?_, Carried.terms H wf e ok, by omega, tlt, ?_⟩
                · intro y hy1 hy2
                  simp only [Contract.perm, Bool.or_eq_true]
                  left; left; left; left
                  simp only [Contract.inFrame, Bool.and_eq_true, decide_eq_true_eq]
                  omega
                · intro k hk
                  have hk' : k < nodes.length := by omega
                  obtain ⟨_, _, j, idx, hnd, hmem⟩ := nmem k (by omega)
                  have hgk : nodes[k] = .input j idx := by
                    simpa [List.getD, List.getElem?_eq_getElem hk'] using hnd
                  have hd := tdn k hk'
                  rw [hgk] at hd
                  rw [hA, hmem]
                  simpa [List.getD, List.getElem?_eq_getElem (by omega : k < (termsOf intern nodes s.tab).1.length)] using hd.symm
              | none =>
                simp only [hpn] at h
                cases hfw : frameWIds s.frameW o width 0 with
                | none => simp only [hfw] at h; exact (refuse_ok h).elim
                | some fids =>
                  simp only [hfw] at h
                  have := V.pure_ok h
                  injection this with h1 _
                  injection h1 with h1 h2
                  subst h1 h2
                  obtain ⟨flen, flt, fmem⟩ := frameWIds_sound H wf E.stackAt width 0 o hfw
                  have hbound0 : -(ctx.contract.stackAt s0 : Int) ≤ o := by
                    have := (fmem 0 nonempty).1; omega
                  have hrsp : ρ RSP = s0.reg RSP := H.entry RSP (by unfold Ctx.nreg Contract.regs RSP; split <;> omega)
                  have eoff := ev_isConst (ρ := ρ) hc
                  rw [ev_sub, ev_var, hrsp] at eoff
                  have hsmall := E.small RSP
                  have hstack := E.stackAt
                  have hA : a = ((s0.reg RSP : Int) + o).toNat := ha ((s0.reg RSP : Int) + o).toNat (by omega) (by unfold M64 at hsmall ⊢; omega)
                  refine ⟨allowed_of _ _ _ ?_, ⟨Agree.refl _ _, Nat.le_refl _, H, wf⟩, flen, flt, ?_⟩
                  · intro y hy1 hy2
                    simp only [Contract.perm, Bool.or_eq_true]
                    left; left; left; left
                    simp only [Contract.inFrame, Bool.and_eq_true, decide_eq_true_eq]
                    omega
                  · intro k hk
                    rw [hA]
                    have hm := (fmem k hk).2.2
                    simpa only [Int.ofNat_zero, Int.mul_zero, Int.add_zero] using hm
            | some rows =>
              simp only [hpr] at h
              have hw2 : width % 2 = 0 := by
                by_cases hw : width % 2 = 0
                · exact hw
                · simp [hw] at hpr
              simp only [hw2, ↓reduceIte] at hpr
              have := V.pure_ok h
              injection this with h1 _
              injection h1 with h1 h2
              subst h1 h2
              obtain ⟨rlen, rbd, rmem⟩ := framePairRows_sound H wf E.stackAt (width / 2) o hpr
              have hlen : rows.length = width := by omega
              have h2w : 2 * (width / 2) = width := by omega
              have hbound0 : -(ctx.contract.stackAt s0 : Int) ≤ o := by
                have := (rmem 0 (by omega)).1; omega
              have hrsp : ρ RSP = s0.reg RSP := H.entry RSP (by unfold Ctx.nreg Contract.regs RSP; split <;> omega)
              have eoff := ev_isConst (ρ := ρ) hc
              rw [ev_sub, ev_var, hrsp] at eoff
              have hsmall := E.small RSP
              have hstack := E.stackAt
              have hA : a = ((s0.reg RSP : Int) + o).toNat := ha ((s0.reg RSP : Int) + o).toNat (by omega) (by unfold M64 at hsmall ⊢; omega)
              obtain ⟨e, ok, tlen, tlt, tdn⟩ := termsOf_step (mk := wAtomK s.known)
                (val := fun r => (ev ρ r % W32i).toNat)
                (inp := inpOf ctx s0) (ρ := ρ) (nv := s.nvars) (T0 := s.terms) rows s.tab
                (fun r mr T eT okT => wAtomK_step_of H wf eT okT (rbd r mr))
                (Ext.refl _) wf.words.ok
              refine ⟨allowed_of _ _ _ ?_, Carried.terms H wf e ok, by omega, tlt, ?_⟩
              · intro y hy1 hy2
                have hle := Contract.stack_le_stackAt ctx.contract s0
                simp only [Contract.perm, Bool.or_eq_true]
                left; left; left; left
                simp only [Contract.inFrame, Bool.and_eq_true, decide_eq_true_eq]
                omega
              · intro k hk
                rw [hA]
                have hm := (rmem k (by omega)).2.2
                have hd := tdn k (by omega)
                have hget : rows[k]'(by omega) = rows.getD k (Lin.const 0) := by
                  have hlt : k < rows.length := by omega
                  simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
                rw [hget] at hd
                rw [hd]
                omega
          next => exact (refuse_ok h).elim
    | some w0 =>
      obtain ⟨w, off, x, r, n, rfl, _, hw, ho⟩ := findOut_spec hf2
      simp only [hf2] at h
      have hw' : ctx.contract.outs[w]? = some (x, r, n) := by simpa using hw
      simp only [hw'] at h
      cases hc : Lin.isConst off with
      | none => simp only [hc] at h; exact (refuse_ok h).elim
      | some c =>
        simp only [hc] at h
        cases hra : runAt r (ctx.contract.fixeds ++ ctx.contract.inouts) 0 with
        | none => simp only [hra] at h; exact (refuse_ok h).elim
        | some j =>
          simp only [hra] at h
          obtain ⟨_, x', n', hj⟩ := runAt_spec hra
          have hj' : (ctx.contract.fixeds ++ ctx.contract.inouts)[j]? = some (x', r, n') := by simpa using hj
          simp only [hj'] at h
          split at h
          next hcond =>
            obtain ⟨c0, cm, cn, cn'⟩ := hcond
            have hm := List.mem_of_getElem? hw'
            have hfit := (E.out hm).1
            have hr : ρ r = s0.reg r := H.entry r (outs_lt hm)
            have eoff := ev_isConst (ρ := ρ) hc
            rw [ho, ev_sub, ev_var, hr] at eoff
            have hA : a = s0.reg r + c.toNat := ha (s0.reg r + c.toNat) (by omega) (by unfold M64 at hfit ⊢; omega)
            have hperm : allowed (ctx.contract.perm ctx.pieces s0).read a (4 * width) = true := by
              apply allowed_of
              intro y hy1 hy2
              simp only [Contract.perm, Bool.or_eq_true]
              left; right
              unfold Contract.inFixed
              simp only [Bool.or_eq_true]
              rcases List.mem_append.mp (List.mem_of_getElem? hj') with m | m
              · left
                exact List.any_eq_true.mpr ⟨(x', r, n'), m, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
              · right
                exact List.any_eq_true.mpr ⟨(x', r, n'), m, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
            split at h
            next hin =>
              have := V.pure_ok h
              injection this with h1 _
              injection h1 with h1 h2
              subst h1 h2
              have hin' : w ∈ s.intact := by simpa using hin
              have hmem : ∀ k, k < 4 * width → st.mem (s0.reg r + c.toNat + k) = s0.mem (s0.reg r + c.toNat + k) := by
                intro k hk
                have := H.words.intact w hin' x r n hw' (c.toNat + k) (by omega)
                rw [← Nat.add_assoc] at this; exact this
              obtain ⟨cr, len, lt, dn⟩ := loadWords_terms (ρ := ρ) H wf (wordRuns_of hj') hmem (by omega)
              exact ⟨hperm, cr, len, lt, fun k hk => by rw [hA]; exact dn k hk⟩
            next =>
              cases hww : wroteWIds s.wroteW w (c.toNat / 4) width 0 with
              | none => simp only [hww] at h; exact (refuse_ok h).elim
              | some ids =>
                simp only [hww] at h
                have := V.pure_ok h
                injection this with h1 _
                injection h1 with h1 h2
                subst h1 h2
                obtain ⟨wlen, wlt, wmem⟩ := wroteWIds_sound H wf hw' width 0 hww
                refine ⟨hperm, Carried.here H wf, wlen, wlt, fun k hk => ?_⟩
                rw [hA]
                have := wmem k hk
                have hidx : s0.reg r + c.toNat + 4 * k = s0.reg r + 4 * (c.toNat / 4 + 0 + k) := by omega
                rw [hidx]; exact this
          next => exact (refuse_ok h).elim

theorem valOfTerm_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s s' : Sym} {st : State} {id : Nat} {r : Row}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hid : id < s.terms.length) (h : valOfTerm s id = (r, s')) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars r ∧
      ev ρ' r = (den (inpOf ctx s0) ρ s.terms id : Int) ∧ 0 ≤ ev ρ' r ∧ ev ρ' r < W32i := by
  have hdn_lt := den_lt (ρ := ρ) wf.words.table (inpOf_lt_vec ctx s0) wf.words.rotrs id
  have alloc_case : (match knownTermVal id s.known with
      | some v => (Lin.var v, s)
      | none =>
        let v := s.nvars
        (Lin.var v, { s with nvars := v + 1, known := .termVal v id :: .word32 v (v + 1) :: s.known })) = (r, s') →
      ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars r ∧
        ev ρ' r = (den (inpOf ctx s0) ρ s.terms id : Int) ∧ 0 ≤ ev ρ' r ∧ ev ρ' r < W32i := by
    intro h0
    cases hk : knownTermVal id s.known with
    | some v =>
      rw [hk] at h0
      injection h0 with hr hs; subst hr hs
      have hm := knownTermVal_mem hk
      have hwf := wf.known _ hm
      have hho := H.known _ hm
      refine ⟨ρ, Carried.here H wf, bounded_var hwf.1, ?_, ?_, ?_⟩
      · rw [ev_var]; exact hho
      · rw [ev_var, hho]; exact Int.natCast_nonneg _
      · rw [ev_var, hho]; unfold W32 W32i at *; omega
    | none =>
      rw [hk] at h0
      injection h0 with hr hs; subst hr hs
      let val : Int := (den (inpOf ctx s0) ρ s.terms id : Int)
      let ρ' := extend ρ s.nvars val
      have ag : Agree s.nvars ρ ρ' := fun k hk' => by
        show ρ k = extend ρ s.nvars val k
        unfold extend; rw [if_neg (by omega)]
      have H' := H.agree wf ag
      have hnew : ρ' s.nvars = val := extend_new ρ s.nvars val
      have hd_ag : den (inpOf ctx s0) ρ' s.terms id = den (inpOf ctx s0) ρ s.terms id :=
        (den_agree wf.words.table (fun j r' hr' => ev_agree (wf.words.atoms j r' hr') ag) hid).symm
      have H1 : Holds ctx s0 ρ' { s with nvars := s.nvars + 1, known := .termVal s.nvars id :: .word32 s.nvars (s.nvars + 1) :: s.known } st :=
        ⟨H'.entry, H'.data, H'.reg, H'.small, H'.zf, H'.cf, H'.frame, H'.frameW, H'.frameB, H'.frameRuns, H'.facts, H'.bytes, H'.spec,
         H'.mem, H'.wrote, H'.words, fun k mk => by
           rcases List.mem_cons.mp mk with rfl | mk
           · simp only [Known.holds]; rw [hnew, hd_ag]
           · rcases List.mem_cons.mp mk with rfl | mk
             · intro v hv1 hv2
               have hv : v = s.nvars := by omega
               subst hv; rw [hnew]; unfold W32 W32i at *; omega
             · exact H'.known k mk,
         H'.range, H'.vecIntact, H'.muts, H'.mutBytes⟩
      have wf1 : WF ctx { s with nvars := s.nvars + 1, known := .termVal s.nvars id :: .word32 s.nvars (s.nvars + 1) :: s.known } :=
        ⟨Nat.le_succ_of_le wf.base, fun r hr => bounded_mono (Nat.le_succ _) (wf.reg r hr),
         Flag.bounded_mono (Nat.le_succ _) wf.zf, Flag.bounded_mono (Nat.le_succ _) wf.cf,
         fun o v m => bounded_mono (Nat.le_succ _) (wf.frame o v m), wf.frameW,
         fun o v m => bounded_mono (Nat.le_succ _) (wf.frameB o v m),
         fun fr m => FrameRun.bounded_mono (Nat.le_succ _) (wf.frameRuns fr m),
         fun f mf => bounded_mono (Nat.le_succ _) (wf.facts f mf),
         fun v r o m => ⟨Nat.lt_succ_of_lt (wf.bytes v r o m).1, bounded_mono (Nat.le_succ _) (wf.bytes v r o m).2⟩,
         fun f mf => SFact.bounded_mono (Nat.le_succ _) (wf.spec f mf),
         fun w o x m => ⟨bounded_mono (Nat.le_succ _) (wf.wrote w o x m).1, bounded_mono (Nat.le_succ _) (wf.wrote w o x m).2⟩,
         wf.words.mono rfl rfl rfl (Nat.le_succ _),
         fun k mk => by
           rcases List.mem_cons.mp mk with rfl | mk
           · exact ⟨Nat.lt_succ_self _, hid⟩
           · rcases List.mem_cons.mp mk with rfl | mk
             · exact Nat.le_refl _
             · exact Known.wf_mono (Nat.le_succ _) (Nat.le_refl _) (wf.known k mk),
         fun rg hrg => ⟨bounded_mono (Nat.le_succ _) (wf.range rg hrg).1, fun v mv => SVal.bounded_mono (Nat.le_succ _) ((wf.range rg hrg).2 v mv)⟩,
         fun w mv bc m => SVal.bounded_mono (Nat.le_succ _) (wf.muts w mv bc m),
         fun v mv o m => ⟨Nat.lt_succ_of_lt (wf.mutBytes v mv o m).1, SVal.bounded_mono (Nat.le_succ _) (wf.mutBytes v mv o m).2.1, bounded_mono (Nat.le_succ _) (wf.mutBytes v mv o m).2.2⟩,
         wf.noMutWrote, wf.noMutWroteW, wf.noMutRange⟩
      refine ⟨ρ', ⟨ag, Nat.le_succ _, H1, wf1⟩, bounded_var (Nat.lt_succ_self _), ?_, ?_, ?_⟩
      · rw [ev_var, hnew]
      · rw [ev_var, hnew]; exact Int.natCast_nonneg _
      · rw [ev_var, hnew]; unfold W32 W32i at *; omega
  unfold valOfTerm at h
  dsimp only at h
  cases hget : s.tab.arr[id]? with
  | none => simp only [hget] at h; exact alloc_case h
  | some nd =>
    cases nd with
    | atom r0 =>
      simp only [hget] at h
      by_cases hw32 : isWord32Row s r0 = true
      · simp only [hw32, ↓reduceIte] at h
        injection h with hr hs; subst hr hs
        have hget' : s.terms[id]? = some (.atom r0) := by simpa [Sym.terms, Tab.list] using hget
        have hb := wf.words.atoms id r0 hget'
        have ⟨h0, h1⟩ := isWord32Row_sound H hw32
        have hd := den_node (inp := inpOf ctx s0) (ρ := ρ) wf.words.table hget'
        simp only [Node.value] at hd
        refine ⟨ρ, Carried.here H wf, hb, ?_, h0, h1⟩
        rw [hd]
        have : ev ρ r0 % W32i = ev ρ r0 := Int.emod_eq_of_lt h0 h1
        omega
      · simp only [hw32, ↓reduceIte] at h
        exact alloc_case h
    | input _ _ | add _ | xor _ _ | mul _ _ | band _ _ | rotr _ _ | shl _ _ | shr _ _ | ult _ _ | sel _ _ _ =>
      simp only [hget] at h; exact alloc_case h

theorem symLoadWordScalar_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) : LoadWordOk E := by
  intro s s' addr size v items rest ρ st a h H wf hlt ha
  have hloc : ∀ A : Nat, (A : Int) = ev ρ addr → A < M64 → a = A := by
    intro A eA ltA; unfold M64 at hlt ltA; omega
  unfold symLoadWordScalar at h
  split at h
  next hs4 =>
    subst hs4
    obtain ⟨⟨ids, s1⟩, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨al, c1, hlen, hidlt, hld⟩ := symLoadWords_sound E e1 H wf (by decide) a hloc
    cases ids with
    | nil => simp at hlen
    | cons id0 more =>
      cases more with
      | cons _ _ => simp at hlen
      | nil =>
        simp only at h
        cases hv0 : valOfTerm s1 id0 with
        | mk r0 s2 =>
          rw [hv0] at h
          have hp := V.pure_ok h
          injection hp with hp _; injection hp with hv hs; subst hv hs
          obtain ⟨ρ2, c2, hbr, hevr, h0, h1⟩ := valOfTerm_sound c1.holds c1.wf (hidlt id0 (by simp)) hv0
          have hld0 := hld 0 (by decide)
          simp only [Nat.mul_zero, Nat.add_zero, List.getD_cons_zero] at hld0
          refine ⟨ρ2, c1.then c2, al, ?_, ?_, hbr⟩
          · have hlt4 := load_lt st.mem a 4
            have h4 : (256 : Nat) ^ 4 < M64 := by decide
            omega
          · rw [hevr, ← hld0]
  next =>
    split at h
    next hs8 =>
      subst hs8
      obtain ⟨⟨ids, s1⟩, r1, e1, h⟩ := V.bind_ok h
      obtain ⟨al, c1, hlen, hidlt, hld⟩ := symLoadWords_sound E e1 H wf (by decide) a hloc
      cases ids with
      | nil => simp at hlen
      | cons id0 more =>
        cases more with
        | nil => simp at hlen
        | cons id1 more2 =>
          cases more2 with
          | cons _ _ => simp at hlen
          | nil =>
            simp only at h
            cases hv0 : valOfTerm s1 id0 with
            | mk r0 s2 =>
              rw [hv0] at h
              cases hv1 : valOfTerm s2 id1 with
              | mk r1 s3 =>
                rw [hv1] at h
                have hp := V.pure_ok h
                injection hp with hp _; injection hp with hv hs; subst hv hs
                have hteq : s2.terms = s1.terms := by
                  have := hv0; unfold valOfTerm at this; dsimp only at this
                  split at this
                  · injection this with _ h2; subst h2; rfl
                  · split at this <;> (injection this with _ h2; subst h2; rfl)
                obtain ⟨ρ2, c2, hbr0, hevr0, h00, h01⟩ := valOfTerm_sound c1.holds c1.wf (hidlt id0 (by simp)) hv0
                have hid1 : id1 < s2.terms.length := by rw [hteq]; exact hidlt id1 (by simp)
                obtain ⟨ρ3, c3, hbr1, hevr1, h10, h11⟩ := valOfTerm_sound c2.holds c2.wf hid1 hv1
                have hevr0' : ev ρ3 r0 = ev ρ2 r0 := (ev_agree hbr0 c3.agree).symm
                have hdn1 : den (inpOf ctx s0) ρ2 s2.terms id1 = den (inpOf ctx s0) ρ s1.terms id1 := by
                  rw [hteq]
                  exact (den_agree c1.wf.words.table (fun j rr hrr => ev_agree (c1.wf.words.atoms j rr hrr) c2.agree) (hidlt id1 (by simp))).symm
                have hld0 : load st.mem a 4 = den (inpOf ctx s0) ρ s1.terms id0 := hld 0 (by decide)
                have hld1 : load st.mem (a + 4) 4 = den (inpOf ctx s0) ρ s1.terms id1 := hld 1 (by decide)
                have hhalves := load_halves_vec st.mem a
                refine ⟨ρ3, (c1.then c2).then c3, al, ?_, ?_, bounded_add (bounded_mono c3.mono hbr0) (bounded_scale _ hbr1)⟩
                · have hlt8 := load_lt st.mem a 8; rw [pow8] at hlt8; exact hlt8
                · rw [ev_add, ev_scale, hevr0', hevr0, hevr1, hdn1, ← hld0, ← hld1, hhalves]
                  rw [Int.natCast_add, Int.natCast_mul]; rfl
    next => exact (refuse_ok h).elim

theorem symMemWords_sound {ctx : Ctx} {p : Program} {s0 st : State} {ρ : Nat → Int} {s s' : Sym} {l : List Nat}
    {bind : Bind} {args : List Expr} {width : Nat} {items rest : Items} (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (nonempty : 0 < width) (h : symMemWords ctx bind s args width items = .ok ((l, s'), rest)) :
    ∃ vs, values (ctx.contract.perm ctx.pieces s0) bind st args = some vs ∧
      let a := sumList vs % M64
      allowed (ctx.contract.perm ctx.pieces s0).read a (4 * width) = true ∧ Carried ctx s0 ρ s ρ s' st ∧ l.length = width ∧
      (∀ i ∈ l, i < s'.terms.length) ∧ ∀ k, k < width → load st.mem (a + 4 * k) 4 = den (inpOf ctx s0) ρ s'.terms (l.getD k 0) := by
  unfold symMemWords at h
  cases ha : symWordAddr ctx bind s args <;> simp only [ha] at h
  · exact (refuse_ok h).elim
  · obtain ⟨vs, vv, _, loc⟩ := symWordAddr_sound E H wf ha
    exact ⟨vs, vv, symLoadWords_sound E h H wf nonempty _ loc⟩

/-! ## The four words a row sets a vector register to -/

theorem isConst_constant {a : Row} {k : Int} (h : Lin.isConst a = some k) : k = a.constant := by
  unfold Lin.isConst at h
  split at h
  next => injection h with h; exact h.symm
  next => contradiction

theorem vec4_getD {f : Nat → Nat} {k : Nat} (hk : k < 4) : [f 0, f 1, f 2, f 3].getD k 0 = f k := by
  rcases lt4 hk with rfl | rfl | rfl | rfl <;> rfl

theorem getD_index {α : Type} {xs : List α} {k : Nat} (h : k < xs.length) (d : α) : xs.getD k d = xs[k] := by
  simp only [List.getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD4_mem {l : List Nat} (h : l.length = 4) {k : Nat} (hk : k < 4) : l.getD k 0 ∈ l := by
  have h' : k < l.length := by simpa only [h] using hk
  rw [getD_index h']
  exact List.getElem_mem h'

theorem word_of_const (ρ : Nat → Int) {k : Int} (h : 0 ≤ k) : k.toNat % W32 = (ev ρ (Lin.const k) % W32i).toNat := by
  rw [ev_const]; unfold W32 W32i; omega

/-- The two halves of what a general register holds: the terms made are the machine's two low lanes, and
two zeros. -/
theorem symHalves_sound {ctx : Ctx} {s0 : State} {s s1 : Sym} {x : Row} {l : List Nat} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symHalves s x items = .ok ((l, s1), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (xa : Nat) (hxa : xa < M64)
    (hx : (xa : Int) = ev ρ x) (hb : bounded s.nvars x) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s1 st ∧ (∀ i ∈ l, i < s1.terms.length) ∧
      ∀ k, k < 4 → [xa % W32, xa / W32 % W32, 0, 0].getD k 0 = den (inpOf ctx s0) ρ' s1.terms (l.getD k 0) := by
  unfold symHalves at h
  split at h
  next =>
    have := V.pure_ok h
    injection this with h1 _
    injection h1 with h1 h2
    subst h1 h2
    obtain ⟨ρ', c, hq, hr, bq, br⟩ := symDivide_sound (ctx := ctx) (s0 := s0) (m := W32i) H wf hb (by decide) (by rw [← hx]; omega)
    obtain ⟨e, ok, len, lt, dn⟩ := termsOf_step (mk := wAtomK (symDivide s x W32i).2.2.known)
      (val := fun r => (ev ρ' r % W32i).toNat) (inp := inpOf ctx s0) (ρ := ρ')
      (nv := (symDivide s x W32i).2.2.nvars) (T0 := (symDivide s x W32i).2.2.terms)
      [(symDivide s x W32i).2.1, (symDivide s x W32i).1, Lin.const 0, Lin.const 0] (symDivide s x W32i).2.2.tab
      (by
        intro r mr T eT okT
        apply wAtomK_step_of c.holds c.wf eT okT
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at mr
        rcases mr with rfl | rfl | rfl | rfl
        · exact br
        · exact bq
        · exact bounded_const _ _
        · exact bounded_const _ _)
      (Ext.refl _) c.wf.words.ok
    refine ⟨ρ', c.then (Carried.terms c.holds c.wf e ok), lt, ?_⟩
    intro k hk
    rcases lt4 hk with rfl | rfl | rfl | rfl
    · rw [dn 0 (by show _ < 4; omega)]
      show xa % W32 = (ev ρ' (symDivide s x W32i).2.1 % W32i).toNat
      rw [hr, ← hx]; unfold W32 W32i; omega
    · rw [dn 1 (by show _ < 4; omega)]
      show xa / W32 % W32 = (ev ρ' (symDivide s x W32i).1 % W32i).toNat
      rw [hq, ← hx]; unfold W32 W32i; omega
    · rw [dn 2 (by show _ < 4; omega)]
      show 0 = (ev ρ' (Lin.const 0) % W32i).toNat
      rw [ev_const]; rfl
    · rw [dn 3 (by show _ < 4; omega)]
      show 0 = (ev ρ' (Lin.const 0) % W32i).toNat
      rw [ev_const]; rfl
  next =>
    have hw : (0 ≤ ev ρ (Lin.word x) ∧ ev ρ (Lin.word x) < W32i) ∧
        (l, s1) = ((termsOf (wAtomK s.known) [x, Lin.high x, Lin.const 0, Lin.const 0] s.tab).1,
                   { s with tab := (termsOf (wAtomK s.known) [x, Lin.high x, Lin.const 0, Lin.const 0] s.tab).2 }) := by
      split at h
      next =>
        obtain ⟨_, r1, g1, h⟩ := V.bind_ok h
        obtain ⟨_, r2, g2, h⟩ := V.bind_ok h
        have g1 := entail_sound g1 ρ H.facts
        have g2 := entail_sound g2 ρ H.facts
        simp only [ev_sub, ev_const] at g2
        have := V.pure_ok h
        injection this with h1 _
        exact ⟨⟨g1, by omega⟩, h1⟩
      next hc =>
        have := V.pure_ok h
        injection this with h1 _
        exact ⟨isWord32Row_sound H (by simpa using hc), h1⟩
    obtain ⟨hw, h1⟩ := hw
    injection h1 with h1 h2
    subst h1 h2
    have eh := ev_high ρ x
    obtain ⟨e, ok, len, lt, dn⟩ := termsOf_step (mk := wAtomK s.known) (val := fun r => (ev ρ r % W32i).toNat) (inp := inpOf ctx s0) (ρ := ρ)
      (nv := s.nvars) (T0 := s.terms) [x, Lin.high x, Lin.const 0, Lin.const 0] s.tab
      (by
        intro r mr T eT okT
        apply wAtomK_step_of H wf eT okT
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at mr
        rcases mr with rfl | rfl | rfl | rfl
        · exact hb
        · exact bounded_high hb
        · exact bounded_const _ _
        · exact bounded_const _ _)
      (Ext.refl _) wf.words.ok
    refine ⟨ρ, Carried.terms H wf e ok, lt, ?_⟩
    intro k hk
    rcases lt4 hk with rfl | rfl | rfl | rfl
    · rw [dn 0 (by show _ < 4; omega)]
      show xa % W32 = (ev ρ x % W32i).toNat
      rw [← hx]; unfold W32 W32i; omega
    · rw [dn 1 (by show _ < 4; omega)]
      show xa / W32 % W32 = (ev ρ (Lin.high x) % W32i).toNat
      obtain ⟨w0, w1⟩ := hw
      unfold W32i at eh w1 ⊢
      unfold W32
      omega
    · rw [dn 2 (by show _ < 4; omega)]
      show 0 = (ev ρ (Lin.const 0) % W32i).toNat
      rw [ev_const]; rfl
    · rw [dn 3 (by show _ < 4; omega)]
      show 0 = (ev ρ (Lin.const 0) % W32i).toNat
      rw [ev_const]; rfl

theorem pure_pair {α β : Type} {a x : α} {b y : β} {items rest : Items}
    (h : (Pure.pure (a, b) : V (α × β)) items = .ok ((x, y), rest)) : x = a ∧ y = b := by
  have := V.pure_ok h
  injection this with h1 _
  injection h1 with h1 h2
  exact ⟨h1, h2⟩

/-! ## Shifts, shuffles of bytes and blends of halves -/

theorem wShl_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {a n : Nat} (ok : TableOk nv t.list)
    (ha : a < t.list.length) : Step inp ρ nv t.list (wShl a n t).2.list (wShl a n t).1 ((den inp ρ t.list a <<< n) % W32) :=
  step_of_made ok (wShl_made (t' := (wShl a n t).2) (i := (wShl a n t).1) rfl ok.wf ha) (fun r e => by cases e) (fun a k e => by cases e)

theorem wShr_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {a n : Nat} (ok : TableOk nv t.list)
    (ha : a < t.list.length) : Step inp ρ nv t.list (wShr a n t).2.list (wShr a n t).1 (den inp ρ t.list a >>> n) :=
  step_of_made ok (wShr_made (t' := (wShr a n t).2) (i := (wShr a n t).1) rfl ok.wf ha) (fun r e => by cases e) (fun a k e => by cases e)

theorem orTurns4 {T : List Node} {x0 x1 x2 x3 y0 y1 y2 y3 : Nat} {turns : List (Nat × Nat)}
    (h : orTurns T ([x0, x1, x2, x3].zip [y0, y1, y2, y3]) = some turns) :
    ∃ t0 t1 t2 t3, turns = [t0, t1, t2, t3] ∧ orTurn T x0 y0 = some t0 ∧ orTurn T x1 y1 = some t1 ∧
      orTurn T x2 y2 = some t2 ∧ orTurn T x3 y3 = some t3 := by
  simp only [List.zip_cons_cons, List.zip_nil_right, orTurns] at h
  cases h0 : orTurn T x0 y0 <;> cases h1 : orTurn T x1 y1 <;> cases h2 : orTurn T x2 y2 <;> cases h3 : orTurn T x3 y3 <;>
    simp only [h0, h1, h2, h3, reduceCtorEq] at h
  rename_i t0 t1 t2 t3
  injection h with h
  exact ⟨t0, t1, t2, t3, h.symm, rfl, rfl, rfl, rfl⟩

theorem constWords_cons {T : List Node} {a : Nat} {more : List Nat} {ks : List Int} (h : constWords T (a :: more) = some ks) :
    ∃ r k ks', T[a]? = some (.atom r) ∧ Lin.isConst r = some k ∧ constWords T more = some ks' ∧ ks = k :: ks' := by
  simp only [constWords] at h
  cases ha : T[a]? with
  | none => simp [ha] at h
  | some n =>
    cases hm : constWords T more with
    | none => cases n <;> simp [ha, hm] at h
    | some ks' =>
      cases n with
      | atom r =>
        simp only [ha, hm] at h
        cases hk : Lin.isConst r with
        | none => simp [hk] at h
        | some k =>
          simp only [hk, Option.map_some, Option.some.injEq] at h
          exact ⟨r, k, ks', rfl, hk, rfl, h.symm⟩
      | _ => simp [ha, hm] at h

/-- A term that is a number of the table is that number as a word. -/
theorem constWord_den {inp : Nat → Nat → Nat} {ρ : Nat → Int} {T : List Node} {y : Nat} {r : Row} {k : Int} (hw : WFT T)
    (hy : T[y]? = some (.atom r)) (hk : Lin.isConst r = some k) : den inp ρ T y = (k % W32i).toNat := by
  rw [den_node hw hy]
  simp only [Node.value, ev_isConst hk]

private theorem turn_bytes (x d : Nat) (hx : x < W32) (hd : d < 4) :
    let pick := fun j => x / 256 ^ ((j + d) % 4) % 256
    pick 0 + 256 * pick 1 + 65536 * pick 2 + 16777216 * pick 3 = rotr x (8 * d) := by
  unfold W32 at hx
  rcases lt4 hd with rfl | rfl | rfl | rfl <;> simp [rotr] <;> omega

/-- The first byte proposes a distance. Every byte must actually select
that position in its own word. In particular none may request a zero. -/
private theorem shuffleTurn_sound {ks : List Int} {n : Nat} (ht : shuffleTurn ks = some n)
    (a : List Nat) (ha : ∀ k, k < 4 → a.getD k 0 < W32) :
    n ≤ 32 ∧ shuffleBytes a (ks.map fun z => (z % W32i).toNat) =
      (List.range 4).map fun k => rotr (a.getD k 0) n := by
  let b := ks.map fun z => (z % W32i).toNat
  let d := byteOf b 0 % 4
  have hd : d < 4 := Nat.mod_lt _ (by decide)
  dsimp only [shuffleTurn] at ht
  split at ht
  · rename_i hits
    have eq : 8 * d = n := Option.some.inj ht
    subst n
    refine ⟨by omega, List.map_congr_left ?_⟩
    intro k hk
    have h := List.mem_range.mp hk
    have atByte (j : Nat) (hj : j < 4) :
        (if 128 ≤ byteOf b (4*k+j) then 0 else byteOf a (byteOf b (4*k+j) % 16)) =
          a.getD k 0 / 256 ^ ((j + d) % 4) % 256 := by
      have good : byteOf b (4*k+j) < 128 ∧ byteOf b (4*k+j) % 16 = 4*k + (j+d)%4 := by
        have ok := of_decide_eq_true (List.all_eq_true.mp hits (4*k+j) (List.mem_range.mpr (by omega)))
        change byteOf b _ < 128 ∧ byteOf b _ % 16 = 4 * ((4*k+j)/4) + (4*k+j+d)%4 at ok
        omega
      simp only [Nat.not_le_of_gt good.1, ↓reduceIte]
      rw [good.2, byteOf,
          show (4*k + (j+d)%4) / 4 = k by omega, show (4*k + (j+d)%4) % 4 = (j+d)%4 by omega]
    have h0 := atByte 0 (by decide)
    simp only [Nat.add_zero] at h0
    dsimp only
    rw [h0, atByte 1 (by decide), atByte 2 (by decide), atByte 3 (by decide)]
    exact turn_bytes _ _ (ha k h) hd
  · cases ht

/-- A blend of halves in which the two halves of each word come from one register: each word whole. -/
theorem blend_words {a0 a1 a2 a3 b0 b1 b2 b3 i : Nat} (ha0 : a0 < W32) (ha1 : a1 < W32) (ha2 : a2 < W32) (ha3 : a3 < W32)
    (hb0 : b0 < W32) (hb1 : b1 < W32) (hb2 : b2 < W32) (hb3 : b3 < W32)
    (hi : (List.range 4).all (fun k => i / 4 ^ k % 4 == 0 || i / 4 ^ k % 4 == 3) = true) :
    blendHalves [a0, a1, a2, a3] [b0, b1, b2, b3] i =
      (List.range 4).map (fun k => if i / 4 ^ k % 4 = 3 then [b0, b1, b2, b3].getD k 0 else [a0, a1, a2, a3].getD k 0) := by
  unfold W32 at *
  simp [List.range, List.range.loop] at hi
  obtain ⟨c0, c1, c2, c3⟩ := hi
  simp [blendHalves, halfOf, List.range, List.range.loop]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals (repeat' split)
  all_goals (try simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some])
  all_goals omega

/-- `each32`: what the verifier takes the four words to be, the machine sets. -/
theorem symEach32_sound {ctx : Ctx} {s0 : State} (bind : Bind) {s s1 : Sym}  {args : List Expr} {l : List Nat}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symEach32 bind s args items = .ok ((l, s1), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s1 st ∧ ∃ lanes, lanesOf (ctx.contract.perm ctx.pieces s0) bind st (.call "each32" args) = some lanes ∧
      (∀ i ∈ l, i < s1.terms.length) ∧ ∀ k, k < 4 → lanes.getD k 0 = den (inpOf ctx s0) ρ' s1.terms (l.getD k 0) := by
  unfold symEach32 at h
  rcases args with _ | ⟨e1, _ | ⟨a, _ | ⟨b, _ | ⟨e4, more⟩⟩⟩⟩
  · exact (refuse_ok h).elim
  · exact (refuse_ok h).elim
  · exact (refuse_ok h).elim
  · cases e1 with
    | number _ => exact (refuse_ok h).elim
    | lane _ _ => exact (refuse_ok h).elim
    | call _ _ => exact (refuse_ok h).elim
    | name op =>
      cases hx : symVec bind s a with
      | none => simp only [hx] at h; exact (refuse_ok h).elim
      | some x =>
        simp only [hx] at h
        obtain ⟨rx, lenx, ltx, hvx, hdx⟩ := symVec_sound H wf hx
        obtain ⟨x0, x1, x2, x3, rfl⟩ := list4 lenx
        cases hy : symVec bind s b with
        | some y =>
          simp only [hy] at h
          obtain ⟨ry, leny, lty, hvy, hdy⟩ := symVec_sound H wf hy
          obtain ⟨y0, y1, y2, y3, rfl⟩ := list4 leny
          split at h
          next hop =>
            have oe : op = "add32" := by simpa using hop
            subst oe
            obtain ⟨rfl, rfl⟩ := pure_pair h
            obtain ⟨e, ok, len, lt, dn⟩ := termsOf_step (mk := fun (q : Nat × Nat) => wAdd q.1 q.2)
              (val := fun q => (den (inpOf ctx s0) ρ s.terms q.1 + den (inpOf ctx s0) ρ s.terms q.2) % W32)
              (inp := inpOf ctx s0) (ρ := ρ) (nv := s.nvars) (T0 := s.terms) ([x0, x1, x2, x3].zip [y0, y1, y2, y3]) s.tab
              (by
                intro q mq T eT okT
                have m1 := ltx q.1 (List.of_mem_zip (a := q.1) (b := q.2) mq).1
                have m2 := lty q.2 (List.of_mem_zip (a := q.1) (b := q.2) mq).2
                have S := wAdd_step (ρ := ρ) (inpOf_lt ctx s0) okT (Nat.lt_of_lt_of_le m1 eT.le) (Nat.lt_of_lt_of_le m2 eT.le)
                rw [den_ext wf.words.table eT m1, den_ext wf.words.table eT m2] at S
                exact S)
              (Ext.refl _) wf.words.ok
            refine ⟨ρ, Carried.terms H wf e ok,
              [(st.vec rx 0 + st.vec ry 0) % W32, (st.vec rx 1 + st.vec ry 1) % W32, (st.vec rx 2 + st.vec ry 2) % W32,
               (st.vec rx 3 + st.vec ry 3) % W32], ?_, lt, ?_⟩
            · simp [lanesOf, hvx, hvy, prim32]
            · intro k hk
              rcases lt4 hk with rfl | rfl | rfl | rfl
              · rw [dn 0 (by show _ < 4; omega), hdx 0 (by omega), hdy 0 (by omega)]; rfl
              · rw [dn 1 (by show _ < 4; omega), hdx 1 (by omega), hdy 1 (by omega)]; rfl
              · rw [dn 2 (by show _ < 4; omega), hdx 2 (by omega), hdy 2 (by omega)]; rfl
              · rw [dn 3 (by show _ < 4; omega), hdx 3 (by omega), hdy 3 (by omega)]; rfl
          next hop =>
            split at h
            next hop2 =>
              have oe : op = "xor32" := by simpa using hop2
              subst oe
              obtain ⟨rfl, rfl⟩ := pure_pair h
              obtain ⟨e, ok, len, lt, dn⟩ := termsOf_step (mk := fun (q : Nat × Nat) => wXor q.1 q.2)
                (val := fun q => den (inpOf ctx s0) ρ s.terms q.1 ^^^ den (inpOf ctx s0) ρ s.terms q.2)
                (inp := inpOf ctx s0) (ρ := ρ) (nv := s.nvars) (T0 := s.terms) ([x0, x1, x2, x3].zip [y0, y1, y2, y3]) s.tab
                (by
                  intro q mq T eT okT
                  have m1 := ltx q.1 (List.of_mem_zip (a := q.1) (b := q.2) mq).1
                  have m2 := lty q.2 (List.of_mem_zip (a := q.1) (b := q.2) mq).2
                  have S := wXor_step (inp := inpOf ctx s0) (ρ := ρ) okT (Nat.lt_of_lt_of_le m1 eT.le) (Nat.lt_of_lt_of_le m2 eT.le)
                  rw [den_ext wf.words.table eT m1, den_ext wf.words.table eT m2] at S
                  exact S)
                (Ext.refl _) wf.words.ok
              refine ⟨ρ, Carried.terms H wf e ok,
                [st.vec rx 0 ^^^ st.vec ry 0, st.vec rx 1 ^^^ st.vec ry 1, st.vec rx 2 ^^^ st.vec ry 2, st.vec rx 3 ^^^ st.vec ry 3],
                ?_, lt, ?_⟩
              · simp [lanesOf, hvx, hvy, prim32]
              · intro k hk
                rcases lt4 hk with rfl | rfl | rfl | rfl
                · rw [dn 0 (by show _ < 4; omega), hdx 0 (by omega), hdy 0 (by omega)]; rfl
                · rw [dn 1 (by show _ < 4; omega), hdx 1 (by omega), hdy 1 (by omega)]; rfl
                · rw [dn 2 (by show _ < 4; omega), hdx 2 (by omega), hdy 2 (by omega)]; rfl
                · rw [dn 3 (by show _ < 4; omega), hdx 3 (by omega), hdy 3 (by omega)]; rfl
            next hop2 =>
              split at h
              next hop2a =>
                have oe : op = "and32" := by simpa using hop2a
                subst oe
                obtain ⟨rfl, rfl⟩ := pure_pair h
                obtain ⟨e, ok, len, lt, dn⟩ := termsOf_step (mk := fun (q : Nat × Nat) => wAnd q.1 q.2)
                  (val := fun q => den (inpOf ctx s0) ρ s.terms q.1 &&& den (inpOf ctx s0) ρ s.terms q.2)
                  (inp := inpOf ctx s0) (ρ := ρ) (nv := s.nvars) (T0 := s.terms) ([x0, x1, x2, x3].zip [y0, y1, y2, y3]) s.tab
                  (by
                    intro q mq T eT okT
                    have m1 := ltx q.1 (List.of_mem_zip (a := q.1) (b := q.2) mq).1
                    have m2 := lty q.2 (List.of_mem_zip (a := q.1) (b := q.2) mq).2
                    have S := wAnd_step (inp := inpOf ctx s0) (ρ := ρ) okT (Nat.lt_of_lt_of_le m1 eT.le) (Nat.lt_of_lt_of_le m2 eT.le)
                    rw [den_ext wf.words.table eT m1, den_ext wf.words.table eT m2] at S
                    exact S)
                  (Ext.refl _) wf.words.ok
                refine ⟨ρ, Carried.terms H wf e ok,
                  [st.vec rx 0 &&& st.vec ry 0, st.vec rx 1 &&& st.vec ry 1, st.vec rx 2 &&& st.vec ry 2, st.vec rx 3 &&& st.vec ry 3],
                  ?_, lt, ?_⟩
                · simp [lanesOf, hvx, hvy, prim32]
                · intro k hk
                  rcases lt4 hk with rfl | rfl | rfl | rfl
                  · rw [dn 0 (by show _ < 4; omega), hdx 0 (by omega), hdy 0 (by omega)]; rfl
                  · rw [dn 1 (by show _ < 4; omega), hdx 1 (by omega), hdy 1 (by omega)]; rfl
                  · rw [dn 2 (by show _ < 4; omega), hdx 2 (by omega), hdy 2 (by omega)]; rfl
                  · rw [dn 3 (by show _ < 4; omega), hdx 3 (by omega), hdy 3 (by omega)]; rfl
              next hop2a =>
                split at h
                next hop3 =>
                  -- the or of a vector with itself (`mov vD.16b, vS.16b` = `orr vD.16b, vS.16b, vS.16b`)
                  -- or of a word shifted left and the same word shifted right: the word turned
                  have oe : op = "or32" := by simpa using hop3
                  subst oe
                  split at h
                  next hxy =>
                    have heq : [x0, x1, x2, x3] = [y0, y1, y2, y3] := by simpa using hxy
                    obtain ⟨rfl, rfl⟩ := pure_pair h
                    have hsame : ∀ k, k < 4 → st.vec rx k = st.vec ry k := fun k hk => by
                      rw [hdx k hk, hdy k hk, heq]
                    refine ⟨ρ, Carried.terms H wf (Ext.refl _) wf.words.ok,
                      [st.vec rx 0 ||| st.vec ry 0, st.vec rx 1 ||| st.vec ry 1,
                       st.vec rx 2 ||| st.vec ry 2, st.vec rx 3 ||| st.vec ry 3], ?_, ltx, ?_⟩
                    · simp [lanesOf, hvx, hvy, prim32]
                    · intro k hk
                      rcases lt4 hk with rfl | rfl | rfl | rfl
                      · rw [← hsame 0 (by omega), Nat.or_self, hdx 0 (by omega)]; rfl
                      · rw [← hsame 1 (by omega), Nat.or_self, hdx 1 (by omega)]; rfl
                      · rw [← hsame 2 (by omega), Nat.or_self, hdx 2 (by omega)]; rfl
                      · rw [← hsame 3 (by omega), Nat.or_self, hdx 3 (by omega)]; rfl
                  next hxy =>
                  cases ht : orTurns s.terms ([x0, x1, x2, x3].zip [y0, y1, y2, y3]) with
                  | none => simp only [ht] at h; exact (refuse_ok h).elim
                  | some turns =>
                    simp only [ht] at h
                    obtain ⟨rfl, rfl⟩ := pure_pair h
                    obtain ⟨t0, t1, t2, t3, rfl, g0, g1, g2, g3⟩ := orTurns4 ht
                    have dl : ∀ i, den (inpOf ctx s0) ρ s.terms i < W32 := fun i => den_lt wf.words.table (inpOf_lt ctx s0) wf.words.rotrs i
                    have o0 := orTurn_sound (inp := inpOf ctx s0) (ρ := ρ) wf.words.table dl g0
                    have o1 := orTurn_sound (inp := inpOf ctx s0) (ρ := ρ) wf.words.table dl g1
                    have o2 := orTurn_sound (inp := inpOf ctx s0) (ρ := ρ) wf.words.table dl g2
                    have o3 := orTurn_sound (inp := inpOf ctx s0) (ρ := ρ) wf.words.table dl g3
                    obtain ⟨e, ok, len, lt, dn⟩ := termsOf_step (mk := fun (q : Nat × Nat) => wRotr q.1 q.2)
                      (val := fun q => rotr (den (inpOf ctx s0) ρ s.terms q.1) q.2)
                      (inp := inpOf ctx s0) (ρ := ρ) (nv := s.nvars) (T0 := s.terms) [t0, t1, t2, t3] s.tab
                      (by
                        intro q mq T eT okT
                        have hq : q.1 < s.terms.length ∧ q.2 ≤ 32 := by
                          simp only [List.mem_cons, List.mem_nil_iff, or_false] at mq
                          rcases mq with rfl | rfl | rfl | rfl
                          · exact ⟨o0.1, o0.2.1⟩
                          · exact ⟨o1.1, o1.2.1⟩
                          · exact ⟨o2.1, o2.2.1⟩
                          · exact ⟨o3.1, o3.2.1⟩
                        have S := wRotr_step (inp := inpOf ctx s0) (ρ := ρ) okT (Nat.lt_of_lt_of_le hq.1 eT.le) hq.2
                        rw [den_ext wf.words.table eT hq.1] at S
                        exact S)
                      (Ext.refl _) wf.words.ok
                    refine ⟨ρ, Carried.terms H wf e ok,
                      [st.vec rx 0 ||| st.vec ry 0, st.vec rx 1 ||| st.vec ry 1, st.vec rx 2 ||| st.vec ry 2, st.vec rx 3 ||| st.vec ry 3],
                      ?_, lt, ?_⟩
                    · simp [lanesOf, hvx, hvy, prim32]
                    · intro k hk
                      rcases lt4 hk with rfl | rfl | rfl | rfl
                      · rw [dn 0 (by show _ < 4; omega), hdx 0 (by omega), hdy 0 (by omega)]; exact o0.2.2
                      · rw [dn 1 (by show _ < 4; omega), hdx 1 (by omega), hdy 1 (by omega)]; exact o1.2.2
                      · rw [dn 2 (by show _ < 4; omega), hdx 2 (by omega), hdy 2 (by omega)]; exact o2.2.2
                      · rw [dn 3 (by show _ < 4; omega), hdx 3 (by omega), hdy 3 (by omega)]; exact o3.2.2
                next => exact (refuse_ok h).elim
        | none =>
          simp only [hy] at h
          cases hn : symNumber bind b with
          | none => simp only [hn] at h; exact (refuse_ok h).elim
          | some n =>
            simp only [hn] at h
            split at h
            next hop =>
              have oe : op = "ror32" := by simpa using hop
              subst oe
              obtain ⟨rfl, rfl⟩ := pure_pair h
              obtain ⟨n0, n_lt, vn, vecn⟩ := symNumber_sound (perm := ctx.contract.perm ctx.pieces s0) (st := st) hn
              obtain ⟨e, ok, len, lt, dn⟩ := termsOf_step (mk := fun q => wRotr q (n.toNat % 32))
                (val := fun q => rotr (den (inpOf ctx s0) ρ s.terms q) (n.toNat % 32))
                (inp := inpOf ctx s0) (ρ := ρ) (nv := s.nvars) (T0 := s.terms) [x0, x1, x2, x3] s.tab
                (by
                  intro q mq T eT okT
                  have m1 := ltx q mq
                  have S := wRotr_step (inp := inpOf ctx s0) (ρ := ρ) (n := n.toNat % 32) okT (Nat.lt_of_lt_of_le m1 eT.le) (by omega)
                  rw [den_ext wf.words.table eT m1] at S
                  exact S)
                (Ext.refl _) wf.words.ok
              refine ⟨ρ, Carried.terms H wf e ok,
                [rotr (st.vec rx 0) (n.toNat % 32), rotr (st.vec rx 1) (n.toNat % 32), rotr (st.vec rx 2) (n.toNat % 32),
                 rotr (st.vec rx 3) (n.toNat % 32)], ?_, lt, ?_⟩
              · simp [lanesOf, hvx, vecn, vn, prim32]
              · intro k hk
                rcases lt4 hk with rfl | rfl | rfl | rfl
                · rw [dn 0 (by show _ < 4; omega), hdx 0 (by omega)]; rfl
                · rw [dn 1 (by show _ < 4; omega), hdx 1 (by omega)]; rfl
                · rw [dn 2 (by show _ < 4; omega), hdx 2 (by omega)]; rfl
                · rw [dn 3 (by show _ < 4; omega), hdx 3 (by omega)]; rfl
            next hop =>
              split at h
              next hop2 =>
                have oe : op = "shl32" := by simpa using hop2
                subst oe
                obtain ⟨rfl, rfl⟩ := pure_pair h
                obtain ⟨n0, n_lt, vn, vecn⟩ := symNumber_sound (perm := ctx.contract.perm ctx.pieces s0) (st := st) hn
                obtain ⟨e, ok, len, lt, dn⟩ := termsOf_step (mk := fun q => wShl q n.toNat)
                  (val := fun q => (den (inpOf ctx s0) ρ s.terms q <<< n.toNat) % W32)
                  (inp := inpOf ctx s0) (ρ := ρ) (nv := s.nvars) (T0 := s.terms) [x0, x1, x2, x3] s.tab
                  (by
                    intro q mq T eT okT
                    have m1 := ltx q mq
                    have S := wShl_step (inp := inpOf ctx s0) (ρ := ρ) (n := n.toNat) okT (Nat.lt_of_lt_of_le m1 eT.le)
                    rw [den_ext wf.words.table eT m1] at S
                    exact S)
                  (Ext.refl _) wf.words.ok
                refine ⟨ρ, Carried.terms H wf e ok,
                  [(st.vec rx 0 <<< n.toNat) % W32, (st.vec rx 1 <<< n.toNat) % W32, (st.vec rx 2 <<< n.toNat) % W32,
                   (st.vec rx 3 <<< n.toNat) % W32], ?_, lt, ?_⟩
                · simp [lanesOf, hvx, vecn, vn, prim32]
                · intro k hk
                  rcases lt4 hk with rfl | rfl | rfl | rfl
                  · rw [dn 0 (by show _ < 4; omega), hdx 0 (by omega)]; rfl
                  · rw [dn 1 (by show _ < 4; omega), hdx 1 (by omega)]; rfl
                  · rw [dn 2 (by show _ < 4; omega), hdx 2 (by omega)]; rfl
                  · rw [dn 3 (by show _ < 4; omega), hdx 3 (by omega)]; rfl
              next hop2 =>
                split at h
                next hop3 =>
                  have oe : op = "shr32" := by simpa using hop3
                  subst oe
                  obtain ⟨rfl, rfl⟩ := pure_pair h
                  obtain ⟨n0, n_lt, vn, vecn⟩ := symNumber_sound (perm := ctx.contract.perm ctx.pieces s0) (st := st) hn
                  obtain ⟨e, ok, len, lt, dn⟩ := termsOf_step (mk := fun q => wShr q n.toNat)
                    (val := fun q => den (inpOf ctx s0) ρ s.terms q >>> n.toNat)
                    (inp := inpOf ctx s0) (ρ := ρ) (nv := s.nvars) (T0 := s.terms) [x0, x1, x2, x3] s.tab
                    (by
                      intro q mq T eT okT
                      have m1 := ltx q mq
                      have S := wShr_step (inp := inpOf ctx s0) (ρ := ρ) (n := n.toNat) okT (Nat.lt_of_lt_of_le m1 eT.le)
                      rw [den_ext wf.words.table eT m1] at S
                      exact S)
                    (Ext.refl _) wf.words.ok
                  refine ⟨ρ, Carried.terms H wf e ok,
                    [st.vec rx 0 >>> n.toNat, st.vec rx 1 >>> n.toNat, st.vec rx 2 >>> n.toNat, st.vec rx 3 >>> n.toNat], ?_, lt, ?_⟩
                  · simp [lanesOf, hvx, vecn, vn, prim32]
                  · intro k hk
                    rcases lt4 hk with rfl | rfl | rfl | rfl
                    · rw [dn 0 (by show _ < 4; omega), hdx 0 (by omega)]; rfl
                    · rw [dn 1 (by show _ < 4; omega), hdx 1 (by omega)]; rfl
                    · rw [dn 2 (by show _ < 4; omega), hdx 2 (by omega)]; rfl
                    · rw [dn 3 (by show _ < 4; omega), hdx 3 (by omega)]; rfl
                next => exact (refuse_ok h).elim
  · exact (refuse_ok h).elim

/-- `shuffle_bytes`: what the verifier takes the four words to be, the machine sets. -/
theorem symShuffle_sound {ctx : Ctx} {s0 : State} (bind : Bind) {s s1 : Sym} {args : List Expr} {l : List Nat}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symShuffle bind s args items = .ok ((l, s1), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s1 st ∧ ∃ lanes, lanesOf (ctx.contract.perm ctx.pieces s0) bind st (.call "shuffle_bytes" args) = some lanes ∧
      (∀ i ∈ l, i < s1.terms.length) ∧ ∀ k, k < 4 → lanes.getD k 0 = den (inpOf ctx s0) ρ' s1.terms (l.getD k 0) := by
  unfold symShuffle at h
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, more⟩⟩⟩
  · exact (refuse_ok h).elim
  · exact (refuse_ok h).elim
  · cases hx : symVec bind s a <;> cases hy : symVec bind s b <;> simp only [hx, hy] at h
    all_goals try exact (refuse_ok h).elim
    rename_i x y
    obtain ⟨rx, lenx, ltx, hvx, hdx⟩ := symVec_sound H wf hx
    obtain ⟨ry, leny, lty, hvy, hdy⟩ := symVec_sound H wf hy
    obtain ⟨x0, x1, x2, x3, rfl⟩ := list4 lenx
    obtain ⟨y0, y1, y2, y3, rfl⟩ := list4 leny
    cases hn : (constWords s.terms [y0, y1, y2, y3]).bind shuffleTurn with
    | none => simp only [hn] at h; exact (refuse_ok h).elim
    | some n =>
      simp only [hn] at h
      obtain ⟨rfl, rfl⟩ := pure_pair h
      obtain ⟨ks, hks, htn⟩ := Option.bind_eq_some_iff.mp hn
      obtain ⟨r0, k0, ks0, a0, c0, m0, rfl⟩ := constWords_cons hks
      obtain ⟨r1, k1, ks1, a1, c1, m1, rfl⟩ := constWords_cons m0
      obtain ⟨r2, k2, ks2, a2, c2, m2, rfl⟩ := constWords_cons m1
      obtain ⟨r3, k3, ks3, a3, c3, m3, rfl⟩ := constWords_cons m2
      have e3 : ks3 = [] := by simp only [constWords, Option.some.injEq] at m3; exact m3.symm
      subst e3
      have dl : ∀ i, den (inpOf ctx s0) ρ s.terms i < W32 := fun i => den_lt wf.words.table (inpOf_lt ctx s0) wf.words.rotrs i
      have vx : ∀ k, k < 4 → st.vec rx k < W32 := fun k hk => by rw [hdx k hk]; exact dl _
      have d0 : st.vec ry 0 = (k0 % W32i).toNat := by rw [hdy 0 (by omega)]; exact constWord_den wf.words.table a0 c0
      have d1 : st.vec ry 1 = (k1 % W32i).toNat := by rw [hdy 1 (by omega)]; exact constWord_den wf.words.table a1 c1
      have d2 : st.vec ry 2 = (k2 % W32i).toNat := by rw [hdy 2 (by omega)]; exact constWord_den wf.words.table a2 c2
      have d3 : st.vec ry 3 = (k3 % W32i).toNat := by rw [hdy 3 (by omega)]; exact constWord_den wf.words.table a3 c3
      have turn : n ≤ 32 ∧ shuffleBytes [st.vec rx 0, st.vec rx 1, st.vec rx 2, st.vec rx 3] [st.vec ry 0, st.vec ry 1, st.vec ry 2, st.vec ry 3] =
          [rotr (st.vec rx 0) n, rotr (st.vec rx 1) n, rotr (st.vec rx 2) n, rotr (st.vec rx 3) n] := by
        rw [d0, d1, d2, d3]
        exact shuffleTurn_sound htn [st.vec rx 0, st.vec rx 1, st.vec rx 2, st.vec rx 3] (fun k hk => by
          rcases lt4 hk with rfl | rfl | rfl | rfl <;> exact vx _ (by decide))
      obtain ⟨e, ok, len, lt, dn⟩ := termsOf_step (mk := byteTurn n)
        (val := fun q => rotr (den (inpOf ctx s0) ρ s.terms q) n)
        (inp := inpOf ctx s0) (ρ := ρ) (nv := s.nvars) (T0 := s.terms) [x0, x1, x2, x3] s.tab
        (by
          intro q mq T eT okT
          have m1 := ltx q mq
          have bound := Nat.lt_of_lt_of_le m1 eT.le
          by_cases zero : n = 0
          · subst n
            exact ⟨Ext.refl _, okT, bound, by simp [byteTurn, rotr, Nat.mod_one, den_ext wf.words.table eT m1]⟩
          · have S := wRotr_step (inp := inpOf ctx s0) (ρ := ρ) (n := n) okT bound turn.1
            rw [den_ext wf.words.table eT m1] at S
            simpa only [byteTurn, zero, ↓reduceIte] using S)
        (Ext.refl _) wf.words.ok
      refine ⟨ρ, Carried.terms H wf e ok,
        [rotr (st.vec rx 0) n, rotr (st.vec rx 1) n, rotr (st.vec rx 2) n, rotr (st.vec rx 3) n], ?_, lt, ?_⟩
      · simp [lanesOf, hvx, hvy, turn.2]
      · intro k hk
        rcases lt4 hk with rfl | rfl | rfl | rfl
        · rw [dn 0 (by show _ < 4; omega), hdx 0 (by omega)]; rfl
        · rw [dn 1 (by show _ < 4; omega), hdx 1 (by omega)]; rfl
        · rw [dn 2 (by show _ < 4; omega), hdx 2 (by omega)]; rfl
        · rw [dn 3 (by show _ < 4; omega), hdx 3 (by omega)]; rfl
  · exact (refuse_ok h).elim

private theorem shr_or_shl_eq_xor {l h s : Nat} (hl : l < W32) (hs2 : s < 32) :
    (l >>> s) ||| ((h <<< (32 - s)) % W32) = (l >>> s) ^^^ ((h <<< (32 - s)) % W32) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_xor]
  by_cases hj : j < 32 - s
  · have hsh : ((h <<< (32 - s)) % W32).testBit j = false := by
      have : (h <<< (32 - s)) % (2 ^ 32) = (h <<< (32 - s)) % W32 := rfl
      rw [← this, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
      simp [show ¬(32 - s ≤ j) by omega]
    rw [hsh]; simp
  · have hsr : (l >>> s).testBit j = false := by
      rw [Nat.testBit_shiftRight]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hsr]; simp

private theorem wXar64Rot_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab}
    {lo hi r : Nat}
    (ok : TableOk nv t.list) (hinp : ∀ j o, inp j o < W32)
    (hlo : lo < t.list.length) (hhi : hi < t.list.length) (hr1 : 0 < r) (hr2 : r < 32) :
    let res := wXar64Rot lo hi r t
    let want := xar64Rot (den inp ρ t.list lo) (den inp ρ t.list hi) r
    Ext t.list res.2.list ∧ TableOk nv res.2.list ∧
    res.1.1 < res.2.list.length ∧ res.1.2 < res.2.list.length ∧
    den inp ρ res.2.list res.1.1 = want.1 ∧ den inp ρ res.2.list res.1.2 = want.2 := by
  unfold wXar64Rot xar64Rot
  dsimp only
  have dlo_lt : den inp ρ t.list lo < W32 := den_lt ok.wf hinp ok.rotrs _
  have dhi_lt : den inp ρ t.list hi < W32 := den_lt ok.wf hinp ok.rotrs _
  by_cases heq : lo = hi
  · subst heq
    simp only [beq_self_eq_true, ↓reduceIte]
    have sr := wRotr_step (inp := inp) (ρ := ρ) ok hlo (by omega : r ≤ 32)
    have hrot : den inp ρ t.list lo >>> r ||| (den inp ρ t.list lo <<< (32 - r)) % W32 =
        rotr (den inp ρ t.list lo) r := by
      rw [Nat.or_comm, shl_or_shr dlo_lt (by omega)]
    exact ⟨sr.ext, sr.ok, sr.lt, sr.lt, by rw [sr.den, hrot], by rw [sr.den, hrot]⟩
  · simp only [heq, beq_iff_eq, ↓reduceIte]
    have s1 := wShr_step (inp := inp) (ρ := ρ) (n := r) ok hlo
    have s2 := wShl_step (inp := inp) (ρ := ρ) (n := 32 - r) s1.ok (Nat.lt_of_lt_of_le hhi s1.ext.le)
    have s3 := wXor_step (inp := inp) (ρ := ρ) s2.ok (Nat.lt_of_lt_of_le s1.lt s2.ext.le) s2.lt
    have e03 := Ext.trans s1.ext (Ext.trans s2.ext s3.ext)
    have s4 := wShr_step (inp := inp) (ρ := ρ) (n := r) s3.ok (Nat.lt_of_lt_of_le hhi e03.le)
    have s5 := wShl_step (inp := inp) (ρ := ρ) (n := 32 - r) s4.ok (Nat.lt_of_lt_of_le hlo (Ext.trans e03 s4.ext).le)
    have s6 := wXor_step (inp := inp) (ρ := ρ) s5.ok (Nat.lt_of_lt_of_le s4.lt s5.ext.le) s5.lt
    have e36 := Ext.trans s4.ext (Ext.trans s5.ext s6.ext)
    refine ⟨Ext.trans e03 e36, s6.ok, Nat.lt_of_lt_of_le s3.lt e36.le, s6.lt, ?_, ?_⟩
    · rw [den_ext s3.ok.wf e36 s3.lt, s3.den, den_ext s1.ok.wf s2.ext s1.lt, s1.den, s2.den,
          den_ext ok.wf s1.ext hhi, shr_or_shl_eq_xor dlo_lt hr2]
    · rw [s6.den, den_ext s4.ok.wf s5.ext s4.lt, s4.den, s5.den,
          den_ext ok.wf e03 hhi, den_ext ok.wf (Ext.trans e03 s4.ext) hlo,
          shr_or_shl_eq_xor dhi_lt hr2]

private theorem wXar64Pair_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab}
    {a0 a1 b0 b1 k : Nat}
    (ok : TableOk nv t.list) (hinp : ∀ j o, inp j o < W32)
    (ha0 : a0 < t.list.length) (ha1 : a1 < t.list.length)
    (hb0 : b0 < t.list.length) (hb1 : b1 < t.list.length) :
    let res := wXar64Pair a0 a1 b0 b1 k t
    let want := xar64Pair (den inp ρ t.list a0) (den inp ρ t.list a1) (den inp ρ t.list b0) (den inp ρ t.list b1) k
    Ext t.list res.2.list ∧ TableOk nv res.2.list ∧
    res.1.1 < res.2.list.length ∧ res.1.2 < res.2.list.length ∧
    den inp ρ res.2.list res.1.1 = want.1 ∧ den inp ρ res.2.list res.1.2 = want.2 := by
  unfold wXar64Pair xar64Pair
  dsimp only
  have sl := wXor_step (inp := inp) (ρ := ρ) ok ha0 hb0
  have sh := wXor_step (inp := inp) (ρ := ρ) sl.ok (Nat.lt_of_lt_of_le ha1 sl.ext.le) (Nat.lt_of_lt_of_le hb1 sl.ext.le)
  have e02 : Ext t.list (wXor a1 b1 (wXor a0 b0 t).2).2.list := Ext.trans sl.ext sh.ext
  have hl_lt : (wXor a0 b0 t).1 < (wXor a1 b1 (wXor a0 b0 t).2).2.list.length := Nat.lt_of_lt_of_le sl.lt sh.ext.le
  have hl_den : den inp ρ (wXor a1 b1 (wXor a0 b0 t).2).2.list (wXor a0 b0 t).1 =
      den inp ρ t.list a0 ^^^ den inp ρ t.list b0 := by
    rw [den_ext sl.ok.wf sh.ext sl.lt, sl.den]
  have hh_den : den inp ρ (wXor a1 b1 (wXor a0 b0 t).2).2.list (wXor a1 b1 (wXor a0 b0 t).2).1 =
      den inp ρ t.list a1 ^^^ den inp ρ t.list b1 := by
    rw [sh.den, den_ext ok.wf sl.ext ha1, den_ext ok.wf sl.ext hb1]
  by_cases hs0 : k % 64 = 0
  · simp only [hs0, beq_self_eq_true, ↓reduceIte]
    exact ⟨e02, sh.ok, hl_lt, sh.lt, hl_den, hh_den⟩
  · simp only [hs0, beq_iff_eq, ↓reduceIte]
    by_cases hs32 : k % 64 = 32
    · simp only [hs32, ↓reduceIte]
      exact ⟨e02, sh.ok, sh.lt, hl_lt, hh_den, hl_den⟩
    · simp only [hs32, ↓reduceIte]
      by_cases hslt : k % 64 < 32
      · simp only [hslt, ↓reduceIte]
        obtain ⟨er, okr, l0, l1, d0, d1⟩ := wXar64Rot_step (inp := inp) (ρ := ρ) (r := k % 64) sh.ok hinp hl_lt sh.lt (by omega) hslt
        rw [hl_den, hh_den] at d0 d1
        exact ⟨Ext.trans e02 er, okr, l0, l1, d0, d1⟩
      · simp only [hslt, ↓reduceIte]
        have hm64 : k % 64 < 64 := Nat.mod_lt _ (by decide)
        obtain ⟨er, okr, l0, l1, d0, d1⟩ := wXar64Rot_step (inp := inp) (ρ := ρ) (r := k % 64 - 32) sh.ok hinp sh.lt hl_lt (by omega) (by omega)
        rw [hl_den, hh_den] at d0 d1
        exact ⟨Ext.trans e02 er, okr, l0, l1, d0, d1⟩

private theorem wXar64_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab}
    {x y : List Nat} {k : Nat}
    (ok : TableOk nv t.list) (hinp : ∀ j o, inp j o < W32)
    (hx : ∀ i ∈ x, i < t.list.length) (hy : ∀ i ∈ y, i < t.list.length)
    (lx : x.length = 4) (ly : y.length = 4) :
    let res := wXar64 x y k t
    let want := xar64 (x.map (den inp ρ t.list)) (y.map (den inp ρ t.list)) k
    Ext t.list res.2.list ∧ TableOk nv res.2.list ∧
    (∀ i ∈ res.1, i < res.2.list.length) ∧
    ∀ j, j < 4 → want.getD j 0 = den inp ρ res.2.list (res.1.getD j 0) := by
  unfold wXar64 xar64
  dsimp only
  have hx0 : x.getD 0 0 < t.list.length := hx _ (getD4_mem lx (by omega))
  have hx1 : x.getD 1 0 < t.list.length := hx _ (getD4_mem lx (by omega))
  have hx2 : x.getD 2 0 < t.list.length := hx _ (getD4_mem lx (by omega))
  have hx3 : x.getD 3 0 < t.list.length := hx _ (getD4_mem lx (by omega))
  have hy0 : y.getD 0 0 < t.list.length := hy _ (getD4_mem ly (by omega))
  have hy1 : y.getD 1 0 < t.list.length := hy _ (getD4_mem ly (by omega))
  have hy2 : y.getD 2 0 < t.list.length := hy _ (getD4_mem ly (by omega))
  have hy3 : y.getD 3 0 < t.list.length := hy _ (getD4_mem ly (by omega))
  obtain ⟨e1, ok1, lt0, lt1, d0, d1⟩ := wXar64Pair_step (inp := inp) (ρ := ρ) (k := k) ok hinp hx0 hx1 hy0 hy1
  obtain ⟨e2, ok2, lt2, lt3, d2, d3⟩ := wXar64Pair_step (inp := inp) (ρ := ρ) (k := k) ok1 hinp
    (Nat.lt_of_lt_of_le hx2 e1.le) (Nat.lt_of_lt_of_le hx3 e1.le)
    (Nat.lt_of_lt_of_le hy2 e1.le) (Nat.lt_of_lt_of_le hy3 e1.le)
  have hxm : ∀ j, j < 4 → (x.map (den inp ρ t.list)).getD j 0 = den inp ρ t.list (x.getD j 0) := by
    intro j hj; simp [List.getD, show j < x.length by omega]
  have hym : ∀ j, j < 4 → (y.map (den inp ρ t.list)).getD j 0 = den inp ρ t.list (y.getD j 0) := by
    intro j hj; simp [List.getD, show j < y.length by omega]
  refine ⟨Ext.trans e1 e2, ok2, ?_, ?_⟩
  · intro i mi
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mi
    rcases mi with rfl | rfl | rfl | rfl
    · exact Nat.lt_of_lt_of_le lt0 e2.le
    · exact Nat.lt_of_lt_of_le lt1 e2.le
    · exact lt2
    · exact lt3
  · intro j hj
    rcases lt4 hj with rfl | rfl | rfl | rfl
    · have g0 : ∀ a b c d : Nat, [a, b, c, d].getD 0 0 = a := fun _ _ _ _ => rfl
      rw [g0, g0, hxm 0 (by omega), hxm 1 (by omega), hym 0 (by omega), hym 1 (by omega),
          den_ext ok1.wf e2 lt0, d0]
    · have g1 : ∀ a b c d : Nat, [a, b, c, d].getD 1 0 = b := fun _ _ _ _ => rfl
      rw [g1, g1, hxm 0 (by omega), hxm 1 (by omega), hym 0 (by omega), hym 1 (by omega),
          den_ext ok1.wf e2 lt1, d1]
    · have g2 : ∀ a b c d : Nat, [a, b, c, d].getD 2 0 = c := fun _ _ _ _ => rfl
      rw [g2, g2, hxm 2 (by omega), hxm 3 (by omega), hym 2 (by omega), hym 3 (by omega),
          d2, den_ext ok.wf e1 hx2, den_ext ok.wf e1 hx3, den_ext ok.wf e1 hy2, den_ext ok.wf e1 hy3]
    · have g3 : ∀ a b c d : Nat, [a, b, c, d].getD 3 0 = d := fun _ _ _ _ => rfl
      rw [g3, g3, hxm 2 (by omega), hxm 3 (by omega), hym 2 (by omega), hym 3 (by omega),
          d3, den_ext ok.wf e1 hx2, den_ext ok.wf e1 hx3, den_ext ok.wf e1 hy2, den_ext ok.wf e1 hy3]

/-- `pick4`, `blend4`, `blend_halves`, `xar64`: what the verifier takes the four words to be, the machine sets. -/
theorem symMoved_sound {ctx : Ctx} {s0 : State} (bind : Bind) {s s1 : Sym} {f : String} {args : List Expr} {l : List Nat}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symMoved bind s f args items = .ok ((l, s1), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s1 st ∧ ∃ lanes, lanesOf (ctx.contract.perm ctx.pieces s0) bind st (.call f args) = some lanes ∧
      (∀ i ∈ l, i < s1.terms.length) ∧ ∀ k, k < 4 → lanes.getD k 0 = den (inpOf ctx s0) ρ' s1.terms (l.getD k 0) := by
  unfold symMoved at h
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨i, _ | ⟨e4, more⟩⟩⟩⟩
  · exact (refuse_ok h).elim
  · exact (refuse_ok h).elim
  · exact (refuse_ok h).elim
  · cases hx : symVec bind s a <;> cases hy : symVec bind s b <;> cases hi : symNumber bind i <;>
      simp only [hx, hy, hi] at h
    all_goals try exact (refuse_ok h).elim
    rename_i x y iv
    obtain ⟨rx, lenx, ltx, hvx, hdx⟩ := symVec_sound H wf hx
    obtain ⟨ry, leny, lty, hvy, hdy⟩ := symVec_sound H wf hy
    obtain ⟨i0, i_lt, vi, _⟩ := symNumber_sound (perm := ctx.contract.perm ctx.pieces s0) (st := st) hi
    have m4 : ∀ j, j % 4 < 4 := fun j => Nat.mod_lt _ (by decide)
    split at h
    next hp =>
      have fe : f = "pick4" := by simpa using hp
      subst fe
      obtain ⟨rfl, rfl⟩ := pure_pair h
      refine ⟨ρ, Carried.here H wf,
        [[st.vec rx 0, st.vec rx 1, st.vec rx 2, st.vec rx 3].getD (iv.toNat % 4) 0,
         [st.vec rx 0, st.vec rx 1, st.vec rx 2, st.vec rx 3].getD (iv.toNat / 4 % 4) 0,
         [st.vec ry 0, st.vec ry 1, st.vec ry 2, st.vec ry 3].getD (iv.toNat / 16 % 4) 0,
         [st.vec ry 0, st.vec ry 1, st.vec ry 2, st.vec ry 3].getD (iv.toNat / 64 % 4) 0], ?_, ?_, ?_⟩
      · simp [lanesOf, hvx, hvy, vi]
      · intro j mj
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at mj
        rcases mj with rfl | rfl | rfl | rfl
        · exact ltx _ (getD4_mem lenx (m4 _))
        · exact ltx _ (getD4_mem lenx (m4 _))
        · exact lty _ (getD4_mem leny (m4 _))
        · exact lty _ (getD4_mem leny (m4 _))
      · intro k hk
        rcases lt4 hk with rfl | rfl | rfl | rfl
        · show [st.vec rx 0, st.vec rx 1, st.vec rx 2, st.vec rx 3].getD (iv.toNat % 4) 0 = _
          rw [vec4_getD (f := st.vec rx) (m4 _)]; exact hdx _ (m4 _)
        · show [st.vec rx 0, st.vec rx 1, st.vec rx 2, st.vec rx 3].getD (iv.toNat / 4 % 4) 0 = _
          rw [vec4_getD (f := st.vec rx) (m4 _)]; exact hdx _ (m4 _)
        · show [st.vec ry 0, st.vec ry 1, st.vec ry 2, st.vec ry 3].getD (iv.toNat / 16 % 4) 0 = _
          rw [vec4_getD (f := st.vec ry) (m4 _)]; exact hdy _ (m4 _)
        · show [st.vec ry 0, st.vec ry 1, st.vec ry 2, st.vec ry 3].getD (iv.toNat / 64 % 4) 0 = _
          rw [vec4_getD (f := st.vec ry) (m4 _)]; exact hdy _ (m4 _)
    next hp =>
      split at h
      next hb =>
        have fe : f = "blend4" := by simpa using hb
        subst fe
        obtain ⟨rfl, rfl⟩ := pure_pair h
        refine ⟨ρ, Carried.here H wf,
          (List.range 4).map (fun k => if iv.toNat / 2 ^ k % 2 = 1 then [st.vec ry 0, st.vec ry 1, st.vec ry 2, st.vec ry 3].getD k 0
            else [st.vec rx 0, st.vec rx 1, st.vec rx 2, st.vec rx 3].getD k 0), ?_, ?_, ?_⟩
        · simp [lanesOf, hvx, hvy, vi]
        · intro j mj
          obtain ⟨k, mk, rfl⟩ := List.mem_map.mp mj
          have hk : k < 4 := List.mem_range.mp mk
          split
          · exact lty _ (getD4_mem leny hk)
          · exact ltx _ (getD4_mem lenx hk)
        · intro k hk
          rcases lt4 hk with rfl | rfl | rfl | rfl
          · show (if _ then _ else _) = den _ _ _ (if _ then _ else _)
            split
            · exact hdy 0 (by omega)
            · exact hdx 0 (by omega)
          · show (if _ then _ else _) = den _ _ _ (if _ then _ else _)
            split
            · exact hdy 1 (by omega)
            · exact hdx 1 (by omega)
          · show (if _ then _ else _) = den _ _ _ (if _ then _ else _)
            split
            · exact hdy 2 (by omega)
            · exact hdx 2 (by omega)
          · show (if _ then _ else _) = den _ _ _ (if _ then _ else _)
            split
            · exact hdy 3 (by omega)
            · exact hdx 3 (by omega)
      next hb =>
        split at h
        next hh =>
          -- each word wholly from the one register or the other
          have fe : f = "blend_halves" := by simpa using hh
          subst fe
          split at h
          next hall =>
            have dl : ∀ i, den (inpOf ctx s0) ρ s.terms i < W32 := fun i => den_lt wf.words.table (inpOf_lt ctx s0) wf.words.rotrs i
            have vx : ∀ k, k < 4 → st.vec rx k < W32 := fun k hk => by rw [hdx k hk]; exact dl _
            have vy : ∀ k, k < 4 → st.vec ry k < W32 := fun k hk => by rw [hdy k hk]; exact dl _
            obtain ⟨rfl, rfl⟩ := pure_pair h
            refine ⟨ρ, Carried.here H wf,
              (List.range 4).map (fun k => if iv.toNat / 4 ^ k % 4 = 3 then [st.vec ry 0, st.vec ry 1, st.vec ry 2, st.vec ry 3].getD k 0
                else [st.vec rx 0, st.vec rx 1, st.vec rx 2, st.vec rx 3].getD k 0), ?_, ?_, ?_⟩
            · rw [← blend_words (vx 0 (by omega)) (vx 1 (by omega)) (vx 2 (by omega)) (vx 3 (by omega))
                (vy 0 (by omega)) (vy 1 (by omega)) (vy 2 (by omega)) (vy 3 (by omega)) hall]
              simp [lanesOf, hvx, hvy, vi]
            · intro j mj
              obtain ⟨k, mk, rfl⟩ := List.mem_map.mp mj
              have hk : k < 4 := List.mem_range.mp mk
              split
              · exact lty _ (getD4_mem leny hk)
              · exact ltx _ (getD4_mem lenx hk)
            · intro k hk
              rcases lt4 hk with rfl | rfl | rfl | rfl
              · show (if _ then _ else _) = den _ _ _ (if _ then _ else _)
                split
                · exact hdy 0 (by omega)
                · exact hdx 0 (by omega)
              · show (if _ then _ else _) = den _ _ _ (if _ then _ else _)
                split
                · exact hdy 1 (by omega)
                · exact hdx 1 (by omega)
              · show (if _ then _ else _) = den _ _ _ (if _ then _ else _)
                split
                · exact hdy 2 (by omega)
                · exact hdx 2 (by omega)
              · show (if _ then _ else _) = den _ _ _ (if _ then _ else _)
                split
                · exact hdy 3 (by omega)
                · exact hdx 3 (by omega)
          next => exact (refuse_ok h).elim
        next hh =>
          split at h
          next hxar =>
            have fe : f = "xar64" := by simpa using hxar
            subst fe
            obtain ⟨rfl, rfl⟩ := pure_pair h
            obtain ⟨e, ok, lt, dn⟩ := wXar64_step (inp := inpOf ctx s0) (ρ := ρ) (k := iv.toNat) wf.words.ok (inpOf_lt ctx s0) ltx lty lenx leny
            have hxmap : x.map (den (inpOf ctx s0) ρ s.terms) = [st.vec rx 0, st.vec rx 1, st.vec rx 2, st.vec rx 3] := by
              rcases x with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at lenx
              simp only [List.map_cons, List.map_nil]
              rw [hdx 0 (by omega), hdx 1 (by omega), hdx 2 (by omega), hdx 3 (by omega)]; rfl
            have hymap : y.map (den (inpOf ctx s0) ρ s.terms) = [st.vec ry 0, st.vec ry 1, st.vec ry 2, st.vec ry 3] := by
              rcases y with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩⟩ <;> simp at leny
              simp only [List.map_cons, List.map_nil]
              rw [hdy 0 (by omega), hdy 1 (by omega), hdy 2 (by omega), hdy 3 (by omega)]; rfl
            refine ⟨ρ, Carried.terms H wf e ok,
              xar64 [st.vec rx 0, st.vec rx 1, st.vec rx 2, st.vec rx 3]
                    [st.vec ry 0, st.vec ry 1, st.vec ry 2, st.vec ry 3] iv.toNat, ?_, lt, ?_⟩
            · simp [lanesOf, hvx, hvy, vi]
            · rw [← hxmap, ← hymap]; exact dn
          next => exact (refuse_ok h).elim
  · exact (refuse_ok h).elim

/-- Soundness of symbolic SHA-256 combinators (`sha256msg1/2`, `sha256su1`, `sha256rnds2`, `sha256h/h2`). -/
theorem wSha256Ch_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {e f g : Nat}
    (ok : TableOk nv t.list) (he : e < t.list.length) (hf : f < t.list.length) (hg : g < t.list.length) :
    Step inp ρ nv t.list (wSha256Ch e f g t).2.list (wSha256Ch e f g t).1
      (sha256Ch (den inp ρ t.list e) (den inp ρ t.list f) (den inp ρ t.list g)) := by
  unfold wSha256Ch sha256Ch
  have s1 := wXor_step (inp := inp) (ρ := ρ) ok hf hg
  have s2 := wAnd_step (inp := inp) (ρ := ρ) s1.ok (Nat.lt_of_lt_of_le he s1.ext.le) s1.lt
  have e12 := s1.ext.trans s2.ext
  have s3 := wXor_step (inp := inp) (ρ := ρ) s2.ok (Nat.lt_of_lt_of_le hg e12.le) s2.lt
  refine ⟨e12.trans s3.ext, s3.ok, s3.lt, ?_⟩
  rw [s3.den, den_ext ok.wf e12 hg, s2.den, den_ext ok.wf s1.ext he, s1.den]

theorem wSha256Maj_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {a b c : Nat}
    (ok : TableOk nv t.list) (ha : a < t.list.length) (hb : b < t.list.length) (hc : c < t.list.length) :
    Step inp ρ nv t.list (wSha256Maj a b c t).2.list (wSha256Maj a b c t).1
      (sha256Maj (den inp ρ t.list a) (den inp ρ t.list b) (den inp ρ t.list c)) := by
  unfold wSha256Maj sha256Maj
  have s1 := wAnd_step (inp := inp) (ρ := ρ) ok ha hb
  have s2 := wXor_step (inp := inp) (ρ := ρ) s1.ok (Nat.lt_of_lt_of_le ha s1.ext.le) (Nat.lt_of_lt_of_le hb s1.ext.le)
  have e12 := s1.ext.trans s2.ext
  have s3 := wAnd_step (inp := inp) (ρ := ρ) s2.ok s2.lt (Nat.lt_of_lt_of_le hc e12.le)
  have e23 := s2.ext.trans s3.ext
  have e13 := s1.ext.trans e23
  have s4 := wXor_step (inp := inp) (ρ := ρ) s3.ok (Nat.lt_of_lt_of_le s1.lt e23.le) s3.lt
  refine ⟨e13.trans s4.ext, s4.ok, s4.lt, ?_⟩
  rw [s4.den, den_ext s1.ok.wf e23 s1.lt, s1.den, s3.den, s2.den,
      den_ext ok.wf s1.ext ha, den_ext ok.wf s1.ext hb, den_ext ok.wf e12 hc]

theorem wSha256S0_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {a : Nat}
    (ok : TableOk nv t.list) (ha : a < t.list.length) :
    Step inp ρ nv t.list (wSha256S0 a t).2.list (wSha256S0 a t).1 (sha256S0 (den inp ρ t.list a)) := by
  unfold wSha256S0 sha256S0
  have s1 := wRotr_step (inp := inp) (ρ := ρ) (n := 2) ok ha (by decide)
  have s2 := wRotr_step (inp := inp) (ρ := ρ) (n := 13) s1.ok (Nat.lt_of_lt_of_le ha s1.ext.le) (by decide)
  have e12 := s1.ext.trans s2.ext
  have s3 := wRotr_step (inp := inp) (ρ := ρ) (n := 22) s2.ok (Nat.lt_of_lt_of_le ha e12.le) (by decide)
  have e23 := s2.ext.trans s3.ext
  have e13 := s1.ext.trans e23
  have s4 := wXor_step (inp := inp) (ρ := ρ) s3.ok (Nat.lt_of_lt_of_le s1.lt e23.le) (Nat.lt_of_lt_of_le s2.lt s3.ext.le)
  have s5 := wXor_step (inp := inp) (ρ := ρ) s4.ok s4.lt (Nat.lt_of_lt_of_le s3.lt s4.ext.le)
  refine ⟨(e13.trans s4.ext).trans s5.ext, s5.ok, s5.lt, ?_⟩
  rw [s5.den, s4.den, den_ext s1.ok.wf e23 s1.lt, s1.den, den_ext s2.ok.wf s3.ext s2.lt, s2.den,
      den_ext ok.wf s1.ext ha, den_ext s3.ok.wf s4.ext s3.lt, s3.den, den_ext ok.wf e12 ha]

theorem wSha256S1_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {e : Nat}
    (ok : TableOk nv t.list) (he : e < t.list.length) :
    Step inp ρ nv t.list (wSha256S1 e t).2.list (wSha256S1 e t).1 (sha256S1 (den inp ρ t.list e)) := by
  unfold wSha256S1 sha256S1
  have s1 := wRotr_step (inp := inp) (ρ := ρ) (n := 6) ok he (by decide)
  have s2 := wRotr_step (inp := inp) (ρ := ρ) (n := 11) s1.ok (Nat.lt_of_lt_of_le he s1.ext.le) (by decide)
  have e12 := s1.ext.trans s2.ext
  have s3 := wRotr_step (inp := inp) (ρ := ρ) (n := 25) s2.ok (Nat.lt_of_lt_of_le he e12.le) (by decide)
  have e23 := s2.ext.trans s3.ext
  have e13 := s1.ext.trans e23
  have s4 := wXor_step (inp := inp) (ρ := ρ) s3.ok (Nat.lt_of_lt_of_le s1.lt e23.le) (Nat.lt_of_lt_of_le s2.lt s3.ext.le)
  have s5 := wXor_step (inp := inp) (ρ := ρ) s4.ok s4.lt (Nat.lt_of_lt_of_le s3.lt s4.ext.le)
  refine ⟨(e13.trans s4.ext).trans s5.ext, s5.ok, s5.lt, ?_⟩
  rw [s5.den, s4.den, den_ext s1.ok.wf e23 s1.lt, s1.den, den_ext s2.ok.wf s3.ext s2.lt, s2.den,
      den_ext ok.wf s1.ext he, den_ext s3.ok.wf s4.ext s3.lt, s3.den, den_ext ok.wf e12 he]

theorem wSha256s0_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {x : Nat}
    (ok : TableOk nv t.list) (hx : x < t.list.length) :
    Step inp ρ nv t.list (wSha256s0 x t).2.list (wSha256s0 x t).1 (sha256s0 (den inp ρ t.list x)) := by
  unfold wSha256s0 sha256s0
  have s1 := wRotr_step (inp := inp) (ρ := ρ) (n := 7) ok hx (by decide)
  have s2 := wRotr_step (inp := inp) (ρ := ρ) (n := 18) s1.ok (Nat.lt_of_lt_of_le hx s1.ext.le) (by decide)
  have e12 := s1.ext.trans s2.ext
  have s3 := wShr_step (inp := inp) (ρ := ρ) (n := 3) s2.ok (Nat.lt_of_lt_of_le hx e12.le)
  have e23 := s2.ext.trans s3.ext
  have e13 := s1.ext.trans e23
  have s4 := wXor_step (inp := inp) (ρ := ρ) s3.ok (Nat.lt_of_lt_of_le s1.lt e23.le) (Nat.lt_of_lt_of_le s2.lt s3.ext.le)
  have s5 := wXor_step (inp := inp) (ρ := ρ) s4.ok s4.lt (Nat.lt_of_lt_of_le s3.lt s4.ext.le)
  refine ⟨(e13.trans s4.ext).trans s5.ext, s5.ok, s5.lt, ?_⟩
  rw [s5.den, s4.den, den_ext s1.ok.wf e23 s1.lt, s1.den, den_ext s2.ok.wf s3.ext s2.lt, s2.den,
      den_ext ok.wf s1.ext hx, den_ext s3.ok.wf s4.ext s3.lt, s3.den, den_ext ok.wf e12 hx]

theorem wSha256s1_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {x : Nat}
    (ok : TableOk nv t.list) (hx : x < t.list.length) :
    Step inp ρ nv t.list (wSha256s1 x t).2.list (wSha256s1 x t).1 (sha256s1 (den inp ρ t.list x)) := by
  unfold wSha256s1 sha256s1
  have s1 := wRotr_step (inp := inp) (ρ := ρ) (n := 17) ok hx (by decide)
  have s2 := wRotr_step (inp := inp) (ρ := ρ) (n := 19) s1.ok (Nat.lt_of_lt_of_le hx s1.ext.le) (by decide)
  have e12 := s1.ext.trans s2.ext
  have s3 := wShr_step (inp := inp) (ρ := ρ) (n := 10) s2.ok (Nat.lt_of_lt_of_le hx e12.le)
  have e23 := s2.ext.trans s3.ext
  have e13 := s1.ext.trans e23
  have s4 := wXor_step (inp := inp) (ρ := ρ) s3.ok (Nat.lt_of_lt_of_le s1.lt e23.le) (Nat.lt_of_lt_of_le s2.lt s3.ext.le)
  have s5 := wXor_step (inp := inp) (ρ := ρ) s4.ok s4.lt (Nat.lt_of_lt_of_le s3.lt s4.ext.le)
  refine ⟨(e13.trans s4.ext).trans s5.ext, s5.ok, s5.lt, ?_⟩
  rw [s5.den, s4.den, den_ext s1.ok.wf e23 s1.lt, s1.den, den_ext s2.ok.wf s3.ext s2.lt, s2.den,
      den_ext ok.wf s1.ext hx, den_ext s3.ok.wf s4.ext s3.lt, s3.den, den_ext ok.wf e12 hx]

structure RoundStep (inp : Nat → Nat → Nat) (ρ : Nat → Int) (nv : Nat) (T T' : List Node)
    (ids : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)
    (vals : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Prop where
  ext : Ext T T'
  ok : TableOk nv T'
  la : ids.1 < T'.length
  lb : ids.2.1 < T'.length
  lc : ids.2.2.1 < T'.length
  ld : ids.2.2.2.1 < T'.length
  le_ : ids.2.2.2.2.1 < T'.length
  lf : ids.2.2.2.2.2.1 < T'.length
  lg : ids.2.2.2.2.2.2.1 < T'.length
  lh : ids.2.2.2.2.2.2.2 < T'.length
  da : den inp ρ T' ids.1 = vals.1
  db : den inp ρ T' ids.2.1 = vals.2.1
  dc : den inp ρ T' ids.2.2.1 = vals.2.2.1
  dd : den inp ρ T' ids.2.2.2.1 = vals.2.2.2.1
  de : den inp ρ T' ids.2.2.2.2.1 = vals.2.2.2.2.1
  df : den inp ρ T' ids.2.2.2.2.2.1 = vals.2.2.2.2.2.1
  dg : den inp ρ T' ids.2.2.2.2.2.2.1 = vals.2.2.2.2.2.2.1
  dh : den inp ρ T' ids.2.2.2.2.2.2.2 = vals.2.2.2.2.2.2.2

theorem wSha256Round_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab}
    (hinp : ∀ j k, inp j k < W32)
    {a b c d e f g h wk : Nat} (ok : TableOk nv t.list)
    (ha : a < t.list.length) (hb : b < t.list.length) (hc : c < t.list.length) (hd : d < t.list.length)
    (he : e < t.list.length) (hf : f < t.list.length) (hg : g < t.list.length) (hh : h < t.list.length)
    (hwk : wk < t.list.length) :
    RoundStep inp ρ nv t.list (wSha256Round a b c d e f g h wk t).2.list
      (wSha256Round a b c d e f g h wk t).1
      (sha256Round (den inp ρ t.list a) (den inp ρ t.list b) (den inp ρ t.list c) (den inp ρ t.list d)
                   (den inp ρ t.list e) (den inp ρ t.list f) (den inp ρ t.list g) (den inp ρ t.list h)
                   (den inp ρ t.list wk)) := by
  unfold wSha256Round sha256Round
  have st1 := wSha256S1_step (inp := inp) (ρ := ρ) ok he
  have st2 := wSha256Ch_step (inp := inp) (ρ := ρ) st1.ok
    (Nat.lt_of_lt_of_le he st1.ext.le) (Nat.lt_of_lt_of_le hf st1.ext.le) (Nat.lt_of_lt_of_le hg st1.ext.le)
  have e12 := st1.ext.trans st2.ext
  have st3 := wAdd_step (ρ := ρ) hinp st2.ok
    (Nat.lt_of_lt_of_le hh e12.le) (Nat.lt_of_lt_of_le st1.lt st2.ext.le)
  have e13 := e12.trans st3.ext
  have st4 := wAdd_step (ρ := ρ) hinp st3.ok st3.lt (Nat.lt_of_lt_of_le st2.lt st3.ext.le)
  have e14 := e13.trans st4.ext
  have st5 := wAdd_step (ρ := ρ) hinp st4.ok st4.lt (Nat.lt_of_lt_of_le hwk e14.le)
  have e15 := e14.trans st5.ext
  have st6 := wSha256S0_step (inp := inp) (ρ := ρ) st5.ok (Nat.lt_of_lt_of_le ha e15.le)
  have e16 := e15.trans st6.ext
  have st7 := wSha256Maj_step (inp := inp) (ρ := ρ) st6.ok
    (Nat.lt_of_lt_of_le ha e16.le) (Nat.lt_of_lt_of_le hb e16.le) (Nat.lt_of_lt_of_le hc e16.le)
  have e17 := e16.trans st7.ext
  have st8 := wAdd_step (ρ := ρ) hinp st7.ok (Nat.lt_of_lt_of_le st6.lt st7.ext.le) st7.lt
  have e58 := (st6.ext.trans st7.ext).trans st8.ext
  have e18 := e17.trans st8.ext
  have st9 := wAdd_step (ρ := ρ) hinp st8.ok (Nat.lt_of_lt_of_le st5.lt e58.le) st8.lt
  have e59 := e58.trans st9.ext
  have e19 := e18.trans st9.ext
  have st10 := wAdd_step (ρ := ρ) hinp st9.ok (Nat.lt_of_lt_of_le hd e19.le) (Nat.lt_of_lt_of_le st5.lt e59.le)
  have e110 := e19.trans st10.ext
  exact ⟨e110, st10.ok,
    Nat.lt_of_lt_of_le st9.lt st10.ext.le,
    Nat.lt_of_lt_of_le ha e110.le, Nat.lt_of_lt_of_le hb e110.le, Nat.lt_of_lt_of_le hc e110.le,
    st10.lt,
    Nat.lt_of_lt_of_le he e110.le, Nat.lt_of_lt_of_le hf e110.le, Nat.lt_of_lt_of_le hg e110.le,
    by
      dsimp only
      rw [den_ext st9.ok.wf st10.ext st9.lt, st9.den, den_ext st5.ok.wf e58 st5.lt,
          st5.den, st4.den, st3.den, den_ext ok.wf e12 hh, den_ext st1.ok.wf st2.ext st1.lt, st1.den,
          den_ext st2.ok.wf st3.ext st2.lt, st2.den,
          den_ext ok.wf st1.ext he, den_ext ok.wf st1.ext hf, den_ext ok.wf st1.ext hg,
          den_ext ok.wf e14 hwk,
          st8.den, den_ext st6.ok.wf st7.ext st6.lt, st6.den, den_ext ok.wf e15 ha,
          st7.den, den_ext ok.wf e16 ha, den_ext ok.wf e16 hb, den_ext ok.wf e16 hc],
    den_ext ok.wf e110 ha, den_ext ok.wf e110 hb, den_ext ok.wf e110 hc,
    by
      dsimp only
      rw [st10.den, den_ext ok.wf e19 hd, den_ext st5.ok.wf e59 st5.lt,
          st5.den, st4.den, st3.den, den_ext ok.wf e12 hh, den_ext st1.ok.wf st2.ext st1.lt, st1.den,
          den_ext st2.ok.wf st3.ext st2.lt, st2.den,
          den_ext ok.wf st1.ext he, den_ext ok.wf st1.ext hf, den_ext ok.wf st1.ext hg,
          den_ext ok.wf e14 hwk],
    den_ext ok.wf e110 he, den_ext ok.wf e110 hf, den_ext ok.wf e110 hg⟩

theorem list4_lt {l : List Nat} {T : List Node} {a b c d : Nat}
    (hl : l = [a, b, c, d]) (ha : a < T.length) (hb : b < T.length) (hc : c < T.length) (hd : d < T.length) :
    ∀ i ∈ l, i < T.length := by
  subst hl; intro i mi
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at mi
  rcases mi with rfl | rfl | rfl | rfl <;> assumption

theorem vec_lt_getD {l : List Nat} {n : Nat} (hlt : ∀ i ∈ l, i < n) (hlen : l.length = 4) {k : Nat} (hk : k < 4) :
    l.getD k 0 < n := by
  have hk' : k < l.length := by omega
  have heq : l.getD k 0 = l[k] := by simp [List.getD, List.getElem?_eq_getElem hk']
  rw [heq]; exact hlt _ (List.getElem_mem hk')

theorem getD4_0 {α : Type} (a b c d z : α) : [a, b, c, d].getD 0 z = a := rfl
theorem getD4_1 {α : Type} (a b c d z : α) : [a, b, c, d].getD 1 z = b := rfl
theorem getD4_2 {α : Type} (a b c d z : α) : [a, b, c, d].getD 2 z = c := rfl
theorem getD4_3 {α : Type} (a b c d z : α) : [a, b, c, d].getD 3 z = d := rfl
theorem range4_map {α : Type} (f : Nat → α) : (List.range 4).map f = [f 0, f 1, f 2, f 3] := rfl

theorem wSha256s0_step_eq {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t t' : Tab} {a r : Nat}
    (h : wSha256s0 a t = (r, t')) (ok : TableOk nv t.list) (ha : a < t.list.length) :
    Step inp ρ nv t.list t'.list r (sha256s0 (den inp ρ t.list a)) := by
  have s := wSha256s0_step (inp := inp) (ρ := ρ) ok ha; rw [h] at s; exact s

theorem wSha256s1_step_eq {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t t' : Tab} {a r : Nat}
    (h : wSha256s1 a t = (r, t')) (ok : TableOk nv t.list) (ha : a < t.list.length) :
    Step inp ρ nv t.list t'.list r (sha256s1 (den inp ρ t.list a)) := by
  have s := wSha256s1_step (inp := inp) (ρ := ρ) ok ha; rw [h] at s; exact s

theorem wAdd_step_eq {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t t' : Tab} {a b r : Nat}
    (hinp : ∀ j k, inp j k < W32)
    (h : wAdd a b t = (r, t')) (ok : TableOk nv t.list) (ha : a < t.list.length) (hb : b < t.list.length) :
    Step inp ρ nv t.list t'.list r ((den inp ρ t.list a + den inp ρ t.list b) % W32) := by
  have s := wAdd_step (ρ := ρ) hinp ok ha hb; rw [h] at s; exact s

theorem wSha256Round_step_eq {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t t' : Tab}
    (hinp : ∀ j k, inp j k < W32)
    {a b c d e f g h wk a' b' c' d' e' f' g' h' : Nat}
    (hr : wSha256Round a b c d e f g h wk t = ((a', b', c', d', e', f', g', h'), t'))
    (ok : TableOk nv t.list)
    (ha : a < t.list.length) (hb : b < t.list.length) (hc : c < t.list.length) (hd : d < t.list.length)
    (he : e < t.list.length) (hf : f < t.list.length) (hg : g < t.list.length) (hh : h < t.list.length)
    (hwk : wk < t.list.length) :
    RoundStep inp ρ nv t.list t'.list (a', b', c', d', e', f', g', h')
      (sha256Round (den inp ρ t.list a) (den inp ρ t.list b) (den inp ρ t.list c) (den inp ρ t.list d)
                   (den inp ρ t.list e) (den inp ρ t.list f) (den inp ρ t.list g) (den inp ρ t.list h)
                   (den inp ρ t.list wk)) := by
  have st := wSha256Round_step (ρ := ρ) hinp ok ha hb hc hd he hf hg hh hwk
  rw [hr] at st; exact st

private theorem wSha256Msg1_gen {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat}
    (fs : Nat → Tab → Nat × Tab) (cs : Nat → Nat)
    (hfs : ∀ {t : Tab} {a : Nat}, TableOk nv t.list → a < t.list.length →
      Step inp ρ nv t.list (fs a t).2.list (fs a t).1 (cs (den inp ρ t.list a)))
    (fa : Nat → Nat → Tab → Nat × Tab)
    (hfa : ∀ {t : Tab} {a b : Nat}, TableOk nv t.list → a < t.list.length → b < t.list.length →
      Step inp ρ nv t.list (fa a b t).2.list (fa a b t).1 ((den inp ρ t.list a + den inp ρ t.list b) % W32))
    {t : Tab} {x y : List Nat}
    (ok : TableOk nv t.list) (hx : ∀ i ∈ x, i < t.list.length) (hy : ∀ i ∈ y, i < t.list.length)
    (lx : x.length = 4) (ly : y.length = 4) :
    let res :=
      let (s0, t) := fs (x.getD 1 0) t
      let (r0, t) := fa (x.getD 0 0) s0 t
      let (s1, t) := fs (x.getD 2 0) t
      let (r1, t) := fa (x.getD 1 0) s1 t
      let (s2, t) := fs (x.getD 3 0) t
      let (r2, t) := fa (x.getD 2 0) s2 t
      let (s3, t) := fs (y.getD 0 0) t
      let (r3, t) := fa (x.getD 3 0) s3 t
      ([r0, r1, r2, r3], t)
    Ext t.list res.2.list ∧ TableOk nv res.2.list ∧
    (∀ i ∈ res.1, i < res.2.list.length) ∧
    ∀ k, k < 4 → ([(den inp ρ t.list (x.getD 0 0) + cs (den inp ρ t.list (x.getD 1 0))) % W32,
                   (den inp ρ t.list (x.getD 1 0) + cs (den inp ρ t.list (x.getD 2 0))) % W32,
                   (den inp ρ t.list (x.getD 2 0) + cs (den inp ρ t.list (x.getD 3 0))) % W32,
                   (den inp ρ t.list (x.getD 3 0) + cs (den inp ρ t.list (y.getD 0 0))) % W32]).getD k 0 =
                 den inp ρ res.2.list (res.1.getD k 0) := by
  dsimp only
  have x0 := vec_lt_getD hx lx (k := 0) (by decide)
  have x1 := vec_lt_getD hx lx (k := 1) (by decide)
  have x2 := vec_lt_getD hx lx (k := 2) (by decide)
  have x3 := vec_lt_getD hx lx (k := 3) (by decide)
  have y0 := vec_lt_getD hy ly (k := 0) (by decide)
  have s0 := hfs ok x1
  have r0 := hfa s0.ok (Nat.lt_of_lt_of_le x0 s0.ext.le) s0.lt
  have e0 := s0.ext.trans r0.ext
  have s1 := hfs r0.ok (Nat.lt_of_lt_of_le x2 e0.le)
  have r1 := hfa s1.ok (Nat.lt_of_lt_of_le x1 (e0.trans s1.ext).le) s1.lt
  have e1 := s1.ext.trans r1.ext; have e01 := e0.trans e1
  have s2 := hfs r1.ok (Nat.lt_of_lt_of_le x3 e01.le)
  have r2 := hfa s2.ok (Nat.lt_of_lt_of_le x2 (e01.trans s2.ext).le) s2.lt
  have e2 := s2.ext.trans r2.ext; have e02 := e01.trans e2
  have s3 := hfs r2.ok (Nat.lt_of_lt_of_le y0 e02.le)
  have r3 := hfa s3.ok (Nat.lt_of_lt_of_le x3 (e02.trans s3.ext).le) s3.lt
  have e3 := s3.ext.trans r3.ext; have e03 := e02.trans e3
  refine ⟨e03, r3.ok, list4_lt rfl (Nat.lt_of_lt_of_le r0.lt (e1.trans (e2.trans e3)).le)
    (Nat.lt_of_lt_of_le r1.lt (e2.trans e3).le) (Nat.lt_of_lt_of_le r2.lt e3.le) r3.lt, ?_⟩
  intro k hk
  rcases lt4 hk with rfl | rfl | rfl | rfl
  · simp only [getD4_0]
    rw [den_ext r0.ok.wf (e1.trans (e2.trans e3)) r0.lt, r0.den, den_ext ok.wf s0.ext x0, s0.den]
  · simp only [getD4_1]
    rw [den_ext r1.ok.wf (e2.trans e3) r1.lt, r1.den, den_ext ok.wf (e0.trans s1.ext) x1, s1.den, den_ext ok.wf e0 x2]
  · simp only [getD4_2]
    rw [den_ext r2.ok.wf e3 r2.lt, r2.den, den_ext ok.wf (e01.trans s2.ext) x2, s2.den, den_ext ok.wf e01 x3]
  · simp only [getD4_3]
    rw [r3.den, den_ext ok.wf (e02.trans s3.ext) x3, s3.den, den_ext ok.wf e02 y0]

theorem wSha256Msg1_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {x y : List Nat}
    (hinp : ∀ j k, inp j k < W32)
    (ok : TableOk nv t.list) (hx : ∀ i ∈ x, i < t.list.length) (hy : ∀ i ∈ y, i < t.list.length)
    (lx : x.length = 4) (ly : y.length = 4) :
    Ext t.list (wSha256Msg1 x y t).2.list ∧ TableOk nv (wSha256Msg1 x y t).2.list ∧
    (∀ i ∈ (wSha256Msg1 x y t).1, i < (wSha256Msg1 x y t).2.list.length) ∧
    ∀ k, k < 4 → (sha256Msg1 ((List.range 4).map fun j => den inp ρ t.list (x.getD j 0))
                             ((List.range 4).map fun j => den inp ρ t.list (y.getD j 0))).getD k 0 =
                 den inp ρ (wSha256Msg1 x y t).2.list ((wSha256Msg1 x y t).1.getD k 0) := by
  unfold wSha256Msg1 sha256Msg1
  simp only [range4_map, getD4_0, getD4_1, getD4_2, getD4_3]
  exact wSha256Msg1_gen wSha256s0 sha256s0
    (fun ok' ha => wSha256s0_step (inp := inp) (ρ := ρ) ok' ha)
    wAdd (fun ok' ha hb => wAdd_step (ρ := ρ) hinp ok' ha hb)
    ok hx hy lx ly

theorem wSha256Msg2_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {x z : List Nat}
    (hinp : ∀ j k, inp j k < W32)
    (ok : TableOk nv t.list) (hx : ∀ i ∈ x, i < t.list.length) (hz : ∀ i ∈ z, i < t.list.length)
    (lx : x.length = 4) (lz : z.length = 4) :
    Ext t.list (wSha256Msg2 x z t).2.list ∧ TableOk nv (wSha256Msg2 x z t).2.list ∧
    (∀ i ∈ (wSha256Msg2 x z t).1, i < (wSha256Msg2 x z t).2.list.length) ∧
    ∀ k, k < 4 → (sha256Msg2 ((List.range 4).map fun j => den inp ρ t.list (x.getD j 0))
                             ((List.range 4).map fun j => den inp ρ t.list (z.getD j 0))).getD k 0 =
                 den inp ρ (wSha256Msg2 x z t).2.list ((wSha256Msg2 x z t).1.getD k 0) := by
  unfold wSha256Msg2 sha256Msg2
  simp only [range4_map, getD4_0, getD4_1, getD4_2, getD4_3]
  have x0 := vec_lt_getD hx lx (k := 0) (by decide)
  have x1 := vec_lt_getD hx lx (k := 1) (by decide)
  have x2 := vec_lt_getD hx lx (k := 2) (by decide)
  have x3 := vec_lt_getD hx lx (k := 3) (by decide)
  have z2 := vec_lt_getD hz lz (k := 2) (by decide)
  have z3 := vec_lt_getD hz lz (k := 3) (by decide)
  rcases hs0 : wSha256s1 (z.getD 2 0) t with ⟨v0, ts0⟩
  have s0 := wSha256s1_step_eq (inp := inp) (ρ := ρ) hs0 ok z2
  rcases hr0 : wAdd (x.getD 0 0) v0 ts0 with ⟨u0, t0⟩
  have r0 := wAdd_step_eq (ρ := ρ) hinp hr0 s0.ok (Nat.lt_of_lt_of_le x0 s0.ext.le) s0.lt
  have e0 := s0.ext.trans r0.ext
  rcases hs1 : wSha256s1 (z.getD 3 0) t0 with ⟨v1, ts1⟩
  have s1 := wSha256s1_step_eq (inp := inp) (ρ := ρ) hs1 r0.ok (Nat.lt_of_lt_of_le z3 e0.le)
  rcases hr1 : wAdd (x.getD 1 0) v1 ts1 with ⟨u1, t1⟩
  have r1 := wAdd_step_eq (ρ := ρ) hinp hr1 s1.ok (Nat.lt_of_lt_of_le x1 (e0.trans s1.ext).le) s1.lt
  have e1 := s1.ext.trans r1.ext; have e01 := e0.trans e1
  rcases hs2 : wSha256s1 u0 t1 with ⟨v2, ts2⟩
  have s2 := wSha256s1_step_eq (inp := inp) (ρ := ρ) hs2 r1.ok (Nat.lt_of_lt_of_le r0.lt e1.le)
  rcases hr2 : wAdd (x.getD 2 0) v2 ts2 with ⟨u2, t2⟩
  have r2 := wAdd_step_eq (ρ := ρ) hinp hr2 s2.ok (Nat.lt_of_lt_of_le x2 (e01.trans s2.ext).le) s2.lt
  have e2 := s2.ext.trans r2.ext; have e02 := e01.trans e2
  rcases hs3 : wSha256s1 u1 t2 with ⟨v3, ts3⟩
  have s3 := wSha256s1_step_eq (inp := inp) (ρ := ρ) hs3 r2.ok (Nat.lt_of_lt_of_le r1.lt e2.le)
  rcases hr3 : wAdd (x.getD 3 0) v3 ts3 with ⟨u3, t3⟩
  have r3 := wAdd_step_eq (ρ := ρ) hinp hr3 s3.ok (Nat.lt_of_lt_of_le x3 (e02.trans s3.ext).le) s3.lt
  have e3 := s3.ext.trans r3.ext; have e03 := e02.trans e3
  refine ⟨e03, r3.ok, list4_lt rfl (Nat.lt_of_lt_of_le r0.lt (e1.trans (e2.trans e3)).le)
    (Nat.lt_of_lt_of_le r1.lt (e2.trans e3).le) (Nat.lt_of_lt_of_le r2.lt e3.le) r3.lt, ?_⟩
  intro k hk
  rcases lt4 hk with rfl | rfl | rfl | rfl
  · simp only [getD4_0]
    rw [den_ext r0.ok.wf (e1.trans (e2.trans e3)) r0.lt, r0.den, den_ext ok.wf s0.ext x0, s0.den]
  · simp only [getD4_1]
    rw [den_ext r1.ok.wf (e2.trans e3) r1.lt, r1.den, den_ext ok.wf (e0.trans s1.ext) x1, s1.den, den_ext ok.wf e0 z3]
  · simp only [getD4_2]
    rw [den_ext r2.ok.wf e3 r2.lt, r2.den, den_ext ok.wf (e01.trans s2.ext) x2, s2.den, den_ext r0.ok.wf e1 r0.lt, r0.den, den_ext ok.wf s0.ext x0, s0.den]
  · simp only [getD4_3]
    rw [r3.den, den_ext ok.wf (e02.trans s3.ext) x3, s3.den, den_ext r1.ok.wf e2 r1.lt, r1.den, den_ext ok.wf (e0.trans s1.ext) x1, s1.den, den_ext ok.wf e0 z3]

theorem wSha256Su1_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {x y z : List Nat}
    (hinp : ∀ j k, inp j k < W32)
    (ok : TableOk nv t.list)
    (hx : ∀ i ∈ x, i < t.list.length) (hy : ∀ i ∈ y, i < t.list.length) (hz : ∀ i ∈ z, i < t.list.length)
    (lx : x.length = 4) (ly : y.length = 4) (lz : z.length = 4) :
    Ext t.list (wSha256Su1 x y z t).2.list ∧ TableOk nv (wSha256Su1 x y z t).2.list ∧
    (∀ i ∈ (wSha256Su1 x y z t).1, i < (wSha256Su1 x y z t).2.list.length) ∧
    ∀ k, k < 4 → (sha256Su1 ((List.range 4).map fun j => den inp ρ t.list (x.getD j 0))
                            ((List.range 4).map fun j => den inp ρ t.list (y.getD j 0))
                            ((List.range 4).map fun j => den inp ρ t.list (z.getD j 0))).getD k 0 =
                 den inp ρ (wSha256Su1 x y z t).2.list ((wSha256Su1 x y z t).1.getD k 0) := by
  unfold wSha256Su1 sha256Su1
  have x0 := vec_lt_getD hx lx (k := 0) (by decide)
  have x1 := vec_lt_getD hx lx (k := 1) (by decide)
  have x2 := vec_lt_getD hx lx (k := 2) (by decide)
  have x3 := vec_lt_getD hx lx (k := 3) (by decide)
  have y1 := vec_lt_getD hy ly (k := 1) (by decide)
  have y2 := vec_lt_getD hy ly (k := 2) (by decide)
  have y3 := vec_lt_getD hy ly (k := 3) (by decide)
  have z0 := vec_lt_getD hz lz (k := 0) (by decide)
  rcases hp0 : wAdd (x.getD 0 0) (y.getD 1 0) t with ⟨u0, t0⟩; dsimp
  have st0 := wAdd_step_eq (ρ := ρ) hinp hp0 ok x0 y1
  rcases hp1 : wAdd (x.getD 1 0) (y.getD 2 0) t0 with ⟨u1, t1⟩; dsimp
  have st1 := wAdd_step_eq (ρ := ρ) hinp hp1 st0.ok (Nat.lt_of_lt_of_le x1 st0.ext.le) (Nat.lt_of_lt_of_le y2 st0.ext.le)
  have e01 := st0.ext.trans st1.ext
  rcases hp2 : wAdd (x.getD 2 0) (y.getD 3 0) t1 with ⟨u2, t2⟩; dsimp
  have st2 := wAdd_step_eq (ρ := ρ) hinp hp2 st1.ok (Nat.lt_of_lt_of_le x2 e01.le) (Nat.lt_of_lt_of_le y3 e01.le)
  have e02 := e01.trans st2.ext
  rcases hp3 : wAdd (x.getD 3 0) (z.getD 0 0) t2 with ⟨u3, t3⟩; dsimp
  have st3 := wAdd_step_eq (ρ := ρ) hinp hp3 st2.ok (Nat.lt_of_lt_of_le x3 e02.le) (Nat.lt_of_lt_of_le z0 e02.le)
  have e03 := e02.trans st3.ext
  have hts : ∀ i ∈ [u0, u1, u2, u3], i < t3.list.length :=
    list4_lt rfl (Nat.lt_of_lt_of_le st0.lt (st1.ext.trans (st2.ext.trans st3.ext)).le)
      (Nat.lt_of_lt_of_le st1.lt (st2.ext.trans st3.ext).le) (Nat.lt_of_lt_of_le st2.lt st3.ext.le) st3.lt
  have hz' : ∀ i ∈ z, i < t3.list.length := fun i mi => Nat.lt_of_lt_of_le (hz i mi) e03.le
  obtain ⟨em, okm, ltm, dnm⟩ := wSha256Msg2_step (ρ := ρ) hinp st3.ok hts hz' rfl lz
  refine ⟨e03.trans em, okm, ltm, ?_⟩
  intro k hk
  have eqL : ((List.range 4).map fun j => den inp ρ t3.list ([u0, u1, u2, u3].getD j 0)) =
      [(den inp ρ t.list (x.getD 0 0) + den inp ρ t.list (y.getD 1 0)) % W32,
       (den inp ρ t.list (x.getD 1 0) + den inp ρ t.list (y.getD 2 0)) % W32,
       (den inp ρ t.list (x.getD 2 0) + den inp ρ t.list (y.getD 3 0)) % W32,
       (den inp ρ t.list (x.getD 3 0) + den inp ρ t.list (z.getD 0 0)) % W32] := by
    simp only [range4_map, getD4_0, getD4_1, getD4_2, getD4_3]
    rw [den_ext st0.ok.wf (st1.ext.trans (st2.ext.trans st3.ext)) st0.lt, st0.den,
        den_ext st1.ok.wf (st2.ext.trans st3.ext) st1.lt, st1.den, den_ext ok.wf st0.ext x1, den_ext ok.wf st0.ext y2,
        den_ext st2.ok.wf st3.ext st2.lt, st2.den, den_ext ok.wf e01 x2, den_ext ok.wf e01 y3,
        st3.den, den_ext ok.wf e02 x3, den_ext ok.wf e02 z0]
  have eqZ : ((List.range 4).map fun j => den inp ρ t3.list (z.getD j 0)) =
      ((List.range 4).map fun j => den inp ρ t.list (z.getD j 0)) := by
    apply List.map_congr_left; intro j hj
    exact den_ext ok.wf e03 (vec_lt_getD hz lz (List.mem_range.mp hj))
  have d := dnm k hk
  rw [eqL, eqZ] at d
  simpa only [range4_map, getD4_0, getD4_1, getD4_2, getD4_3] using d

theorem wSha256Rnds2_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {x z wk : List Nat}
    (hinp : ∀ j k, inp j k < W32)
    (ok : TableOk nv t.list)
    (hx : ∀ i ∈ x, i < t.list.length) (hz : ∀ i ∈ z, i < t.list.length) (hwk : ∀ i ∈ wk, i < t.list.length)
    (lx : x.length = 4) (lz : z.length = 4) (lwk : wk.length = 4) :
    Ext t.list (wSha256Rnds2 x z wk t).2.list ∧ TableOk nv (wSha256Rnds2 x z wk t).2.list ∧
    (∀ i ∈ (wSha256Rnds2 x z wk t).1, i < (wSha256Rnds2 x z wk t).2.list.length) ∧
    ∀ k, k < 4 → (sha256Rnds2 ((List.range 4).map fun j => den inp ρ t.list (x.getD j 0))
                              ((List.range 4).map fun j => den inp ρ t.list (z.getD j 0))
                              ((List.range 4).map fun j => den inp ρ t.list (wk.getD j 0))).getD k 0 =
                 den inp ρ (wSha256Rnds2 x z wk t).2.list ((wSha256Rnds2 x z wk t).1.getD k 0) := by
  unfold wSha256Rnds2 sha256Rnds2
  simp only [range4_map, getD4_0, getD4_1, getD4_2, getD4_3]
  rcases hr1 : wSha256Round (z.getD 3 0) (z.getD 2 0) (x.getD 3 0) (x.getD 2 0)
      (z.getD 1 0) (z.getD 0 0) (x.getD 1 0) (x.getD 0 0) (wk.getD 0 0) t with ⟨⟨a1, b1, c1, d1, e1, f1, g1, h1⟩, t1⟩
  have r1 := wSha256Round_step_eq (ρ := ρ) hinp hr1 ok
    (vec_lt_getD hz lz (k := 3) (by decide)) (vec_lt_getD hz lz (k := 2) (by decide))
    (vec_lt_getD hx lx (k := 3) (by decide)) (vec_lt_getD hx lx (k := 2) (by decide))
    (vec_lt_getD hz lz (k := 1) (by decide)) (vec_lt_getD hz lz (k := 0) (by decide))
    (vec_lt_getD hx lx (k := 1) (by decide)) (vec_lt_getD hx lx (k := 0) (by decide))
    (vec_lt_getD hwk lwk (k := 0) (by decide))
  rcases hc1 : sha256Round (den inp ρ t.list (z.getD 3 0)) (den inp ρ t.list (z.getD 2 0))
      (den inp ρ t.list (x.getD 3 0)) (den inp ρ t.list (x.getD 2 0))
      (den inp ρ t.list (z.getD 1 0)) (den inp ρ t.list (z.getD 0 0))
      (den inp ρ t.list (x.getD 1 0)) (den inp ρ t.list (x.getD 0 0))
      (den inp ρ t.list (wk.getD 0 0)) with ⟨A1, B1, C1, D1, E1, F1, G1, H1⟩
  rw [hc1] at r1
  rcases hr2 : wSha256Round a1 b1 c1 d1 e1 f1 g1 h1 (wk.getD 1 0) t1 with ⟨⟨a2, b2, c2, d2, e2, f2, g2, h2⟩, t2⟩
  have r2 := wSha256Round_step_eq (ρ := ρ) hinp hr2 r1.ok
    r1.la r1.lb r1.lc r1.ld r1.le_ r1.lf r1.lg r1.lh
    (Nat.lt_of_lt_of_le (vec_lt_getD hwk lwk (k := 1) (by decide)) r1.ext.le)
  have w1 := den_ext (inp := inp) (ρ := ρ) ok.wf r1.ext (vec_lt_getD hwk lwk (k := 1) (by decide))
  rw [r1.da, r1.db, r1.dc, r1.dd, r1.de, r1.df, r1.dg, r1.dh, w1] at r2
  rcases hc2 : sha256Round A1 B1 C1 D1 E1 F1 G1 H1 (den inp ρ t.list (wk.getD 1 0)) with ⟨A2, B2, C2, D2, E2, F2, G2, H2⟩
  rw [hc2] at r2
  refine ⟨r1.ext.trans r2.ext, r2.ok, list4_lt rfl r2.lf r2.le_ r2.lb r2.la, ?_⟩
  intro k hk
  rcases lt4 hk with rfl | rfl | rfl | rfl
  · simp only [getD4_0]; exact r2.df.symm
  · simp only [getD4_1]; exact r2.de.symm
  · simp only [getD4_2]; exact r2.db.symm
  · simp only [getD4_3]; exact r2.da.symm

/-- Both halves of the four-round operation use the same table and the
    same eight words, with the two inputs in opposite argument order. -/
theorem wSha256Halves_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {x y wk : List Nat}
    (hinp : ∀ j k, inp j k < W32) (ok : TableOk nv t.list)
    (hx : ∀ i ∈ x, i < t.list.length) (hy : ∀ i ∈ y, i < t.list.length) (hwk : ∀ i ∈ wk, i < t.list.length)
    (lx : x.length = 4) (ly : y.length = 4) (lwk : wk.length = 4) :
    (Ext t.list (wSha256H x y wk t).2.list ∧ TableOk nv (wSha256H x y wk t).2.list ∧
    (∀ i ∈ (wSha256H x y wk t).1, i < (wSha256H x y wk t).2.list.length) ∧
    ∀ k, k < 4 → (sha256H ((List.range 4).map fun j => den inp ρ t.list (x.getD j 0))
                          ((List.range 4).map fun j => den inp ρ t.list (y.getD j 0))
                          ((List.range 4).map fun j => den inp ρ t.list (wk.getD j 0))).getD k 0 =
                 den inp ρ (wSha256H x y wk t).2.list ((wSha256H x y wk t).1.getD k 0)) ∧
    (Ext t.list (wSha256H2 y x wk t).2.list ∧ TableOk nv (wSha256H2 y x wk t).2.list ∧
    (∀ i ∈ (wSha256H2 y x wk t).1, i < (wSha256H2 y x wk t).2.list.length) ∧
    ∀ k, k < 4 → (sha256H2 ((List.range 4).map fun j => den inp ρ t.list (y.getD j 0))
                           ((List.range 4).map fun j => den inp ρ t.list (x.getD j 0))
                           ((List.range 4).map fun j => den inp ρ t.list (wk.getD j 0))).getD k 0 =
                 den inp ρ (wSha256H2 y x wk t).2.list ((wSha256H2 y x wk t).1.getD k 0)) := by
  unfold wSha256H wSha256H2 sha256H sha256H2
  simp only [range4_map, getD4_0, getD4_1, getD4_2, getD4_3]
  rcases hr1 : wSha256Round (x.getD 0 0) (x.getD 1 0) (x.getD 2 0) (x.getD 3 0)
      (y.getD 0 0) (y.getD 1 0) (y.getD 2 0) (y.getD 3 0) (wk.getD 0 0) t with ⟨⟨a1, b1, c1, d1, e1, f1, g1, h1⟩, t1⟩
  have r1 := wSha256Round_step_eq (ρ := ρ) hinp hr1 ok
    (vec_lt_getD hx lx (k := 0) (by decide)) (vec_lt_getD hx lx (k := 1) (by decide))
    (vec_lt_getD hx lx (k := 2) (by decide)) (vec_lt_getD hx lx (k := 3) (by decide))
    (vec_lt_getD hy ly (k := 0) (by decide)) (vec_lt_getD hy ly (k := 1) (by decide))
    (vec_lt_getD hy ly (k := 2) (by decide)) (vec_lt_getD hy ly (k := 3) (by decide))
    (vec_lt_getD hwk lwk (k := 0) (by decide))
  rcases hc1 : sha256Round (den inp ρ t.list (x.getD 0 0)) (den inp ρ t.list (x.getD 1 0))
      (den inp ρ t.list (x.getD 2 0)) (den inp ρ t.list (x.getD 3 0))
      (den inp ρ t.list (y.getD 0 0)) (den inp ρ t.list (y.getD 1 0))
      (den inp ρ t.list (y.getD 2 0)) (den inp ρ t.list (y.getD 3 0))
      (den inp ρ t.list (wk.getD 0 0)) with ⟨A1, B1, C1, D1, E1, F1, G1, H1⟩
  rw [hc1] at r1
  rcases hr2 : wSha256Round a1 b1 c1 d1 e1 f1 g1 h1 (wk.getD 1 0) t1 with ⟨⟨a2, b2, c2, d2, e2, f2, g2, h2⟩, t2⟩
  have r2 := wSha256Round_step_eq (ρ := ρ) hinp hr2 r1.ok
    r1.la r1.lb r1.lc r1.ld r1.le_ r1.lf r1.lg r1.lh
    (Nat.lt_of_lt_of_le (vec_lt_getD hwk lwk (k := 1) (by decide)) r1.ext.le)
  have w1 := den_ext (inp := inp) (ρ := ρ) ok.wf r1.ext (vec_lt_getD hwk lwk (k := 1) (by decide))
  rw [r1.da, r1.db, r1.dc, r1.dd, r1.de, r1.df, r1.dg, r1.dh, w1] at r2
  rcases hc2 : sha256Round A1 B1 C1 D1 E1 F1 G1 H1 (den inp ρ t.list (wk.getD 1 0)) with ⟨A2, B2, C2, D2, E2, F2, G2, H2⟩
  rw [hc2] at r2
  have e12 := r1.ext.trans r2.ext
  rcases hr3 : wSha256Round a2 b2 c2 d2 e2 f2 g2 h2 (wk.getD 2 0) t2 with ⟨⟨a3, b3, c3, d3, e3, f3, g3, h3⟩, t3⟩
  have r3 := wSha256Round_step_eq (ρ := ρ) hinp hr3 r2.ok
    r2.la r2.lb r2.lc r2.ld r2.le_ r2.lf r2.lg r2.lh
    (Nat.lt_of_lt_of_le (vec_lt_getD hwk lwk (k := 2) (by decide)) e12.le)
  have w2 := den_ext (inp := inp) (ρ := ρ) ok.wf e12 (vec_lt_getD hwk lwk (k := 2) (by decide))
  rw [r2.da, r2.db, r2.dc, r2.dd, r2.de, r2.df, r2.dg, r2.dh, w2] at r3
  rcases hc3 : sha256Round A2 B2 C2 D2 E2 F2 G2 H2 (den inp ρ t.list (wk.getD 2 0)) with ⟨A3, B3, C3, D3, E3, F3, G3, H3⟩
  rw [hc3] at r3
  have e13 := e12.trans r3.ext
  rcases hr4 : wSha256Round a3 b3 c3 d3 e3 f3 g3 h3 (wk.getD 3 0) t3 with ⟨⟨a4, b4, c4, d4, e4, f4, g4, h4⟩, t4⟩
  have r4 := wSha256Round_step_eq (ρ := ρ) hinp hr4 r3.ok
    r3.la r3.lb r3.lc r3.ld r3.le_ r3.lf r3.lg r3.lh
    (Nat.lt_of_lt_of_le (vec_lt_getD hwk lwk (k := 3) (by decide)) e13.le)
  have w3 := den_ext (inp := inp) (ρ := ρ) ok.wf e13 (vec_lt_getD hwk lwk (k := 3) (by decide))
  rw [r3.da, r3.db, r3.dc, r3.dd, r3.de, r3.df, r3.dg, r3.dh, w3] at r4
  rcases hc4 : sha256Round A3 B3 C3 D3 E3 F3 G3 H3 (den inp ρ t.list (wk.getD 3 0)) with ⟨A4, B4, C4, D4, E4, F4, G4, H4⟩
  rw [hc4] at r4
  constructor
  · refine ⟨e13.trans r4.ext, r4.ok, list4_lt rfl r4.la r4.lb r4.lc r4.ld, ?_⟩
    intro k hk
    rcases lt4 hk with rfl | rfl | rfl | rfl
    · simp only [getD4_0]; exact r4.da.symm
    · simp only [getD4_1]; exact r4.db.symm
    · simp only [getD4_2]; exact r4.dc.symm
    · simp only [getD4_3]; exact r4.dd.symm
  · refine ⟨e13.trans r4.ext, r4.ok, list4_lt rfl r4.le_ r4.lf r4.lg r4.lh, ?_⟩
    intro k hk
    rcases lt4 hk with rfl | rfl | rfl | rfl
    · simp only [getD4_0]; exact r4.de.symm
    · simp only [getD4_1]; exact r4.df.symm
    · simp only [getD4_2]; exact r4.dg.symm
    · simp only [getD4_3]; exact r4.dh.symm

theorem vec4_eq_den {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} {r : Nat} {x : List Nat}
    (hd : ∀ k, k < 4 → st.vec r k = den (inpOf ctx s0) ρ s.terms (x.getD k 0)) :
    (List.range 4).map (st.vec r) = (List.range 4).map fun j => den (inpOf ctx s0) ρ s.terms (x.getD j 0) :=
  List.map_congr_left fun j hj => hd j (List.mem_range.mp hj)

/-- Hardware SHA-256 vector instructions (`sha256msg1/2`, `sha256su1`, `sha256rnds2`, `sha256h/h2`). -/
theorem symSha256_sound {ctx : Ctx} {s0 : State} (bind : Bind) {s s1 : Sym} {f : String} {args : List Expr} {l : List Nat}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symSha256 bind s f args items = .ok ((l, s1), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s1 st ∧ ∃ lanes, lanesOf (ctx.contract.perm ctx.pieces s0) bind st (.call f args) = some lanes ∧
      (∀ i ∈ l, i < s1.terms.length) ∧ ∀ k, k < 4 → lanes.getD k 0 = den (inpOf ctx s0) ρ' s1.terms (l.getD k 0) := by
  unfold symSha256 at h
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, more⟩⟩⟩⟩
  · exact (refuse_ok h).elim
  · exact (refuse_ok h).elim
  · cases hx : symVec bind s a <;> cases hy : symVec bind s b <;> simp only [hx, hy] at h
    all_goals try exact (refuse_ok h).elim
    rename_i x y
    obtain ⟨rx, lx, ltx, vax, hdx⟩ := symVec_sound H wf hx
    obtain ⟨ry, ly, lty, vay, hdy⟩ := symVec_sound H wf hy
    split at h
    next hf1 =>
      have fe : f = "sha256msg1" := by simpa using hf1
      subst fe
      obtain ⟨rfl, rfl⟩ := pure_pair h
      obtain ⟨e, ok, lt, dn⟩ := wSha256Msg1_step (ρ := ρ) (inpOf_lt ctx s0) wf.words.ok ltx lty lx ly
      refine ⟨ρ, Carried.terms H wf e ok, sha256Msg1 ((List.range 4).map (st.vec rx)) ((List.range 4).map (st.vec ry)), ?_, lt, ?_⟩
      · simp only [lanesOf, vax, vay, Option.bind_some, Option.map_some]; rfl
      · rw [vec4_eq_den hdx, vec4_eq_den hdy]; exact dn
    next hf1 =>
      split at h
      next hf2 =>
        have fe : f = "sha256msg2" := by simpa using hf2
        subst fe
        obtain ⟨rfl, rfl⟩ := pure_pair h
        obtain ⟨e, ok, lt, dn⟩ := wSha256Msg2_step (ρ := ρ) (inpOf_lt ctx s0) wf.words.ok ltx lty lx ly
        refine ⟨ρ, Carried.terms H wf e ok, sha256Msg2 ((List.range 4).map (st.vec rx)) ((List.range 4).map (st.vec ry)), ?_, lt, ?_⟩
        · simp only [lanesOf, vax, vay, Option.bind_some, Option.map_some]; rfl
        · rw [vec4_eq_den hdx, vec4_eq_den hdy]; exact dn
      next => exact (refuse_ok h).elim
  · cases hx : symVec bind s a <;> cases hy : symVec bind s b <;> cases hz : symVec bind s c <;> simp only [hx, hy, hz] at h
    all_goals try exact (refuse_ok h).elim
    rename_i x y z
    obtain ⟨rx, lx, ltx, vax, hdx⟩ := symVec_sound H wf hx
    obtain ⟨ry, ly, lty, vay, hdy⟩ := symVec_sound H wf hy
    obtain ⟨rz, lz, ltz, vaz, hdz⟩ := symVec_sound H wf hz
    split at h
    next hf1 =>
      have fe : f = "sha256su1" := by simpa using hf1
      subst fe
      obtain ⟨rfl, rfl⟩ := pure_pair h
      obtain ⟨e, ok, lt, dn⟩ := wSha256Su1_step (ρ := ρ) (inpOf_lt ctx s0) wf.words.ok ltx lty ltz lx ly lz
      refine ⟨ρ, Carried.terms H wf e ok, sha256Su1 ((List.range 4).map (st.vec rx)) ((List.range 4).map (st.vec ry)) ((List.range 4).map (st.vec rz)), ?_, lt, ?_⟩
      · simp only [lanesOf, vax, vay, vaz]; rfl
      · rw [vec4_eq_den hdx, vec4_eq_den hdy, vec4_eq_den hdz]; exact dn
    next hf1 =>
      split at h
      next hf2 =>
        have fe : f = "sha256rnds2" := by simpa using hf2
        subst fe
        obtain ⟨rfl, rfl⟩ := pure_pair h
        obtain ⟨e, ok, lt, dn⟩ := wSha256Rnds2_step (ρ := ρ) (inpOf_lt ctx s0) wf.words.ok ltx lty ltz lx ly lz
        refine ⟨ρ, Carried.terms H wf e ok, sha256Rnds2 ((List.range 4).map (st.vec rx)) ((List.range 4).map (st.vec ry)) ((List.range 4).map (st.vec rz)), ?_, lt, ?_⟩
        · simp only [lanesOf, vax, vay, vaz]; rfl
        · rw [vec4_eq_den hdx, vec4_eq_den hdy, vec4_eq_den hdz]; exact dn
      next hf2 =>
        split at h
        next hf3 =>
          have fe : f = "sha256h" := by simpa using hf3
          subst fe
          obtain ⟨rfl, rfl⟩ := pure_pair h
          obtain ⟨e, ok, lt, dn⟩ := (wSha256Halves_step (ρ := ρ) (inpOf_lt ctx s0) wf.words.ok ltx lty ltz lx ly lz).1
          refine ⟨ρ, Carried.terms H wf e ok, sha256H ((List.range 4).map (st.vec rx)) ((List.range 4).map (st.vec ry)) ((List.range 4).map (st.vec rz)), ?_, lt, ?_⟩
          · simp only [lanesOf, vax, vay, vaz]; rfl
          · rw [vec4_eq_den hdx, vec4_eq_den hdy, vec4_eq_den hdz]; exact dn
        next hf3 =>
          split at h
          next hf4 =>
            have fe : f = "sha256h2" := by simpa using hf4
            subst fe
            obtain ⟨rfl, rfl⟩ := pure_pair h
            obtain ⟨e, ok, lt, dn⟩ := (wSha256Halves_step (ρ := ρ) (inpOf_lt ctx s0) wf.words.ok lty ltx ltz ly lx lz).2
            refine ⟨ρ, Carried.terms H wf e ok, sha256H2 ((List.range 4).map (st.vec rx)) ((List.range 4).map (st.vec ry)) ((List.range 4).map (st.vec rz)), ?_, lt, ?_⟩
            · simp only [lanesOf, vax, vay, vaz]; rfl
            · rw [vec4_eq_den hdx, vec4_eq_den hdy, vec4_eq_den hdz]; exact dn
          next => exact (refuse_ok h).elim
  · exact (refuse_ok h).elim

/-- What the verifier takes the four words to be that a row sets a vector register to: the machine sets
those lanes. -/
theorem symLanes_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (bind : Bind) {s s1 : Sym} {v : Expr} {l : List Nat}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symLanes ctx bind s v items = .ok ((l, s1), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s1 st ∧ ∃ lanes, lanesOf (ctx.contract.perm ctx.pieces s0) bind st v = some lanes ∧
      (∀ i ∈ l, i < s1.terms.length) ∧ ∀ k, k < 4 → lanes.getD k 0 = den (inpOf ctx s0) ρ' s1.terms (l.getD k 0) := by
  cases v with
  | number _ => simp only [symLanes] at h; exact (refuse_ok h).elim
  | lane _ _ => simp only [symLanes] at h; exact (refuse_ok h).elim
  | name n =>
    simp only [symLanes] at h
    cases hv : symVec bind s (.name n) with
    | none => simp only [hv] at h; exact (refuse_ok h).elim
    | some l' =>
      simp only [hv] at h
      obtain ⟨rfl, rfl⟩ := pure_pair h
      obtain ⟨r, len, lt, hva, hd⟩ := symVec_sound H wf hv
      refine ⟨ρ, Carried.here H wf, _, by simp only [lanesOf]; exact hva, lt, ?_⟩
      intro k hk
      rw [vec4_getD hk]; exact hd k hk
  | call f args =>
    simp only [symLanes] at h
    split at h
    next hf =>
      have fe : f = "mem128" := by simpa using hf
      subst f
      obtain ⟨vs, vv, al, c, _, lt, dn⟩ := symMemWords_sound E H wf (by decide) h
      let a := sumList vs % M64
      refine ⟨ρ, c, (List.range 4).map (fun i => Ode.load st.mem (a + 4 * i) 4), ?_, lt, ?_⟩
      · simp [lanesOf, vv, al, a]
      · intro k hk
        rw [← dn k hk]
        rcases lt4 hk with rfl | rfl | rfl | rfl <;> rfl
    next hf =>
      split at h
      next hf2 =>
        -- four numbers of the table
        have fe : f = "words" := by simpa using hf2
        subst fe
        rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e5, more⟩⟩⟩⟩⟩
        · exact (refuse_ok h).elim
        · exact (refuse_ok h).elim
        · exact (refuse_ok h).elim
        · exact (refuse_ok h).elim
        · cases ha : symNumber bind a <;> cases hb : symNumber bind b <;> cases hc : symNumber bind c <;>
            cases hd : symNumber bind d <;> simp only [ha, hb, hc, hd] at h
          all_goals try exact (refuse_ok h).elim
          rename_i ka kb kc kd
          obtain ⟨rfl, rfl⟩ := pure_pair h
          obtain ⟨a0, _, va, _⟩ := symNumber_sound (perm := ctx.contract.perm ctx.pieces s0) (st := st) ha
          obtain ⟨b0, _, vb, _⟩ := symNumber_sound (perm := ctx.contract.perm ctx.pieces s0) (st := st) hb
          obtain ⟨c0, _, vc, _⟩ := symNumber_sound (perm := ctx.contract.perm ctx.pieces s0) (st := st) hc
          obtain ⟨d0, _, vd, _⟩ := symNumber_sound (perm := ctx.contract.perm ctx.pieces s0) (st := st) hd
          obtain ⟨e, ok, len, lt, dn⟩ := termsOf_step (mk := wAtom) (val := fun r => (ev ρ r % W32i).toNat) (inp := inpOf ctx s0) (ρ := ρ)
            (nv := s.nvars) (T0 := s.terms) [Lin.const ka, Lin.const kb, Lin.const kc, Lin.const kd] s.tab
            (by
              intro r mr T eT okT
              apply wAtom_step okT
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at mr
              rcases mr with rfl | rfl | rfl | rfl <;> exact bounded_const _ _)
            (Ext.refl _) wf.words.ok
          refine ⟨ρ, Carried.terms H wf e ok, [ka.toNat % W32, kb.toNat % W32, kc.toNat % W32, kd.toNat % W32], ?_, lt, ?_⟩
          · simp [lanesOf, values, va, vb, vc, vd]
          · intro k hk
            rcases lt4 hk with rfl | rfl | rfl | rfl
            · rw [dn 0 (by show _ < 4; omega)]; exact word_of_const ρ a0
            · rw [dn 1 (by show _ < 4; omega)]; exact word_of_const ρ b0
            · rw [dn 2 (by show _ < 4; omega)]; exact word_of_const ρ c0
            · rw [dn 3 (by show _ < 4; omega)]; exact word_of_const ρ d0
        · exact (refuse_ok h).elim
      next hf2 =>
        split at h
        next hf3 =>
          -- the halves of a general register
          have fe : f = "lanes_of64" := by simpa using hf3
          subst fe
          rcases args with _ | ⟨a, _ | ⟨b, more⟩⟩
          · exact (refuse_ok h).elim
          · cases hx : symReg ctx bind s a with
            | none => simp only [hx] at h; exact (refuse_ok h).elim
            | some x =>
              simp only [hx] at h
              obtain ⟨xa, va, xa_lt, xa_ev, xa_b⟩ := symReg_sound E H wf hx
              obtain ⟨ρ', c, lt, dn⟩ := symHalves_sound h H wf xa xa_lt xa_ev xa_b
              exact ⟨ρ', c, [xa % W32, xa / W32 % W32, 0, 0], by simp [lanesOf, values, va], lt, dn⟩
          · exact (refuse_ok h).elim
        next hf3 =>
          split at h
          next hf4 =>
            -- four lanes picked
            have fe : f = "lanes" := by simpa using hf4
            subst fe
            rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e5, more⟩⟩⟩⟩⟩
            · exact (refuse_ok h).elim
            · exact (refuse_ok h).elim
            · exact (refuse_ok h).elim
            · exact (refuse_ok h).elim
            · cases ha : symLane bind s a <;> cases hb : symLane bind s b <;> cases hc : symLane bind s c <;>
                cases hd : symLane bind s d <;> simp only [ha, hb, hc, hd] at h
              all_goals try exact (refuse_ok h).elim
              rename_i ia ib ic id
              obtain ⟨rfl, rfl⟩ := pure_pair h
              obtain ⟨la, va, hla, ea⟩ := symLane_sound H wf ha
              obtain ⟨lb, vb, hlb, eb⟩ := symLane_sound H wf hb
              obtain ⟨lc, vc, hlc, ec⟩ := symLane_sound H wf hc
              obtain ⟨ld, vd, hld, ed⟩ := symLane_sound H wf hd
              refine ⟨ρ, Carried.here H wf, [va, vb, vc, vd], ?_, ?_, ?_⟩
              · simp [lanesOf, hla, hlb, hlc, hld]
              · intro i mi
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at mi
                rcases mi with rfl | rfl | rfl | rfl <;> assumption
              · intro k hk
                rcases lt4 hk with rfl | rfl | rfl | rfl <;> assumption
            · exact (refuse_ok h).elim
          next hf4 =>
            split at h
            next hf5 =>
              -- lane by lane
              have fe : f = "each32" := by simpa using hf5
              subst fe
              exact symEach32_sound bind h H wf
            next hf5 =>
              split at h
              next hf6 =>
                have fe : f = "shuffle_bytes" := by simpa using hf6
                subst fe
                exact symShuffle_sound bind h H wf
              next hf6 =>
                split at h
                next hf7 => exact symSha256_sound bind h H wf
                next hf7 => exact symMoved_sound bind h H wf

/-! ## Store a run of words -/

theorem store_at : ∀ (n : Nat) (mem : Nat → Byte) (a v b : Nat), b < n → store mem a v n (a + b) = v / 256 ^ b % 256
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, mem, a, v, b, h => by
    simp only [store]
    cases b with
    | zero =>
      rw [store_other _ _ _ _ _ (by omega)]
      simp
    | succ b =>
      have e : a + (b + 1) = (a + 1) + b := by omega
      rw [e, store_at n _ (a + 1) (v / 256) b (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

theorem storeWords_other (mem : Nat → Byte) (a : Nat) (ls : List Nat) (y : Nat) (h : y < a ∨ a + 4 * ls.length ≤ y) :
    storeWords mem a ls y = mem y := by
  induction ls generalizing a mem with
  | nil => rfl
  | cons v ls ih =>
    simp only [List.length_cons] at h
    rw [storeWords, ih _ _ (by omega), store_other _ _ _ _ _ (by omega)]

theorem storeWords_at (mem : Nat → Byte) (a : Nat) (ls : List Nat) (i b : Nat) (hi : i < ls.length) (hb : b < 4) :
    storeWords mem a ls (a + 4 * i + b) = ls.getD i 0 / 256 ^ b % 256 := by
  induction ls generalizing mem a i with
  | nil => simp at hi
  | cons v ls ih =>
    simp only [List.length_cons] at hi
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero, storeWords, List.getD, List.getElem?_cons_zero, Option.getD_some]
      rw [storeWords_other _ _ _ _ (by omega)]
      exact store_at 4 mem a v b hb
    | succ i =>
      have e : a + 4 * (i + 1) + b = a + 4 + 4 * i + b := by omega
      rw [e, storeWords, ih _ _ _ (by omega)]
      rfl

theorem lookup_cons_cases {x r : Nat} {l ids : List Nat} {more : List (Nat × List Nat)} (h : ((r, l) :: more).lookup x = some ids) :
    (x = r ∧ ids = l) ∨ (x ≠ r ∧ more.lookup x = some ids) := by
  by_cases e : x = r
  · subst e
    left
    simp [List.lookup] at h
    exact ⟨rfl, h.symm⟩
  · right
    refine ⟨e, ?_⟩
    have ne : (x == r) = false := by simpa using e
    simp only [List.lookup, ne] at h
    exact h

/-- A store replaces the words at its destination and preserves facts about other words and runs. -/
theorem Holds.storeRunWords {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) {w : Nat} {name : String} {r n : Nat} (hw : ctx.contract.outs[w]? = some (name, r, n))
    {c : Nat} {l lanes : List Nat} (hl : lanes.length = l.length)
    (hc4 : c % 4 = 0) (hcn : c + 4 * l.length ≤ n) (hnw : (s.wrote.any fun e => e.1 == w) = false)
    (hd : ∀ k, k < l.length → lanes.getD k 0 = den (inpOf ctx s0) ρ s.terms (l.getD k 0))
    (a : Nat) (ha : a = s0.reg r + c) (hnm : mutRun ctx w = false) :
    Holds ctx s0 ρ (rememberStore s w (c / 4) l) { st with mem := storeWords st.mem a lanes } where
  mutBytes := H.mutBytes
  muts k' mv' bc' m := by
    obtain ⟨base', n', bs', hloc', hml', hval', hsem', hblen', hmem'⟩ := H.muts k' mv' bc' m
    have hdisj : a + 4 * lanes.length ≤ base' ∨ base' + n' ≤ a := by
      cases k' with
      | out w' =>
        obtain ⟨hmr', nm', r', ho', rfl⟩ := hloc'
        have hne : w' ≠ w := by intro he; subst he; rw [hnm] at hmr'; cases hmr'
        have := E.outOut ho' hw hne; omega
      | frame cw' n'' =>
        obtain ⟨rfl, _, hcw1, hcw2, rfl⟩ := hloc'
        have hs := E.stackAt; have hle := Contract.stack_le_stackAt ctx.contract s0
        have ho := (E.outAt (List.mem_of_getElem? hw)).2; omega
    refine ⟨base', n', bs', hloc', hml', hval', hsem', hblen', fun k hk => ?_⟩
    show (storeWords st.mem a lanes (base' + k)).val = bs'[k]
    rw [storeWords_other _ _ _ _ (by omega)]
    exact hmem' k hk
  frameRuns fr m := by
    obtain ⟨hfr1, hfr2, heb, hfr_valid, hfrv, hfrb⟩ := H.frameRuns fr m
    have hs := E.stackAt
    have ho := (E.outAt (List.mem_of_getElem? hw)).2
    refine ⟨hfr1, hfr2, heb, hfr_valid, (fun k hk => ?_), (fun o bd hbm hole => ?_)⟩
    · have hbound : k * fr.elemBytes + fr.elemBytes ≤ fr.byteLen := by
        have := Nat.mul_le_mul_right fr.elemBytes (Nat.succ_le_of_lt hk)
        simp only [FrameRun.byteLen]; rw [Nat.succ_mul] at this; exact this
      show CallValue ctx s0 ρ _ (.int (load (storeWords st.mem a lanes) _ fr.elemBytes))
      rw [load_congr _ _ _ _ (fun x hx1 hx2 => storeWords_other _ _ _ _ (by omega))]
      exact hfrv k hk
    · rw [load_congr _ _ _ _ (fun x hx1 hx2 => storeWords_other _ _ _ _ (by omega))]
      exact hfrb o bd hbm hole
  range := fun _ h => nomatch h
  vecIntact := H.vecIntact
  entry := H.entry
  data := H.data
  reg := H.reg
  small := H.small
  zf := H.zf
  cf := H.cf
  facts := H.facts
  spec := H.spec
  bytes := H.bytes
  frame o' v m := by
    obtain ⟨g1, g2, g3⟩ := H.frame o' v m
    refine ⟨g1, g2, ?_⟩
    have hs := E.stackAt
    have ho := (E.outAt (List.mem_of_getElem? hw)).2
    have e : load (storeWords st.mem a lanes) ((s0.reg RSP : Int) + o').toNat 8 = load st.mem ((s0.reg RSP : Int) + o').toNat 8 :=
      load_congr _ _ _ _ (fun y h1 h2 => storeWords_other _ _ _ _ (by omega))
    show ((load (storeWords st.mem a lanes) ((s0.reg RSP : Int) + o').toNat 8 : Nat) : Int) = ev ρ v
    rw [e]; exact g3
  frameW o' i m := by
    obtain ⟨g1, g2, g3⟩ := H.frameW o' i m
    refine ⟨g1, g2, ?_⟩
    have hs := E.stackAt
    have ho := (E.outAt (List.mem_of_getElem? hw)).2
    have e : load (storeWords st.mem a lanes) ((s0.reg RSP : Int) + o').toNat 4 = load st.mem ((s0.reg RSP : Int) + o').toNat 4 :=
      load_congr _ _ _ _ (fun y h1 h2 => storeWords_other _ _ _ _ (by omega))
    rw [e]; exact g3
  frameB o' v m := by
    obtain ⟨g1, g2, g3⟩ := H.frameB o' v m
    refine ⟨g1, g2, ?_⟩
    have hs := E.stackAt
    have ho := (E.outAt (List.mem_of_getElem? hw)).2
    have e : load (storeWords st.mem a lanes) ((s0.reg RSP : Int) + o').toNat 1 = load st.mem ((s0.reg RSP : Int) + o').toNat 1 :=
      load_congr _ _ _ _ (fun y h1 h2 => storeWords_other _ _ _ _ (by omega))
    show ((load (storeWords st.mem a lanes) ((s0.reg RSP : Int) + o').toNat 1 : Nat) : Int) = ev ρ v
    rw [e]; exact g3
  mem y hy ho' := by
    show storeWords st.mem a lanes y = s0.mem y
    have hne : y < a ∨ a + 4 * lanes.length ≤ y := by
      refine Decidable.by_contra fun hin => ?_
      have : ctx.contract.inOut s0 y = true := by
        unfold Contract.inOut
        exact List.any_eq_true.mpr ⟨(name, r, n), List.mem_of_getElem? hw, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
      rw [this] at ho'; cases ho'
    rw [storeWords_other _ _ _ _ hne]
    exact H.mem y hy ho'
  wrote w' o' v m := by
    obtain ⟨name', r', n', g1, g2, g3, g4⟩ := H.wrote w' o' v m
    refine ⟨name', r', n', g1, g2, g3, ?_⟩
    have ne' : w' ≠ w := by
      intro e
      rw [e] at m
      exact (List.any_eq_false.mp hnw) _ m (by simp)
    have := E.outOut hw g1 (Ne.symm ne')
    show (storeWords st.mem a lanes (s0.reg r' + (ev ρ o').toNat) : Int) = ev ρ v
    rw [storeWords_other _ _ _ _ (by omega)]
    exact g4
  words := by
    refine ⟨H.words.vec, ?_, ?_, (fun _ _ h => nomatch h)⟩
    · intro w' m x' r' n' g1 k hk'
      obtain ⟨m', ne⟩ := List.mem_filter.mp m
      have ne' : w' ≠ w := by simpa using ne
      have := E.outOut hw g1 (Ne.symm ne')
      show storeWords st.mem a lanes (s0.reg r' + k) = s0.mem (s0.reg r' + k)
      rw [storeWords_other _ _ _ _ (by omega)]
      exact H.words.intact w' m' x' r' n' g1 k hk'
    · intro w' j i m x' r' n' g1
      rcases List.mem_append.mp m with m | m
      · obtain ⟨q, mq, eq⟩ := List.mem_map.mp m
        have hq : q < l.length := List.mem_range.mp mq
        injection eq with e1 e2
        injection e2 with e2 e3
        subst e1 e2 e3
        rw [hw] at g1
        injection g1 with g1; injection g1 with _ g1; injection g1 with g1 gn
        subst g1 gn
        refine ⟨by omega, fun b hb => ?_⟩
        show (storeWords st.mem a lanes (s0.reg r + 4 * (c / 4 + q) + b)).val = _
        have e : s0.reg r + 4 * (c / 4 + q) + b = a + 4 * q + b := by omega
        rw [e, storeWords_at _ _ _ _ _ (by omega) hb, hd q hq]
        rfl
      · obtain ⟨m', keep⟩ := List.mem_filter.mp m
        obtain ⟨g2, g3⟩ := H.words.wrote w' j i m' x' r' n' g1
        refine ⟨g2, fun b hb => ?_⟩
        show (storeWords st.mem a lanes (s0.reg r' + 4 * j + b)).val = _
        have hne : s0.reg r' + 4 * j + b < a ∨ a + 4 * lanes.length ≤ s0.reg r' + 4 * j + b := by
          by_cases e : w' = w
          · subst e
            rw [hw] at g1
            injection g1 with g1; injection g1 with _ g1; injection g1 with g1 gn
            subst g1 gn
            simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at keep
            omega
          · have := E.outOut hw g1 (Ne.symm e)
            omega
        rw [storeWords_other _ _ _ _ hne]
        exact g3 b hb
  known := H.known

theorem load_storeWords_at (mem : Nat → Byte) (a : Nat) (ls : List Nat) (i : Nat)
    (hi : i < ls.length) (hlt : ls.getD i 0 < W32) :
    load (storeWords mem a ls) (a + 4 * i) 4 = ls.getD i 0 := by
  have b0 := storeWords_at mem a ls i 0 hi (by decide)
  have b1 := storeWords_at mem a ls i 1 hi (by decide)
  have b2 := storeWords_at mem a ls i 2 hi (by decide)
  have b3 := storeWords_at mem a ls i 3 hi (by decide)
  simp only [load]
  rw [show a + 4 * i = a + 4 * i + 0 by omega, b0]
  rw [show a + 4 * i + 0 + 1 = a + 4 * i + 1 by omega, b1]
  rw [show a + 4 * i + 1 + 1 = a + 4 * i + 2 by omega, b2]
  rw [show a + 4 * i + 2 + 1 = a + 4 * i + 3 by omega, b3]
  unfold W32 at hlt; omega

/-- A vector store into the stack frame updates `frameW` and keeps disjoint `frame`, `frameW`, and output runs. -/
theorem Holds.storeFrameWords {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {o : Int} {width a : Nat} {l lanes : List Nat}
    (hst : -(ctx.contract.stack : Int) ≤ o) (ho0 : o + 4 * (width : Int) ≤ 0)
    (ha : (a : Int) = (s0.reg RSP : Int) + o)
    (hl : lanes.length = width) (hd : ∀ k, k < width → lanes.getD k 0 = den (inpOf ctx s0) ρ s.terms (l.getD k 0)) :
    Holds ctx s0 ρ { s with
      spill := [], range := none,
      frame := s.frame.filter fun (c, _) => decide (c + 8 ≤ o) || decide (o + 4 * (width : Int) ≤ c),
      frameW := ((List.range width).map fun (k : Nat) => (o + 4 * (k : Int), l.getD k 0)) ++
                s.frameW.filter fun (c, _) => decide (c + 4 ≤ o) || decide (o + 4 * (width : Int) ≤ c),
      frameB := s.frameB.filter fun (c, _) => decide (c + 1 ≤ o) || decide (o + 4 * (width : Int) ≤ c),
      frameRuns := s.frameRuns.filter fun fr => decide (fr.off + (fr.byteLen : Int) ≤ o) || decide (o + 4 * (width : Int) ≤ fr.off),
      muts := dropFrameMutsOverlap s.muts o (4 * width) }
      { st with mem := storeWords st.mem a lanes } where
  mutBytes := H.mutBytes
  muts k' mv' bc' m := by
    obtain ⟨m1, hap⟩ := dropFrameMutsOverlap_mem m
    obtain ⟨base', n', bs', hloc', hml', hval', hsem', hblen', hmem'⟩ := H.muts k' mv' bc' m1
    have hdisj : a + 4 * lanes.length ≤ base' ∨ base' + n' ≤ a := by
      cases k' with
      | out w' =>
        obtain ⟨_, nm', r', ho', rfl⟩ := hloc'
        have hout := (E.outAt (List.mem_of_getElem? ho')).2
        have hst := E.stackAt; have hle := Contract.stack_le_stackAt ctx.contract s0
        omega
      | frame cw' n'' =>
        obtain ⟨rfl, _, hcw1, hcw2, rfl⟩ := hloc'
        simp only [MutKey.overlapsFrame, Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at hap
        have hst := E.stackAt; have hle := Contract.stack_le_stackAt ctx.contract s0
        omega
    refine ⟨base', n', bs', hloc', hml', hval', hsem', hblen', fun k hk => ?_⟩
    show (storeWords st.mem a lanes (base' + k)).val = bs'[k]
    rw [storeWords_other _ _ _ _ (by omega)]
    exact hmem' k hk
  frameRuns fr m := by
    obtain ⟨m, hk⟩ := List.mem_filter.mp m
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hk
    obtain ⟨hfr1, hfr2, heb, hfr_valid, hfrv, hfrb⟩ := H.frameRuns fr m
    have hs := E.stackAt
    refine ⟨hfr1, hfr2, heb, hfr_valid, (fun k hk2 => ?_), (fun o bd hbm hole => ?_)⟩
    · have hbound : k * fr.elemBytes + fr.elemBytes ≤ fr.byteLen := by
        have := Nat.mul_le_mul_right fr.elemBytes (Nat.succ_le_of_lt hk2)
        simp only [FrameRun.byteLen]; rw [Nat.succ_mul] at this; exact this
      show CallValue ctx s0 ρ _ (.int (load (storeWords st.mem a lanes) _ fr.elemBytes))
      rw [load_congr _ _ _ _ (fun x hx1 hx2 => storeWords_other _ _ _ _ (by omega))]
      exact hfrv k hk2
    · rw [load_congr _ _ _ _ (fun x hx1 hx2 => storeWords_other _ _ _ _ (by omega))]
      exact hfrb o bd hbm hole
  range := fun _ h => nomatch h
  vecIntact := H.vecIntact
  entry := H.entry
  data := H.data
  reg := H.reg
  small := H.small
  zf := H.zf
  cf := H.cf
  facts := H.facts
  spec := H.spec
  bytes := H.bytes
  frame c v m := by
    obtain ⟨m, hk⟩ := List.mem_filter.mp m
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hk
    obtain ⟨g1, g2, g3⟩ := H.frame c v m
    have hs := E.stackAt
    refine ⟨g1, g2, ?_⟩
    have e : load (storeWords st.mem a lanes) ((s0.reg RSP : Int) + c).toNat 8 = load st.mem ((s0.reg RSP : Int) + c).toNat 8 :=
      load_congr _ _ _ _ (fun y h1 h2 => storeWords_other _ _ _ _ (by omega))
    show ((load (storeWords st.mem a lanes) ((s0.reg RSP : Int) + c).toNat 8 : Nat) : Int) = ev ρ v
    rw [e]; exact g3
  frameW c i m := by
    have hs := E.stackAt
    have hle := Contract.stack_le_stackAt ctx.contract s0
    rcases List.mem_append.mp m with m | m
    · obtain ⟨k, mk, eq⟩ := List.mem_map.mp m
      have hk : k < width := List.mem_range.mp mk
      injection eq with e1 e2; subst e1 e2
      refine ⟨by omega, by omega, ?_⟩
      have ea : ((s0.reg RSP : Int) + (o + 4 * (k : Int))).toNat = a + 4 * k := by omega
      rw [ea, load_storeWords_at st.mem a lanes k (by omega) (by rw [hd k hk]; exact den_lt wf.words.table (inpOf_lt ctx s0) wf.words.rotrs _)]
      exact hd k hk
    · obtain ⟨m, hk⟩ := List.mem_filter.mp m
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hk
      obtain ⟨g1, g2, g3⟩ := H.frameW c i m
      refine ⟨g1, g2, ?_⟩
      have e : load (storeWords st.mem a lanes) ((s0.reg RSP : Int) + c).toNat 4 = load st.mem ((s0.reg RSP : Int) + c).toNat 4 :=
        load_congr _ _ _ _ (fun y h1 h2 => storeWords_other _ _ _ _ (by omega))
      rw [e]; exact g3
  frameB c v m := by
    obtain ⟨m, hk⟩ := List.mem_filter.mp m
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hk
    obtain ⟨g1, g2, g3⟩ := H.frameB c v m
    have hs := E.stackAt
    refine ⟨g1, g2, ?_⟩
    have e : load (storeWords st.mem a lanes) ((s0.reg RSP : Int) + c).toNat 1 = load st.mem ((s0.reg RSP : Int) + c).toNat 1 :=
      load_congr _ _ _ _ (fun y h1 h2 => storeWords_other _ _ _ _ (by omega))
    show ((load (storeWords st.mem a lanes) ((s0.reg RSP : Int) + c).toNat 1 : Nat) : Int) = ev ρ v
    rw [e]; exact g3
  mem y hy ho' := by
    have hs := E.stackAt
    have hle := Contract.stack_le_stackAt ctx.contract s0
    simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hy
    show storeWords st.mem a lanes y = s0.mem y
    rw [storeWords_other _ _ _ _ (by omega)]
    exact H.mem y (by simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact hy) ho'
  wrote w' o' v m := by
    obtain ⟨name', r', n', g1, g2, g3, g4⟩ := H.wrote w' o' v m
    have hs := E.stack
    have ho := (E.out (List.mem_of_getElem? g1)).2
    refine ⟨name', r', n', g1, g2, g3, ?_⟩
    show (storeWords st.mem a lanes (s0.reg r' + (ev ρ o').toNat) : Int) = ev ρ v
    rw [storeWords_other _ _ _ _ (by omega)]
    exact g4
  words := by
    have hs := E.stack
    refine ⟨H.words.vec, ?_, ?_, (fun _ _ h => nomatch h)⟩
    · intro w' m x' r' n' g1 k hk'
      have ho := (E.out (List.mem_of_getElem? g1)).2
      show storeWords st.mem a lanes (s0.reg r' + k) = s0.mem (s0.reg r' + k)
      rw [storeWords_other _ _ _ _ (by omega)]
      exact H.words.intact w' m x' r' n' g1 k hk'
    · intro w' j i m x' r' n' g1
      obtain ⟨g2, g3⟩ := H.words.wrote w' j i m x' r' n' g1
      have ho := (E.out (List.mem_of_getElem? g1)).2
      refine ⟨g2, fun b hb => ?_⟩
      show (storeWords st.mem a lanes (s0.reg r' + 4 * j + b)).val = _
      rw [storeWords_other _ _ _ _ (by omega)]
      exact g3 b hb
  known := H.known

theorem symStoreWords_sound {ctx : Ctx} {p : Program} {s0 st : State} {ρ : Nat → Int} {s s' : Sym}
    {addr : Row} {l lanes : List Nat} {width a : Nat} {items rest : Items} (E : Setting ctx p s0)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (nonempty : 0 < width)
    (h : symStoreWords ctx s addr l width items = .ok (s', rest))
    (ha : ∀ A : Nat, (A : Int) = ev ρ addr → A < M64 → a = A)
    (hl : lanes.length = width) (hlt : ∀ i ∈ l, i < s.terms.length)
    (hd : ∀ k, k < width → lanes.getD k 0 = den (inpOf ctx s0) ρ s.terms (l.getD k 0)) :
    allowed (ctx.contract.perm ctx.pieces s0).write a (4 * width) = true ∧
      (∀ k mv bc, (k, (mv, bc)) ∈ s'.muts → (k, (mv, bc)) ∈ s.muts) ∧
      (∀ k mv bc base n, (k, (mv, bc)) ∈ s'.muts → k.loc ctx s0 base n →
        a + 4 * width ≤ base ∨ base + n ≤ a) ∧
      Carried ctx s0 ρ s ρ s' { st with mem := storeWords st.mem a lanes } := by
  simp only [symStoreWords] at h
  cases hfo : findOut addr ctx.contract.outs 0 with
  | none =>
    simp only [hfo] at h
    cases hc : Lin.isConst (Lin.sub addr (Lin.var RSP)) with
    | none => simp only [hc] at h; exact (refuse_ok h).elim
    | some o =>
      cases hsp : s.sp with
      | none => simp only [hc, hsp] at h; exact (refuse_ok h).elim
      | some sp =>
        simp only [hc, hsp] at h
        split at h
        next hcond =>
          obtain ⟨hst, hso, ho0, hlen⟩ := hcond
          have len : l.length = width := by simpa using hlen
          have hs := V.pure_ok h
          injection hs with h1 _; subst s'
          have hrsp : ρ RSP = s0.reg RSP := H.entry RSP ctx.rsp_lt
          have eoff := ev_isConst (ρ := ρ) hc
          rw [ev_sub, ev_var, hrsp] at eoff
          have hsmall := E.small RSP
          have hstack := E.stack
          have hle := Contract.stack_le_stackAt ctx.contract s0
          have hA : a = ((s0.reg RSP : Int) + o).toNat := ha ((s0.reg RSP : Int) + o).toNat (by omega) (by unfold M64 at hsmall ⊢; omega)
          have hAi : (a : Int) = (s0.reg RSP : Int) + o := by omega
          refine ⟨allowed_of _ _ _ ?_, fun k mv bc m => (dropFrameMutsOverlap_mem m).1, ?_, ⟨Agree.refl _ _, Nat.le_refl _,
            H.storeFrameWords E wf hst ho0 hAi hl hd, ?_⟩⟩
          · intro y hy1 hy2
            simp only [Contract.perm, Bool.or_eq_true]
            left; simp only [Contract.inFrame, Bool.and_eq_true, decide_eq_true_eq]; omega
          · intro k' mv' bc' base' n' hm' hloc'
            obtain ⟨_, hap⟩ := dropFrameMutsOverlap_mem hm'
            cases k' with
            | out w' =>
              obtain ⟨_, nm', r', hw', rfl⟩ := hloc'
              have ho := (E.out (List.mem_of_getElem? hw')).2
              omega
            | frame cw' n'' =>
              obtain ⟨rfl, _, hcw1, hcw2, rfl⟩ := hloc'
              simp only [MutKey.overlapsFrame, Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at hap
              omega
          · exact ⟨wf.base, wf.reg, wf.zf, wf.cf,
              fun c v m => wf.frame c v (List.mem_filter.mp m).1,
              fun c i m => by
                rcases List.mem_append.mp m with m | m
                · obtain ⟨k, mk, eq⟩ := List.mem_map.mp m
                  have hk : k < width := List.mem_range.mp mk
                  injection eq with _ e2; subst e2
                  rw [getD_index (by omega)]
                  exact hlt _ (List.getElem_mem (by omega))
                · exact wf.frameW c i (List.mem_filter.mp m).1,
              fun c v m => wf.frameB c v (List.mem_filter.mp m).1,
              fun fr m => wf.frameRuns fr (List.mem_filter.mp m).1,
              wf.facts, wf.bytes, wf.spec, wf.wrote,
              wf.words.mono rfl rfl rfl (Nat.le_refl _) (Or.inr rfl), wf.known, (fun _ h => nomatch h),
              fun k mv bc m => wf.muts k mv bc (dropFrameMutsOverlap_mem m).1, wf.mutBytes, wf.noMutWrote, wf.noMutWroteW, fun _ h => nomatch h⟩
        next => exact (refuse_ok h).elim
  | some w0 =>
    obtain ⟨w, off, name, r, n, rfl, _, hw, ho⟩ := findOut_spec hfo
    have hw' : ctx.contract.outs[w]? = some (name, r, n) := by simpa using hw
    simp only [hfo] at h
    split at h
    · exact (refuse_ok h).elim
    · next hnm_ne =>
      have hnm : mutRun ctx w = false := Bool.eq_false_iff.mpr hnm_ne
      simp only [hw'] at h
      cases hc : Lin.isConst off with
      | none => simp only [hc] at h; exact (refuse_ok h).elim
      | some c =>
        simp only [hc] at h
        split at h
        next => exact (refuse_ok h).elim
        next hcond =>
          split at h
          next => exact (refuse_ok h).elim
          next hnw =>
            split at h
            next => exact (refuse_ok h).elim
            next hlen =>
              have hs := V.pure_ok h
              injection hs with h1 _; subst s'
              have hc3 : 0 ≤ c ∧ c % 4 = 0 ∧ c + 4 * width ≤ n := by simpa using hcond
              have hnw' : (s.wrote.any fun e => e.1 == w) = false := by
                cases hb : (s.wrote.any fun e => e.1 == w) with
                | false => rfl
                | true => exact (hnw hb).elim
              have len : l.length = width := by simpa using hlen
              have hm := List.mem_of_getElem? hw'
              have fit := (E.out hm).1
              have hr : ρ r = s0.reg r := H.entry r (outs_lt hm)
              have eoff := ev_isConst (ρ := ρ) hc
              rw [ho, ev_sub, ev_var, hr] at eoff
              have hA : a = s0.reg r + c.toNat := ha _ (by omega) (by unfold M64 at fit ⊢; omega)
              refine ⟨allowed_of _ _ _ ?_, fun k mv bc m => m, ?_, ⟨Agree.refl _ _, Nat.le_refl _,
                H.storeRunWords E hw' (c := c.toNat) (hl.trans len.symm) (by omega) (by omega) hnw' (fun k hk => hd k (by omega)) a hA hnm, ?_⟩⟩
              · intro y hy1 hy2
                simp only [Contract.perm, Bool.or_eq_true]
                right
                unfold Contract.inOut
                exact List.any_eq_true.mpr ⟨(name, r, n), hm, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
              · intro k' mv' bc' base' n' _ hloc'
                cases k' with
                | out w' =>
                  obtain ⟨hmr', nm', r', hw2, rfl⟩ := hloc'
                  have hne : w ≠ w' := fun h => by subst h; rw [hnm] at hmr'; exact Bool.false_ne_true hmr'
                  have hdisj := E.outOut hw' hw2 hne
                  omega
                | frame cw' n'' =>
                  obtain ⟨rfl, _, hcw1, hcw2, rfl⟩ := hloc'
                  have hs := E.stackAt; have hle := Contract.stack_le_stackAt ctx.contract s0
                  have ho := (E.outAt (List.mem_of_getElem? hw')).2; omega
              · exact ⟨wf.base, wf.reg, wf.zf, wf.cf, wf.frame, wf.frameW, wf.frameB, wf.frameRuns, wf.facts, wf.bytes, wf.spec, wf.wrote,
                  ⟨wf.words.table, wf.words.atoms, wf.words.vec, wf.words.rotrs,
                   fun w' j i m => by
                     rcases List.mem_append.mp m with m | m
                     · obtain ⟨q, mq, eq⟩ := List.mem_map.mp m
                       injection eq with _ e2
                       injection e2 with _ e3
                       rw [← e3, getD_index (List.mem_range.mp mq)]
                       exact hlt _ (List.getElem_mem (List.mem_range.mp mq))
                     · exact wf.words.wrote w' j i (List.mem_filter.mp m).1,
                   fun _ _ hs => nomatch hs⟩, wf.known, (fun _ h => nomatch h),
                  wf.muts, wf.mutBytes, wf.noMutWrote,
                  (fun w' j i m => by
                    rcases List.mem_append.mp m with m | m
                    · obtain ⟨q, _, eq⟩ := List.mem_map.mp m; injection eq with ew _; subst ew; exact hnm
                    · exact wf.noMutWroteW w' j i (List.mem_filter.mp m).1),
                  fun _ h => nomatch h⟩

/-! ## A row that sets a vector register, or stores one -/

theorem forgetHigh_lookup {vec : List (Nat × List Nat)} {x : Nat} {ids : List Nat}
    (h : (forgetHigh vec).lookup x = some ids) :
    ∃ old, vec.lookup x = some old ∧ ids = (if x < 16 then old.take 4 else old) := by
  induction vec with
  | nil => simp [forgetHigh] at h
  | cons p ps ih =>
    obtain ⟨r, lanes⟩ := p
    change ((r, if r < 16 then lanes.take 4 else lanes) :: forgetHigh ps).lookup x = _ at h
    rcases lookup_cons_cases h with ⟨rfl, eq⟩ | ⟨ne, tail⟩
    · exact ⟨lanes, List.lookup_cons_self, eq⟩
    · obtain ⟨old, ho, eq⟩ := ih tail
      have bn : (x == r) = false := by simpa using ne
      exact ⟨old, by simpa only [List.lookup, bn] using ho, eq⟩

theorem wordAddress_align {ctx : Ctx} {p : Program} {s0 st : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {bind : Bind} {b n : Expr} {x : Row} {k : Int} {al : Nat}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hx : symReg ctx bind s b = some x) (hk : symNumber bind n = some k)
    (hal : isAligned ctx.contract (Lin.add (signed x) (signed (Lin.const k))) al = true) (hdvd : al = 16 ∨ al = 64) :
    ∃ xb, values (ctx.contract.perm ctx.pieces s0) bind st [b, n] = some [xb, k.toNat] ∧
      ((xb + k.toNat) % M64) % al = 0 ∧
      ∀ A : Nat, (A : Int) = ev ρ (Lin.add (signed x) (signed (Lin.const k))) → A < M64 → (xb + k.toNat) % M64 = A := by
  obtain ⟨xb, vb, xb_lt, xb_ev, _⟩ := symReg_sound E H wf hx
  obtain ⟨k0, k_lt, vn, _⟩ := symNumber_sound (perm := ctx.contract.perm ctx.pieces s0) (st := st) hk
  have ⟨_, hal_ev⟩ := isAligned_sound E H hal
  have sgx := signed_ev ρ x
  have sgk := signed_ev ρ (Lin.const k)
  rw [ev_const] at sgk
  rw [ev_add] at hal_ev
  refine ⟨xb, values_two vb vn, ?_, ?_⟩
  · rcases hdvd with rfl | rfl <;> (unfold M64 at xb_lt ⊢; omega)
  · intro A hA hlt
    rw [ev_add] at hA
    unfold M64 at xb_lt hlt ⊢
    omega

theorem wordAddress3_align {ctx : Ctx} {p : Program} {s0 st : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {bind : Bind} {b n : Expr} {x : Row} {k : Int} {d : Nat}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hx : symReg ctx bind s b = some x) (hk : symNumber bind n = some k) :
    ∃ xb, values (ctx.contract.perm ctx.pieces s0) bind st [b, n, .number d] = some [xb, k.toNat, d] ∧
      (isAligned ctx.contract (Lin.add (Lin.add (signed x) (signed (Lin.const k))) (Lin.const d)) 16 = true →
        ((xb + k.toNat + d) % M64) % 16 = 0) ∧
      ∀ A : Nat, (A : Int) = ev ρ (Lin.add (Lin.add (signed x) (signed (Lin.const k))) (Lin.const d)) → A < M64 →
        (xb + k.toNat + d) % M64 = A := by
  obtain ⟨xb, vb, xb_lt, xb_ev, _⟩ := symReg_sound E H wf hx
  obtain ⟨k0, k_lt, vn, _⟩ := symNumber_sound (perm := ctx.contract.perm ctx.pieces s0) (st := st) hk
  have sgx := signed_ev ρ x
  have sgk := signed_ev ρ (Lin.const k)
  rw [ev_const] at sgk
  refine ⟨xb, by simp [values, vb, vn, value], ?_, ?_⟩
  · intro hal
    have ⟨_, hal_ev⟩ := isAligned_sound E H hal
    rw [ev_add, ev_add, ev_const] at hal_ev
    unfold M64 at xb_lt ⊢
    omega
  · intro A hA hlt
    rw [ev_add, ev_add, ev_const] at hA
    unfold M64 at xb_lt hlt ⊢
    omega

theorem symMemWords_muts {ctx : Ctx} {bind : Bind} {s s' : Sym} {args : List Expr} {width : Nat} {l : List Nat} {items rest : Items}
    (h : symMemWords ctx bind s args width items = .ok ((l, s'), rest)) : s'.muts = s.muts := by
  unfold symMemWords at h
  cases ha : symWordAddr ctx bind s args <;> simp only [ha] at h
  · exact (refuse_ok h).elim
  · exact symLoadWords_muts h

private theorem symLanes_muts {ctx : Ctx} {bind : Bind} {s s' : Sym} {e : Expr} {l : List Nat} {items rest : Items}
    (h : symLanes ctx bind s e items = .ok ((l, s'), rest)) : s'.muts = s.muts := by
  have hpure : ∀ {xs : List Nat} {s1 : Sym} {it : Items},
      (pure (xs, s1) : V (List Nat × Sym)) it = .ok ((l, s'), rest) → s'.muts = s1.muts := by
    intro xs s1 it hp; have := V.pure_ok hp; injection this with h1 _; injection h1 with _ hs; subst hs; rfl
  cases e with
  | number _ | lane _ _ => simp only [symLanes] at h; exact (refuse_ok h).elim
  | name n =>
    simp only [symLanes] at h
    cases hv : symVec bind s (.name n) <;> simp only [hv] at h
    · exact (refuse_ok h).elim
    · exact hpure h
  | call f args =>
    simp only [symLanes] at h
    split at h; · exact symMemWords_muts h
    split at h
    · rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> try exact (refuse_ok h).elim
      cases h1 : symNumber bind a <;> cases h2 : symNumber bind b <;> cases h3 : symNumber bind c <;> cases h4 : symNumber bind d <;>
        simp only [h1, h2, h3, h4] at h <;> first | exact (refuse_ok h).elim | exact withTab_muts h
    split at h
    · rcases args with _ | ⟨a, _ | _⟩ <;> try exact (refuse_ok h).elim
      cases h1 : symReg ctx bind s a <;> simp only [h1] at h
      · exact (refuse_ok h).elim
      · unfold symHalves at h; split at h
        · exact (withTab_muts h).trans (symDivide_muts s _ _)
        · dsimp only at h; split at h
          · obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; exact withTab_muts h
          · exact withTab_muts h
    split at h
    · rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> try exact (refuse_ok h).elim
      cases h1 : symLane bind s a <;> cases h2 : symLane bind s b <;> cases h3 : symLane bind s c <;> cases h4 : symLane bind s d <;>
        simp only [h1, h2, h3, h4] at h <;> first | exact (refuse_ok h).elim | exact hpure h
    split at h
    · unfold symEach32 at h
      rcases args with _ | ⟨e1, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩ <;> try exact (refuse_ok h).elim
      cases e1 <;> try exact (refuse_ok h).elim
      cases ha : symVec bind s a <;> simp only [ha] at h; · exact (refuse_ok h).elim
      rename_i x
      cases hb : symVec bind s b <;> simp only [hb] at h
      · cases hn : symNumber bind b <;> simp only [hn] at h; · exact (refuse_ok h).elim
        repeat (first | exact (refuse_ok h).elim | exact withTab_muts h | split at h)
      · rename_i y
        split at h; · exact withTab_muts h
        split at h; · exact withTab_muts h
        split at h; · exact withTab_muts h
        split at h
        · split at h; · exact hpure h
          cases ho : orTurns s.terms (x.zip y) <;> simp only [ho] at h
          · exact (refuse_ok h).elim
          · exact withTab_muts h
        · exact (refuse_ok h).elim
    split at h
    · unfold symShuffle at h
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try exact (refuse_ok h).elim
      cases ha : symVec bind s a <;> cases hb : symVec bind s b <;> simp only [ha, hb] at h <;> try exact (refuse_ok h).elim
      rename_i x y
      cases ht : (constWords s.terms y).bind shuffleTurn <;> simp only [ht] at h
      · exact (refuse_ok h).elim
      · exact withTab_muts h
    split at h
    · unfold symSha256 at h
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> try exact (refuse_ok h).elim
      · cases ha : symVec bind s a <;> cases hb : symVec bind s b <;> simp only [ha, hb] at h <;> try exact (refuse_ok h).elim
        repeat (first | exact (refuse_ok h).elim | exact withTab_muts h | split at h)
      · cases ha : symVec bind s a <;> cases hb : symVec bind s b <;> cases hc : symVec bind s c <;> simp only [ha, hb, hc] at h <;> try exact (refuse_ok h).elim
        repeat (first | exact (refuse_ok h).elim | exact withTab_muts h | split at h)
    · unfold symMoved at h
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨i, _ | _⟩⟩⟩ <;> try exact (refuse_ok h).elim
      cases ha : symVec bind s a <;> cases hb : symVec bind s b <;> cases hi : symNumber bind i <;> simp only [ha, hb, hi] at h <;> try exact (refuse_ok h).elim
      repeat (first | exact (refuse_ok h).elim | exact withTab_muts h | exact hpure h | split at h)

theorem symVset_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (bind : Bind) {s s' : Sym} {place v : Expr} {storeClean : Bool}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symStmtC ctx bind s (.vset place v) storeClean items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (base u : Nat) :
    ∃ ρ' st', Carried ctx s0 ρ s ρ' s' st' ∧ execStmt (ctx.contract.perm ctx.pieces s0) bind base u st (.vset place v) = some st' ∧
      st'.rip = st.rip ∧
      MutMarkEffect ctx s0 (ctx.contract.perm ctx.pieces s0) bind (.vset place v) storeClean ρ s st ρ' s' := by
  simp only [symStmtC] at h
  cases place with
  | number _ => exact (refuse_ok h).elim
  | lane _ _ => exact (refuse_ok h).elim
  | name n =>
    dsimp only at h
    split at h
    next hn =>
      split at h
      next hu =>
        have := V.pure_ok h
        injection this with h1 _
        subst h1
        refine ⟨ρ, { st with vec := fun x k => if k < 4 ∨ 16 ≤ x then st.vec x k else u / W32 ^ (16 * x + k) % W32 },
          ⟨Agree.refl _ _, Nat.le_refl _, ?_, ?_⟩, ?_, rfl, Or.inl ⟨fun _ _ _ m => m, fun _ _ _ _ _ hp => by cases hp⟩⟩
        · exact ⟨H.entry, H.data, H.reg, H.small, H.zf, H.cf, H.frame, H.frameW, H.frameB, H.frameRuns, H.facts, H.bytes, H.spec, H.mem, H.wrote,
            ⟨fun x ids hx k hk => by
               obtain ⟨old, ho, rfl⟩ := forgetHigh_lookup hx
               show (if k < 4 ∨ 16 ≤ x then st.vec x k else _) = _
               by_cases low : x < 16
               · rw [ite_eq_left low, List.length_take] at hk
                 have h4 : k < 4 := by omega
                 rw [ite_eq_left (Or.inl h4), ite_eq_left low]
                 simpa only [List.getD, List.getElem?_take_of_lt h4] using H.words.vec x old ho k (by omega)
               · rw [ite_eq_left (Or.inr (by omega)), ite_eq_right low]
                 rw [ite_eq_right low] at hk
                 exact H.words.vec x old ho k hk,
             H.words.intact, H.words.wrote, H.words.spill⟩, H.known, H.range,
            fun x hx => by
              have h16 : 16 ≤ x := by have := (List.mem_filter.mp hx).2; simpa using this
              funext k; simp only [ite_eq_left (Or.inr h16)]
              exact congrFun (H.vecIntact x (List.mem_filter.mp hx).1) k,
            H.muts, H.mutBytes⟩
        · exact ⟨wf.base, wf.reg, wf.zf, wf.cf, wf.frame, wf.frameW, wf.frameB, wf.frameRuns, wf.facts, wf.bytes, wf.spec, wf.wrote,
            ⟨wf.words.table, wf.words.atoms,
             fun x ids hx => by
               obtain ⟨old, ho, rfl⟩ := forgetHigh_lookup hx
               obtain ⟨len, lt⟩ := wf.words.vec x old ho
               split
               · exact ⟨Or.inl (by rw [List.length_take]; omega), fun i m => lt i (List.mem_of_mem_take m)⟩
               · exact ⟨len, lt⟩,
             wf.words.rotrs, wf.words.wrote, wf.words.spill⟩, wf.known, wf.range,
            wf.muts, wf.mutBytes, wf.noMutWrote, wf.noMutWroteW, wf.noMutRange⟩
        · simp [execStmt, hn, hu]
      next => exact (refuse_ok h).elim
    next hn =>
      cases hr : vecOf bind n with
      | none => simp only [hr] at h; exact (refuse_ok h).elim
      | some r =>
        simp only [hr] at h
        obtain ⟨⟨l, s1⟩, r1, e1, h⟩ := V.bind_ok h
        obtain ⟨ρ', c, lanes, hl, lt, dn⟩ := symLanes_sound E bind e1 H wf
        have hmut1 : s1.muts = s.muts := symLanes_muts e1
        dsimp only at h
        split at h
        next hlen =>
          have := V.pure_ok h
          injection this with h1 _
          subst h1
          have len : l.length = 4 := by simpa using hlen
          refine ⟨ρ', setVec st r lanes u, ⟨c.agree, c.mono, ?_, ?_⟩, ?_, rfl, Or.inl ⟨fun _ _ _ m => hmut1 ▸ m, fun _ _ _ _ _ hp => by cases hp⟩⟩
          · exact ⟨c.holds.entry, c.holds.data, c.holds.reg, c.holds.small, c.holds.zf, c.holds.cf, c.holds.frame, c.holds.frameW, c.holds.frameB, c.holds.frameRuns, c.holds.facts, c.holds.bytes,
              c.holds.spec, c.holds.mem, c.holds.wrote,
              ⟨fun x ids hx k hk => by
                 show (if x = r then (if k < 4 then lanes.getD k 0 else _) else st.vec x k) = _
                 rcases lookup_cons_cases hx with ⟨e, e2⟩ | ⟨ne, hx'⟩
                 · have h4 : k < 4 := by simpa only [e2, len] using hk
                   rw [if_pos e, if_pos h4, e2]; exact dn k h4
                 · rw [if_neg ne]; exact c.holds.words.vec x ids hx' k hk,
               c.holds.words.intact, c.holds.words.wrote, c.holds.words.spill⟩, c.holds.known, c.holds.range,
              fun x hx => by
                have hne : x ≠ r := by have := (List.mem_filter.mp hx).2; simpa using this
                funext k; simp only [setVec, ite_eq_right hne]
                exact congrFun (c.holds.vecIntact x (List.mem_filter.mp hx).1) k,
              c.holds.muts, c.holds.mutBytes⟩
          · exact ⟨c.wf.base, c.wf.reg, c.wf.zf, c.wf.cf, c.wf.frame, c.wf.frameW, c.wf.frameB, c.wf.frameRuns, c.wf.facts, c.wf.bytes, c.wf.spec, c.wf.wrote,
              ⟨c.wf.words.table, c.wf.words.atoms,
               fun x ids hx => by
                 rcases lookup_cons_cases hx with ⟨e, e2⟩ | ⟨ne, hx'⟩
                 · rw [e2]; exact ⟨Or.inl len, lt⟩
                 · exact c.wf.words.vec x ids hx',
               c.wf.words.rotrs, c.wf.words.wrote, c.wf.words.spill⟩, c.wf.known, c.wf.range,
              c.wf.muts, c.wf.mutBytes, c.wf.noMutWrote, c.wf.noMutWroteW, c.wf.noMutRange⟩
          · simp [execStmt, hn, hr, hl]
        next => exact (refuse_ok h).elim
  | call f args =>
    have hnone : ∀ {p : Prop},
        (if (f == "mem128") = true then
          match symVec bind s v, (none : Option Row) with
          | some l, some addr => symStoreWords ctx s addr l 4
          | _, _ => refuse "a store of a vector register whose words are not known, or at an address that is not a register and a number"
        else if (f == "mem128a") = true then
          match symVec bind s v, (none : Option Row) with
          | some l, some addr =>
            if isAligned ctx.contract addr 16 = true then symStoreWords ctx s addr l 4
            else refuse "the aligned 16-byte store's address is not known to be 16-byte aligned"
          | _, _ => refuse "a store of a vector register whose words are not known, or at an address that is not a register and a number"
        else refuse "a store of a vector register of a form that is not read") items = .ok (s', rest) → p := by
      intro p hh
      split at hh
      · cases hv : symVec bind s v <;> simp only [hv] at hh <;> exact (refuse_ok hh).elim
      · split at hh
        · cases hv : symVec bind s v <;> simp only [hv] at hh <;> exact (refuse_ok hh).elim
        · exact (refuse_ok hh).elim
    have hrun : ∀ {args : List Expr} {addr : Row} {vs : List Nat} {a_nat : Nat},
        values (ctx.contract.perm ctx.pieces s0) bind st args = some vs →
        sumList vs % M64 = a_nat →
        (isAligned ctx.contract addr 16 = true → a_nat % 16 = 0) →
        (∀ A : Nat, (A : Int) = ev ρ addr → A < M64 → a_nat = A) →
        (if (f == "mem128") = true then
          match symVec bind s v, (some addr : Option Row) with
          | some l, some addr => symStoreWords ctx s addr l 4
          | _, _ => refuse "a store of a vector register whose words are not known, or at an address that is not a register and a number"
        else if (f == "mem128a") = true then
          match symVec bind s v, (some addr : Option Row) with
          | some l, some addr =>
            if isAligned ctx.contract addr 16 = true then symStoreWords ctx s addr l 4
            else refuse "the aligned 16-byte store's address is not known to be 16-byte aligned"
          | _, _ => refuse "a store of a vector register whose words are not known, or at an address that is not a register and a number"
        else refuse "a store of a vector register of a form that is not read") items = .ok (s', rest) →
        ∃ ρ' st', Carried ctx s0 ρ s ρ' s' st' ∧
          execStmt (ctx.contract.perm ctx.pieces s0) bind base u st (.vset (.call f args) v) = some st' ∧ st'.rip = st.rip ∧
          MutMarkEffect ctx s0 (ctx.contract.perm ctx.pieces s0) bind (.vset (.call f args) v) storeClean ρ s st ρ' s' := by
      intro args addr vs a_nat hvs hsum halign ha hh
      split at hh
      next hf =>
        simp only [beq_iff_eq] at hf; subst f
        cases hl : symVec bind s v <;> simp only [hl] at hh
        · exact (refuse_ok hh).elim
        rename_i l
        obtain ⟨rv, _, lt, hv, hd⟩ := symVec_sound H wf hl
        let lanes := [st.vec rv 0, st.vec rv 1, st.vec rv 2, st.vec rv 3]
        obtain ⟨al, hsub, hdisj, c⟩ := symStoreWords_sound (lanes := lanes) E H wf (by decide) hh ha rfl lt (fun j hj => by
          simp only [lanes, vec4_getD hj, hd j hj])
        refine ⟨ρ, _, c, ?_, rfl, Or.inl ⟨hsub, fun f' args' v' vs' sz hp hw hvs' k' mv bc base' n' mm hloc' => by
          simp only [stmtParts, Option.some.injEq, Prod.mk.injEq, Expr.call.injEq] at hp
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
          simp only [placeWidth, Option.some.injEq] at hw; subst sz
          rw [hvs] at hvs'; injection hvs' with hvs'; subst vs'
          rw [hsum]; exact hdisj k' mv bc base' n' mm hloc'⟩⟩
        simp [execStmt, hvs, hv, hsum, al, storeWords, lanes]
      next =>
        split at hh
        next hf =>
          simp only [beq_iff_eq] at hf; subst f
          cases hl : symVec bind s v <;> simp only [hl] at hh
          · exact (refuse_ok hh).elim
          rename_i l
          split at hh
          next hal =>
            obtain ⟨rv, _, lt, hv, hd⟩ := symVec_sound H wf hl
            let lanes := [st.vec rv 0, st.vec rv 1, st.vec rv 2, st.vec rv 3]
            obtain ⟨al, hsub, hdisj, c⟩ := symStoreWords_sound (lanes := lanes) E H wf (by decide) hh ha rfl lt (fun j hj => by
              simp only [lanes, vec4_getD hj, hd j hj])
            have ha16 : a_nat % 16 = 0 := halign hal
            refine ⟨ρ, _, c, ?_, rfl, Or.inl ⟨hsub, fun f' args' v' vs' sz hp hw hvs' k' mv bc base' n' mm hloc' => by
              simp only [stmtParts, Option.some.injEq, Prod.mk.injEq, Expr.call.injEq] at hp
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
              simp only [placeWidth, Option.some.injEq] at hw; subst sz
              rw [hvs] at hvs'; injection hvs' with hvs'; subst vs'
              rw [hsum]; exact hdisj k' mv bc base' n' mm hloc'⟩⟩
            simp [execStmt, hvs, hv, hsum, ha16, al, storeWords, lanes]
          next => exact (refuse_ok hh).elim
        next => exact (refuse_ok hh).elim
    rcases args with _ | ⟨b, _ | ⟨n, _ | ⟨c', more⟩⟩⟩
    · dsimp only at h; exact hnone h
    · dsimp only at h; exact hnone h
    · dsimp only at h
      cases hx : symReg ctx bind s b <;> cases hk : symNumber bind n <;> simp only [hx, hk, Option.bind, Option.map] at h
      · exact hnone h
      · exact hnone h
      · exact hnone h
      · rename_i x k
        obtain ⟨xb, vs, ha⟩ := wordAddress_sound E H wf hx hk
        exact hrun vs (by simp [sumList])
          (fun hal => by
            obtain ⟨xb', vs', h16, _⟩ := wordAddress_align E H wf hx hk hal (Or.inl rfl)
            have : xb' = xb := (List.cons.inj (Option.some.inj (vs'.symm.trans vs))).1
            subst this; exact h16)
          ha h
    · cases more with
      | cons _ _ => simp only at h; exact hnone h
      | nil =>
        cases c' with
        | name _ | lane _ _ | call _ _ => simp only at h; exact hnone h
        | number d =>
          dsimp only at h
          cases hx : symReg ctx bind s b <;> cases hk : symNumber bind n <;> simp only [hx, hk, Option.bind, Option.map] at h
          · exact hnone h
          · exact hnone h
          · exact hnone h
          · rename_i x k
            obtain ⟨xb, vs, h16, ha⟩ := wordAddress3_align (d := d) E H wf hx hk
            exact hrun vs (by simp [sumList, Nat.add_assoc]) h16 ha h

end Ode
