import SoundStep
import SoundMade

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
  rotrs : ∀ (j a n : Nat), T[j]? = some (Node.shift .rotr a n) → n ≤ 32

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
    (m : Made inp ρ t.list (intern n t).2.list (intern n t).1 v) (ha : ∀ r, n = .atom r → bounded nv r) (hr : ∀ a k, n = .shift .rotr a k → k ≤ 32) :
    Step inp ρ nv t.list (intern n t).2.list (intern n t).1 v :=
  ⟨m.ext,
   ⟨m.wf,
    fun j r h => intern_keeps (P := fun m => ∀ r, m = .atom r → bounded nv r) (fun j m hj r e => ok.atoms j r (e ▸ hj)) ha j _ h r rfl,
    fun j a k h => intern_keeps (P := fun m => ∀ a k, m = .shift .rotr a k → k ≤ 32) (fun j m hj a k e => ok.rotrs j a k (e ▸ hj)) hr j _ h a k rfl⟩,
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
    | bin _ _ _ _ | held _ _ _ | div _ _ _ | word32 _ _ | rotr _ _ _ =>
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
    | bin _ _ _ _ | held _ _ _ | div _ _ _ | word32 _ _ | rotr _ _ _ =>
      simp only [knownVarTerm] at h
      exact List.mem_cons_of_mem _ (knownVarTerm_mem h)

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
        obtain ⟨⟨⟨hc, hm0⟩, hm⟩, _⟩ := hc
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
    | bin _ _ _ _ | held _ _ _ | word32 _ _ | rotr _ _ _ | termVal _ _ =>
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
    exact wSum_step (inpOf_lt ctx s0) ok ts_lt
  next =>
    have s1 := wAtom_step (inp := inpOf ctx s0) (ρ := ρ) (t := t) ok hbRem
    have s2 := wSum_step (ρ := ρ) (xs := mergeAdd [((wAtom rest t).1, 1)] ts)
      (inpOf_lt ctx s0) s1.ok (by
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
  step_of_made ok (wBinComm_made (op := .xor) (fun x y => Nat.xor_comm y x) (t' := (wXor a b t).2) (i := (wXor a b t).1) rfl ok.wf ha hb) (fun r e => by cases e) (fun a k e => by cases e)

theorem wMul_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {a b : Nat} (ok : TableOk nv t.list)
    (ha : a < t.list.length) (hb : b < t.list.length) :
    Step inp ρ nv t.list (wMul a b t).2.list (wMul a b t).1 (den inp ρ t.list a * den inp ρ t.list b % W32) :=
  step_of_made ok (wBinComm_made (op := .mul) (fun x y => by simp [Nat.mul_comm]) (t' := (wMul a b t).2) (i := (wMul a b t).1) rfl ok.wf ha hb) (fun r e => by cases e) (fun a k e => by cases e)

theorem wAnd_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {a b : Nat} (ok : TableOk nv t.list)
    (ha : a < t.list.length) (hb : b < t.list.length) :
    Step inp ρ nv t.list (wAnd a b t).2.list (wAnd a b t).1 (den inp ρ t.list a &&& den inp ρ t.list b) :=
  step_of_made ok (wBinComm_made (op := .band) (fun x y => Nat.and_comm y x) (t' := (wAnd a b t).2) (i := (wAnd a b t).1) rfl ok.wf ha hb) (fun r e => by cases e) (fun a k e => by cases e)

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
      (made (inp := inp) (ρ := ρ) (n := .bin .ult a b) (t := t) (t' := (intern (.bin .ult a b) t).2) (i := (intern (.bin .ult a b) t).1) rfl ok.wf (by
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

theorem wRotr_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {a n : Nat} (ok : TableOk nv t.list)
    (ha : a < t.list.length) (hn : n ≤ 32) :
    Step inp ρ nv t.list (wRotr a n t).2.list (wRotr a n t).1 (rotr (den inp ρ t.list a) n) :=
  step_of_made ok (wShift_made (op := .rotr) (t' := (wRotr a n t).2) (i := (wRotr a n t).1) rfl ok.wf ha) (fun r e => by cases e)
    (fun a k e => by injection e with _ _ e; rw [← e]; exact hn)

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
  ⟨H.entry, H.reg, H.small, H.zf, H.cf, H.facts, H.spans, H.spec, H.mem,
   ⟨fun x ids hx k hk => by
      have lt := (wf.words.vec x ids hx).2
      have eq : ids.getD k 0 = ids[k] := by simp [List.getD, List.getElem?_eq_getElem hk]
      show st.vec x k = den (inpOf ctx s0) ρ t'.list (ids.getD k 0)
      rw [den_ext wf.words.table e (by rw [eq]; exact lt _ (List.getElem_mem hk))]
      exact H.words.vec x ids hx k hk⟩,
   fun k m => Known.holds_mono (wf.known k m) (Agree.refl _ _) wf.words.table wf.words.atoms e (H.known k m),
   H.pieces.mono wf.pieces (Agree.refl _ _) wf.words.table wf.words.atoms e, H.vecIntact, H.choices⟩

theorem WF.terms {s : Sym} (wf : WF ctx s) {t' : Tab} (e : Ext s.terms t'.list) (ok : TableOk s.nvars t'.list) : WF ctx { s with tab := t' } :=
  ⟨wf.regs, wf.reg, wf.zf, wf.cf, wf.facts, wf.spans, wf.spec,
   ⟨ok.wf, ok.atoms, fun x ids h => ⟨(wf.words.vec x ids h).1, fun i mi => Nat.lt_of_lt_of_le ((wf.words.vec x ids h).2 i mi) e.le⟩, ok.rotrs⟩,
   fun k m => Known.wf_mono (Nat.le_refl _) e.le (wf.known k m), fun p hp => (wf.pieces p hp).wf_mono (Nat.le_refl _) e.le, wf.choices⟩

theorem Carried.terms {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {t' : Tab} (e : Ext s.terms t'.list) (ok : TableOk s.nvars t'.list) : Carried ctx s0 ρ s ρ { s with tab := t' } st :=
  ⟨Agree.refl _ _, Nat.le_refl _, H.terms wf e, wf.terms e ok, e⟩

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
  rcases h with (rfl | rfl) | rfl <;> decide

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
    ∃ xa, value (ctx.contract.perm s0) bind st e = some xa ∧ xa < M64 ∧ (xa : Int) = ev ρ x ∧ bounded s.nvars x := by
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
    ∃ xb, values (ctx.contract.perm s0) bind st [b, n] = some [xb, k.toNat] ∧
      ∀ A : Nat, (A : Int) = ev ρ (Lin.add (signed x) (signed (Lin.const k))) → A < M64 → (xb + k.toNat) % M64 = A := by
  obtain ⟨xb, vb, xb_lt, xb_ev, _⟩ := symReg_sound E H wf hx
  obtain ⟨k0, k_lt, vn, _⟩ := symNumber_sound (perm := ctx.contract.perm s0) (st := st) hk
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
    ∃ vs, values (ctx.contract.perm s0) bind st args = some vs ∧ bounded s.nvars addr ∧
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
    obtain ⟨k0, k_lt, vn, _⟩ := symNumber_sound (perm := ctx.contract.perm s0) (st := st) hk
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

/-- The terms for a load stand for the words in memory when those bytes still have their entry values. -/
theorem loadWords_terms {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {r c width : Nat} {word : Nat → Tab → Nat × Tab} (hw : ∀ k T, Ext s.terms T.list → TableOk s.nvars T.list → Step (inpOf ctx s0) ρ s.nvars T.list (word k T).2.list (word k T).1 (inpOf ctx s0 r k))
    (hmem : ∀ k, k < 4 * width → st.mem (s0.reg r + c + k) = s0.mem (s0.reg r + c + k)) (hc : c % 4 = 0) :
    let made := termsOf word ((List.range width).map (c / 4 + ·)) s.tab
    Carried ctx s0 ρ s ρ { s with tab := made.2 } st ∧ made.1.length = width ∧
    (∀ i ∈ made.1, i < made.2.list.length) ∧
    ∀ k, k < width → load st.mem (s0.reg r + c + 4 * k) 4 = den (inpOf ctx s0) ρ made.2.list (made.1.getD k 0) := by
  dsimp only
  obtain ⟨e, ok, len, lt, dn⟩ := termsOf_step (mk := word) (val := inpOf ctx s0 r)
    (inp := inpOf ctx s0) (ρ := ρ) (nv := s.nvars) (T0 := s.terms) ((List.range width).map (c / 4 + ·)) s.tab
    (fun k _ T eT okT => hw k T eT okT) (Ext.refl _) wf.words.ok
  refine ⟨Carried.terms H wf e ok, by simpa using len, lt, ?_⟩
  intro k hk
  rw [dn k (by simpa using hk)]
  simp only [List.getElem_map, List.getElem_range]
  unfold inpOf
  have e4 : 4 * (c / 4 + k) = c + 4 * k := by omega
  simp only [e4]
  rw [← Nat.add_assoc]
  apply load_congr
  intro y hy1 hy2
  have := hmem (y - (s0.reg r + c)) (by omega)
  have ey : s0.reg r + c + (y - (s0.reg r + c)) = y := by omega
  rw [ey] at this; exact this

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

theorem wordBytes_eq_range :
    ∀ (ws : List Nat),
      wordBytes ws = (List.range (ws.length * 4)).map fun k =>
        Val.int ((ws.getD (k / 4) 0) / 256 ^ (k % 4) % 256 : Nat)
  | [] => rfl
  | w :: rest => by
    rw [wordBytes, wordBytes_eq_range rest]
    have h4 : (w :: rest).length * 4 = 4 + rest.length * 4 := by simp [Nat.add_mul, Nat.add_comm]
    rw [h4, List.range_add, List.map_append]
    have hhead : (List.range 4).map (fun k => Val.int (((w :: rest).getD (k / 4) 0) / 256 ^ (k % 4) % 256 : Nat)) =
        [.int (w % 256 : Nat), .int (w / 256 % 256 : Nat), .int (w / 65536 % 256 : Nat), .int (w / 16777216 % 256 : Nat)] := by
      simp [List.range_succ, List.getD]
    rw [hhead, List.map_map]
    simp only [List.cons_append, List.nil_append]
    congr 4
    refine List.map_congr_left fun k _ => ?_
    show Val.int ((rest.getD (k / 4) 0) / 256 ^ (k % 4) % 256 : Nat) =
         Val.int (((w :: rest).getD ((4 + k) / 4) 0) / 256 ^ ((4 + k) % 4) % 256 : Nat)
    have hd : (4 + k) / 4 = k / 4 + 1 := by omega
    have hm : (4 + k) % 4 = k % 4 := by omega
    rw [hd, hm]; rfl

theorem loadN_digit {f : Nat → Nat} {o : Nat} (h : ∀ j, j < 4 → f (o + j) < 256) {b : Nat} (hb : b < 4) : loadN f o 4 / 256 ^ b % 256 = f (o + b) := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  simp only [loadN, Nat.add_assoc, Nat.add_zero, Nat.reduceAdd] at *
  rcases lt4 hb with rfl | rfl | rfl | rfl <;> simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one, Nat.reducePow] <;> omega

/-- An array is the bytes of the words that are read from it. -/
theorem bytes_of_words {bs ds : List Nat} (hlen : bs.length = 4 * ds.length) (small : ∀ b ∈ bs, b < 256)
    (h : ∀ k, k < ds.length → ds.getD k 0 = loadN (fun k => bs.getD k 0) (4 * k) 4) : Val.bytes bs = .list (wordBytes ds) := by
  rw [wordBytes_eq_range, Val.bytes]; congr 1
  refine List.ext_getElem (by simp only [List.length_map, List.length_range]; omega) fun k h1 h2 => ?_
  have hk : k < bs.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range]
  have at_ : ∀ j, j < bs.length → bs.getD j 0 < 256 := fun j hj => by rw [getD_of_lt bs 0 hj]; exact small _ (List.getElem_mem hj)
  rw [h (k / 4) (by omega), loadN_digit (fun j hj => at_ _ (by omega)) (Nat.mod_lt _ (by decide)), show 4 * (k / 4) + k % 4 = k by omega, getD_of_lt bs 0 hk]

/-! ### An array by its words -/

section Words
variable {ctx : Ctx} {s0 : State} {st : State}

/-- A word of an array as it was at entry: what was read there before, or a word of the table. -/
theorem Sym.entryWord_step {s : Sym} {ρ : Nat → Int} {src : SVal} {n b k : Nat} {f : Nat → Nat} {T : Tab} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hs : SpanSource ctx s0 ρ src n f) (hf : ∀ j, j < n → f j = (s0.mem (s0.reg b + j)).val) (e : Ext s.terms T.list) (ok : TableOk s.nvars T.list) :
    Step (inpOf ctx s0) ρ s.nvars T.list (s.entryWord src b k T).2.list (s.entryWord src b k T).1 (inpOf ctx s0 b k) := by
  unfold Sym.entryWord
  split
  · next r hr =>
    obtain ⟨br, _, hin, er⟩ := readBefore_sound H wf hs 2 (by omega) hr
    have S := wAtomK_step_of H wf e ok br
    rw [ev_const] at hin er
    have at_ : (4 * (k : Int)).toNat = 4 * k := by omega
    rw [at_, loadN_congr (g := fun j => (s0.mem (s0.reg b + j)).val) _ fun j hj => hf _ (by omega), loadN_shift] at er
    have small := load_lt s0.mem (s0.reg b + 4 * k) (2 ^ 2)
    have : (ev ρ r % W32i).toNat = inpOf ctx s0 b k := by
      rw [er]; unfold inpOf W32i; simp only [Nat.reducePow] at small ⊢; omega
    rw [this] at S; exact S
  · exact input_step ok

/-- The words of a value: each is the read of its four bytes. -/
theorem Sym.valueWords_sound {v : SVal} {n : Nat} {f : Nat → Nat} : ∀ (m k : Nat) {s : Sym} {ρ : Nat → Int}, Holds ctx s0 ρ s st → WF ctx s → v.bounded s.nvars →
    SpanSource ctx s0 ρ v n f → 4 * (k + m) ≤ n →
    ∃ ρ', Carried ctx s0 ρ s ρ' (Sym.valueWords v m k s).2 st ∧ Ext s.terms (Sym.valueWords v m k s).2.terms ∧ (Sym.valueWords v m k s).1.length = m ∧
      (∀ i ∈ (Sym.valueWords v m k s).1, i < (Sym.valueWords v m k s).2.terms.length) ∧
      ∀ j, j < m → den (inpOf ctx s0) ρ' (Sym.valueWords v m k s).2.terms ((Sym.valueWords v m k s).1.getD j 0) = loadN f (4 * (k + j)) 4
  | 0, _, s, ρ, H, wf, _, _, _ => ⟨ρ, Carried.here H wf, Ext.refl _, rfl, (fun _ h => nomatch h), fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | m + 1, k, s, ρ, H, wf, bv, hs, hn => by
    have read : ∃ (r : Row) (s1 : Sym) (ρ1 : Nat → Int), Sym.valueWords v (m + 1) k s =
          (let made := wAtomK s1.known r s1.tab; let more := Sym.valueWords v m (k + 1) { s1 with tab := made.2 }; (made.1 :: more.1, more.2)) ∧
        Carried ctx s0 ρ s ρ1 s1 st ∧ s1.tab = s.tab ∧ bounded s1.nvars r ∧ ev ρ1 r = (loadN f (4 * k) 4 : Int) := by
      have at_ : (4 * (k : Int)).toNat = 4 * k := by omega
      cases hr : s.readBefore v 2 (Lin.const (4 * (k : Int))) with
      | some r =>
        obtain ⟨br, _, _, er⟩ := readBefore_sound H wf hs 2 (by omega) hr
        rw [ev_const, at_] at er
        exact ⟨r, s, ρ, by rw [Sym.valueWords, hr], Carried.here H wf, rfl, br, er⟩
      | none =>
        obtain ⟨ρ1, c, lt, er⟩ := span_sound (o := Lin.const (4 * (k : Int))) (w := 4) H wf bv (bounded_const _ _) hs (by rw [ev_const]; omega) (by rw [ev_const]; omega) rfl
        rw [ev_const, at_] at er
        have same : (s.span v (Lin.const (4 * (k : Int))) 4).2.tab = s.tab := by unfold Sym.span; split <;> rfl
        exact ⟨_, _, ρ1, by rw [Sym.valueWords, hr], c, same, bounded_var lt, by rw [ev_var]; exact er⟩
    obtain ⟨r, s1, ρ1, e, c1, t1, br, er⟩ := read
    rw [e]; dsimp only
    have S := wAtomK_step_of (t := s1.tab) c1.holds c1.wf (Ext.refl _) c1.wf.words.ok br
    have c2 := c1.then (Carried.terms c1.holds c1.wf S.ext S.ok)
    have e1 : Ext s.terms (wAtomK s1.known r s1.tab).2.list := by have := S.ext; rw [show s1.tab.list = s.terms by rw [t1]] at this; exact this
    obtain ⟨ρ3, c3, e3, len, lt3, d3⟩ := Sym.valueWords_sound m (k + 1) c2.holds c2.wf (SVal.bounded_mono c2.mono bv) (hs.agree bv c2.agree) (by omega)
    refine ⟨ρ3, c2.then c3, e1.trans e3, congrArg (· + 1) len, fun i hi => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact Nat.lt_of_lt_of_le S.lt e3.le
      · exact lt3 i hi
    · cases j with
      | succ j => rw [List.getD_cons_succ, d3 j (Nat.lt_of_succ_lt_succ hj), show k + 1 + j = k + (j + 1) by omega]
      | zero =>
        have small := loadN_lt f (4 * k) 4 fun i hi => hs.byte_lt (show 4 * k + i < n by omega)
        rw [List.getD_cons_zero, den_mono c2.wf.words.table c2.wf.words.atoms c3.agree e3 S.lt]
        show den _ ρ1 (wAtomK s1.known r s1.tab).2.list _ = _
        rw [S.den, er, Nat.add_zero]; unfold W32i; simp only [Nat.reducePow] at small; omega

/-- The state has grown, and `k` is the value `v` as a key. -/
def HeldAs (ctx : Ctx) (s0 : State) (st : State) (ρ : Nat → Int) (s : Sym) (v : SVal) (k : Key) (s' : Sym) : Prop :=
  ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ Ext s.terms s'.terms ∧ k.wf s'.nvars s'.terms.length ∧ k.val ctx s0 ρ' s'.terms = semv ctx s0 ρ v

theorem SVal.key?_sound {v : SVal} {k : Key} {s : Sym} {ρ : Nat → Int} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (bv : v.bounded s.nvars) (hv : v.valid ctx s0 ρ) (h : v.key? ctx = some k) :
    k.wf s.nvars s.terms.length ∧ k.val ctx s0 ρ s.terms = semv ctx s0 ρ v := by
  cases v with
  | lin r => injection h with h; subst h; exact ⟨bv, rfl⟩
  | region j =>
    obtain ⟨⟨b, l⟩, hr, h⟩ := Option.map_eq_some_iff.mp h; subst h
    have m := List.mem_of_getElem? hr
    have el := RegionLen.ev_row (ctx := ctx) (s0 := s0) (ρ := ρ) H.entry l (regions_lt m).2
    refine ⟨⟨bounded_const _ _, RegionLen.row_bounded wf.regs l (regions_lt m).2⟩, ?_⟩
    · simp only [Key.val, semv, hr, el, ev_const, Int.toNat_natCast, Int.toNat_zero, Nat.add_zero, runBytes, Val.bytes, List.map_map]; rfl
  | slice j off len =>
    obtain ⟨⟨b, l⟩, hr, h⟩ := Option.map_eq_some_iff.mp h; subst h
    exact ⟨bv, by simp only [Key.val, semv, hr, sliceBytes, Val.bytes, List.map_map]; rfl⟩
  | inRun w =>
    obtain ⟨⟨x, b, n⟩, hr, h⟩ := Option.map_eq_some_iff.mp h; subst h
    have lt : ∀ r w, n = .reg r w → r < ctx.nreg := fun r _ e => outs_reg_lt (List.mem_of_getElem? hr) e
    exact ⟨⟨bounded_const _ _, RegionLen.row_bounded wf.regs n lt⟩,
      by simp only [Key.val, semv, hr, RegionLen.ev_row H.entry n lt, ev_const, Int.toNat_natCast, Int.toNat_zero, Nat.add_zero, Val.bytes, List.map_map]; rfl⟩
  | inSlice w off len =>
    obtain ⟨⟨x, b, l⟩, hr, h⟩ := Option.map_eq_some_iff.mp h; subst h
    exact ⟨bv, by simp only [Key.val, semv, hr, sliceBytes, Val.bytes, List.map_map]; rfl⟩
  | _ => cases h

theorem holdAll_sound {one : SVal → Sym → Option (Key × Sym)}
    (h1 : ∀ {v s k s' ρ}, one v s = some (k, s') → Holds ctx s0 ρ s st → WF ctx s → v.bounded s.nvars → v.valid ctx s0 ρ → HeldAs ctx s0 st ρ s v k s') :
    ∀ {vs : List SVal} {s s' : Sym} {ks : List Key} {ρ : Nat → Int}, holdAll one vs s = some (ks, s') → Holds ctx s0 ρ s st → WF ctx s → (∀ v ∈ vs, v.bounded s.nvars) → (∀ v ∈ vs, v.valid ctx s0 ρ) →
      ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ Ext s.terms s'.terms ∧ (∀ k ∈ ks, k.wf s'.nvars s'.terms.length) ∧ ks.map (Key.val ctx s0 ρ' s'.terms) = vs.map (semv ctx s0 ρ)
  | [], s, _, _, ρ, h, H, wf, _, _ => by injection h with h; injection h with h1 h2; subst h1 h2; exact ⟨ρ, Carried.here H wf, Ext.refl _, (fun _ h => nomatch h), rfl⟩
  | v :: vs, s, s', ks, ρ, h, H, wf, bv, hv => by
    obtain ⟨⟨k, s1⟩, e1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ks', s2⟩, e2, h⟩ := Option.map_eq_some_iff.mp h
    injection h with h1' h2'; subst h1' h2'
    obtain ⟨ρ1, c1, x1, w1, v1⟩ := h1 e1 H wf (bv v (List.mem_cons_self ..)) (hv v (List.mem_cons_self ..))
    have bv' : ∀ u ∈ vs, u.bounded s.nvars := fun u m => bv u (List.mem_cons_of_mem _ m)
    obtain ⟨ρ2, c2, x2, w2, v2⟩ := holdAll_sound h1 e2 c1.holds c1.wf (fun u m => SVal.bounded_mono c1.mono (bv' u m))
      (fun u m => (SVal.valid_agree (bv' u m) c1.agree).mp (hv u (List.mem_cons_of_mem _ m)))
    refine ⟨ρ2, c1.then c2, x1.trans x2, fun q hq => ?_, ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact Key.wf_mono c2.mono x2.le w1
      · exact w2 q hq
    · rw [List.map_cons, List.map_cons, v2, Key.val_mono w1 c2.agree c1.wf.words.table c1.wf.words.atoms x2, v1]
      congr 1
      exact List.map_congr_left fun u m => (semv_agree (bv' u m) c1.agree).symm

theorem rowsOf_spec {vs : List SVal} : ∀ {rows : List Row}, rowsOf vs = some rows → vs = rows.map .lin := by
  induction vs with
  | nil => intro _ h; injection h with h; subst h; rfl
  | cons v vs ih =>
    intro rows h
    cases v with
    | lin r => obtain ⟨rs, h', e⟩ := Option.map_eq_some_iff.mp h; subst e; rw [ih h']; rfl
    | _ => cases h

theorem Sym.holdWords_sound :
    ∀ {fuel : Nat} {v : SVal} {s s' : Sym} {k : Key} {ρ : Nat → Int}, Sym.holdWords ctx fuel v s = some (k, s') → Holds ctx s0 ρ s st → WF ctx s → v.bounded s.nvars → v.valid ctx s0 ρ →
      HeldAs ctx s0 st ρ s v k s' := by
  have easy {v : SVal} {s s' : Sym} {k : Key} {ρ : Nat → Int} (h : (v.key? ctx).map (·, s) = some (k, s')) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (bv : v.bounded s.nvars)
      (hv : v.valid ctx s0 ρ) : HeldAs ctx s0 st ρ s v k s' := by
    obtain ⟨k', hk, h⟩ := Option.map_eq_some_iff.mp h; injection h with h1 h2; subst h1 h2
    exact ⟨ρ, Carried.here H wf, Ext.refl _, SVal.key?_sound H wf bv hv hk⟩
  intro fuel
  induction fuel with
  | zero => intro v s s' k ρ h H wf bv hv; exact easy h H wf bv hv
  | succ fuel ih =>
    intro v s s' k ρ h H wf bv hv
    unfold Sym.holdWords at h
    split at h
    · next vs n =>
      split at h
      · cases h
      · next hn =>
        have hn : vs.length = n := by simpa using hn
        obtain ⟨rows, hr, h⟩ := Option.map_eq_some_iff.mp h; injection h with h1 h2; subst h1 h2
        have hvs := rowsOf_spec hr
        have br : ∀ r ∈ rows, bounded s.nvars r := fun r m => by
          have := SVal.boundedList_iff.mp (SVal.boundedList_iff.mp bv (.items vs) (List.mem_singleton_self _)) (.lin r) (by rw [hvs]; exact List.mem_map_of_mem m)
          exact this
        obtain ⟨x, ok, len, lt, d⟩ := termsOf_step (mk := wAtomK s.known) (val := fun r => (ev ρ r % W32i).toNat) (inp := inpOf ctx s0) (ρ := ρ) (nv := s.nvars) (T0 := s.terms) rows s.tab
          (fun r m T e okT => wAtomK_step_of H wf e okT (br r m)) (Ext.refl _) wf.words.ok
        refine ⟨ρ, Carried.terms H wf x ok, x, lt, ?_⟩
        have hlen : rows.length = n := by rw [← hn, hvs, List.length_map]
        obtain ⟨bs, blen, small, hs⟩ := SVal.mut_bytes (ctx := ctx) (s0 := s0) (ρ := ρ) (mv := .made ["a"] [.items vs] "x" (.index (.name "a") (.name "x")) n 4) rfl hv
        rw [hs]
        refine (bytes_of_words (by rw [List.length_map, len, hlen]; omega) small fun q hq => ?_).symm
        have hq : q < rows.length := by simpa [len] using hq
        rw [getD_of_lt _ 0 (by simpa [len] using hq), List.getElem_map]
        have dq := d q hq
        rw [getD_of_lt _ 0 (by rw [len]; exact hq)] at dq
        show den _ ρ (termsOf (wAtomK s.known) rows s.tab).2.list _ = _
        rw [dq]
        simp only [SVal.valid] at hv
        obtain ⟨w, wlt, hw⟩ := hv.2.2 q (by omega)
        have hw' := thing_value.mp (show Value ctx.defs [("x", .int (q : Int)), ("a", .list (semvList ctx s0 ρ vs))] (.index (.name "a") (.name "x")) (.int w) from hw)
        have ew : ev ρ rows[q] = w := by
          rw [semvList_eq, hvs, List.map_map, List.getElem?_map, List.getElem?_eq_getElem hq] at hw'
          injection hw' with hw'; injection hw'
        have bytes : ∀ j, j < 4 → bs.getD (4 * q + j) 0 = w / 256 ^ j % 256 := fun j hj => by
          have := madeBytes_get (n := n) (eb := 4) hw (by omega) hj
          have e := Val.bytes_inj (hs.symm.trans (show semv ctx s0 ρ _ = .bytes (madeBytes ctx.defs _ "x" _ n 4) from rfl))
          rw [e, List.getD, show 4 * q + j = q * 4 + j by omega]
          first | (rw [this]; rfl) | (rw [show q * 4 + j = 4 * q + j by omega, this]; rfl)
        have b0 := bytes 0 (by omega); have b1 := bytes 1 (by omega); have b2 := bytes 2 (by omega); have b3 := bytes 3 (by omega)
        simp only [loadN, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at b0 ⊢
        rw [b0, b1, b2, b3, ew]; unfold W32i
        simp only [Nat.reducePow, Nat.pow_zero, Nat.div_one] at wlt ⊢; omega
    · next n f vs =>
      split at h
      · cases h
      · next hn =>
        have hn : n % 4 = 0 := by simp at hn; exact hn.1
        have hvc := hv
        simp only [SVal.valid] at hvc
        obtain ⟨vargs, hfd⟩ := hvc
        cases hd : findDef ctx.defs f with
        | none => simp [hd] at hfd
        | some d =>
        simp only [hd] at hfd
        obtain ⟨plen, bs, blen, small, hval⟩ := hfd
        have hs : semv ctx s0 ρ (.mutCall n f vs) = .bytes bs := by simp only [semv, mutCallBytes_eq hd hval]
        have src : SpanSource ctx s0 ρ (.mutCall n f vs) n (fun k => bs.getD k 0) := ⟨bs, rfl, hv, hs, blen, small, rfl⟩
        obtain ⟨ρ1, c1, x1, len, lt, dn⟩ := Sym.valueWords_sound (n / 4) 0 H wf bv src (by omega)
        dsimp only at h
        generalize Sym.valueWords (.mutCall n f vs) (n / 4) 0 s = q at h c1 x1 len lt dn
        obtain ⟨ids, s1⟩ := q
        dsimp only at h c1 x1 len lt dn
        have words : (Key.wbytes ids).val ctx s0 ρ1 s1.terms = semv ctx s0 ρ (.mutCall n f vs) := by
          rw [hs]
          refine (bytes_of_words (by rw [List.length_map, len]; omega) small fun q hq => ?_).symm
          have hq : q < n / 4 := by simpa [len] using hq
          rw [getD_of_lt _ 0 (by simpa [len] using hq), List.getElem_map]
          have := dn q hq
          rw [getD_of_lt _ 0 (by rw [len]; exact hq), Nat.zero_add] at this; exact this
        have known : HeldAs ctx s0 st ρ s (.mutCall n f vs) (.wbytes ids) s1 := ⟨ρ1, c1, x1, lt, words⟩
        split at h
        · injection h with h; injection h with h1 h2; subst h1 h2; exact known
        · split at h
          · next ks s2 e =>
            injection h with h; injection h with h1 h2; subst h1 h2
            have bvs := SVal.boundedList_iff.mp bv
            have vvs : ∀ u ∈ vs, u.valid ctx s0 ρ := SVal.validList_iff.mp vargs
            obtain ⟨ρ2, c2, x2, w2, v2⟩ := holdAll_sound ih e c1.holds c1.wf (fun u m => SVal.bounded_mono c1.mono (bvs u m)) (fun u m => (SVal.valid_agree (bvs u m) c1.agree).mp (vvs u m))
            have lt2 : ∀ i ∈ ids, i < s2.terms.length := fun i m => Nat.lt_of_lt_of_le (lt i m) x2.le
            have words2 : (Key.wbytes ids).val ctx s0 ρ2 s2.terms = .bytes bs := by
              rw [Key.val_mono (k := .wbytes ids) lt c2.agree c1.wf.words.table c1.wf.words.atoms x2, words, hs]
            have args : ks.map (Key.val ctx s0 ρ2 s2.terms) = semvList ctx s0 ρ vs := by
              rw [v2, semvList_eq]; exact List.map_congr_left fun u m => (semv_agree (bvs u m) c1.agree).symm
            have holds : (Known.held f ks ids).holds ctx s0 ρ2 s2.terms := by
              refine ⟨d, hd, by rw [plen, ← List.length_map (f := Key.val ctx s0 ρ2 s2.terms) (as := ks), args, semvList_eq, List.length_map], ?_⟩
              rw [args]
              have := words2; simp only [Key.val] at this
              simp only [this]; exact hval
            have c := c1.then c2
            refine ⟨ρ2, ⟨c.agree, c.mono, { c.holds with known := fun k m => ?_ }, { c.wf with words := c.wf.words.mono rfl rfl (Nat.le_refl _), known := fun k m => ?_ }, c.ext⟩, x1.trans x2, lt2, by
              show (Key.wbytes ids).val ctx s0 ρ2 s2.terms = _; rw [words2, hs]⟩
            · rcases List.mem_cons.mp m with rfl | m
              · exact holds
              · exact c.holds.known k m
            · rcases List.mem_cons.mp m with rfl | m
              · exact ⟨w2, lt2⟩
              · exact c.wf.known k m
          · injection h with h; injection h with h1 h2; subst h1 h2; exact known
    · exact easy h H wf bv hv

end Words

/-! ### The words that stand in memory, as the pieces say -/

/-- Where a byte stands that an area has: no address is below 0 or beyond the highest. -/
theorem Setting.addr {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {a : Area} {x : Int} (h : a.inside ctx s0 x) :
    (a.addr ctx s0 x : Int) = a.base ctx s0 + x ∧ a.addr ctx s0 x < M64 := by
  cases a with
  | frame =>
    have h1 := E.stackAt; have h2 := E.small RSP
    simp only [Area.inside] at h; simp only [Area.addr, Area.base]
    omega
  | out w =>
    obtain ⟨name, r, n, hw, x0, xn⟩ := h
    have fit := (E.out (List.mem_of_getElem? hw)).1
    simp only [Area.addr, Area.base, hw]
    omega

/-- The bytes that follow one in its area follow it in memory. -/
theorem Setting.addr_add {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {a : Area} {x : Int} {k : Nat} (h : a.inside ctx s0 x) :
    a.addr ctx s0 (x + k) = a.addr ctx s0 x + k := by
  have := (E.addr h).1
  unfold Area.addr at this ⊢; omega

theorem wordAt_sound {ctx : Ctx} {p : Program} {s0 st : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {a : Area} {o : Int} {id : Nat} (h : wordAt s a o = some id) :
    id < s.terms.length ∧ (∀ k : Nat, k < 4 → a.inside ctx s0 (o + k)) ∧
    load st.mem (a.addr ctx s0 o) 4 = den (inpOf ctx s0) ρ s.terms id := by
  unfold wordAt at h
  split at h
  · next q hq =>
    have new := wholeAt_sound hq H.facts
    simp only [ev_const] at new
    split at h
    · next b hb =>
      split at h
      · next hc =>
        obtain ⟨y, my, hy⟩ := List.exists_of_findSome?_eq_some h
        cases y with
        | num _ | value _ _ | made _ _ _ => cases hy
        | words ids =>
          have elo := ev_isConst (ρ := ρ) hb
          have so := fun k (hk : k < 4) => H.pieces.so a (o + (k : Nat)) q (new _ (by omega) (by omega))
          have har : q.area = a := (newest_mem (new o (by omega) (by omega))).2.1
          have hin : ∀ k : Nat, k < 4 → a.inside ctx s0 (o + k) := fun k hk => har ▸ (so k hk).inside (Or.inl (List.ne_nil_of_mem my))
          have lt := wf.pieces q (newest_mem (new o (by omega) (by omega))).1 |>.says _ my id (List.mem_of_getElem? hy)
          refine ⟨lt, hin, ?_⟩
          have hd := den_lt (ρ := ρ) wf.words.table (inpOf_lt ctx s0) wf.words.rotrs id
          apply load4_of_bytes_vec _ _ _ (by unfold W32 at hd; exact hd)
          intro k hk
          have g := (so k hk).says _ my id (by rw [elo, show (o + (k : Int) - b) / 4 = (o - b) / 4 by omega]; exact hy)
          rw [elo, show (o + (k : Int) - b) % 4 = k by omega, har] at g
          have h0 := hin 0 (by omega)
          simp only [Int.ofNat_zero, Int.add_zero] at h0
          rw [← E.addr_add h0]; simpa using g
      · cases h
    · cases h
  · cases h

theorem wordsAt_sound {ctx : Ctx} {p : Program} {s0 st : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {a : Area} {o : Int} : ∀ (count k : Nat) {ids : List Nat},
    collectFrom (fun k => wordAt s a (o + 4 * (k : Int))) count k = some ids →
      ids.length = count ∧ (∀ i ∈ ids, i < s.terms.length) ∧
      ∀ j, j < count → (∀ b : Nat, b < 4 → a.inside ctx s0 (o + 4 * ((k + j : Nat) : Int) + b)) ∧
        load st.mem (a.addr ctx s0 (o + 4 * ((k + j : Nat) : Int))) 4 = den (inpOf ctx s0) ρ s.terms (ids.getD j 0)
  | 0, _, _, h => by
    simp only [collectFrom, Option.some.injEq] at h; subst h
    exact ⟨rfl, (fun _ m => nomatch m), (fun _ hj => by omega)⟩
  | count + 1, k, _, h => by
    simp only [collectFrom] at h
    split at h
    · next id rest h1 h2 =>
      injection h with h; subst h
      obtain ⟨l1, l2, l3⟩ := wordAt_sound E H wf h1
      obtain ⟨r1, r2, r3⟩ := wordsAt_sound E H wf count (k + 1) h2
      refine ⟨by simp [r1], fun i mi => (List.mem_cons.mp mi).elim (fun e => e ▸ l1) (r2 i), fun j hj => ?_⟩
      cases j with
      | zero => exact ⟨l2, by simpa using l3⟩
      | succ j =>
        have g := r3 j (by omega)
        rw [show k + 1 + j = k + (j + 1) by omega] at g
        exact ⟨g.1, by simpa using g.2⟩
    · cases h

/-- A piece that has got words: it says what it said, and the words say no more than that. -/
structure Piece.Grown (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (T : List Node) (ρ' : Nat → Int) (T' : List Node) (p q : Piece) : Prop where
  area : q.area = p.area
  lo : q.lo = p.lo
  len : q.len = p.len
  quiet : q.quiet = p.quiet
  nonempty : q.says ≠ [] → p.says ≠ []
  good : p.good ctx s0 ρ → q.good ctx s0 ρ'
  says : ∀ x b, ev ρ p.lo ≤ x → x < ev ρ p.hi → (∀ y ∈ p.says, y.so ctx s0 ρ T (ev ρ p.lo) x b) → ∀ y ∈ q.says, y.so ctx s0 ρ' T' (ev ρ p.lo) x b

theorem Piece.Grown.tells {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {T : List Node} {ρ' : Nat → Int} {T' : List Node} {p q : Piece}
    (g : p.Grown ctx s0 ρ T ρ' T' q) (h : q.tells) : p.tells :=
  h.imp g.nonempty (fun h => g.quiet ▸ h)

def AllGrown (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (T : List Node) (ρ' : Nat → Int) (T' : List Node) : List Piece → List Piece → Prop
  | [], [] => True
  | p :: ps, q :: qs => p.Grown ctx s0 ρ T ρ' T' q ∧ AllGrown ctx s0 ρ T ρ' T' ps qs
  | _, _ => False

theorem AllGrown.first {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {T : List Node} {ρ' : Nat → Int} {T' : List Node} {n : Nat} (ag : Agree n ρ ρ')
    {a : Area} {x : Int} : ∀ {ps qs : List Piece}, (∀ p ∈ ps, bounded n p.lo ∧ bounded n p.len) → AllGrown ctx s0 ρ T ρ' T' ps qs → ∀ {q}, newest ρ' a x qs = some q →
      ∃ p, newest ρ a x ps = some p ∧ p.Grown ctx s0 ρ T ρ' T' q
  | [], [], _, _, _, h => nomatch h
  | [], _ :: _, _, g, _, _ => g.elim
  | _ :: _, [], _, g, _, _ => g.elim
  | p :: ps, q0 :: qs, b, g, q, h => by
    have e1 := ev_agree (b p (List.mem_cons_self ..)).1 ag
    have e2 := ev_agree (b p (List.mem_cons_self ..)).2 ag
    have iff : q0.has ρ' a x ↔ p.has ρ a x := by simp only [Piece.has, Piece.ev_hi, g.1.area, g.1.lo, g.1.len, e1, e2]
    by_cases hp : p.has ρ a x
    · rw [newest_cons_has (iff.mpr hp)] at h; injection h with h; subst h
      exact ⟨p, newest_cons_has hp, g.1⟩
    · rw [newest_cons_not (fun k => hp (iff.mp k))] at h
      rw [newest_cons_not hp]; exact AllGrown.first ag (fun q hq => b q (List.mem_cons_of_mem _ hq)) g.2 h

theorem AllGrown.mem {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {T : List Node} {ρ' : Nat → Int} {T' : List Node} : ∀ {ps qs : List Piece},
    AllGrown ctx s0 ρ T ρ' T' ps qs → ∀ q ∈ qs, ∃ p ∈ ps, p.Grown ctx s0 ρ T ρ' T' q
  | [], [], _, _, h => nomatch h
  | [], _ :: _, g, _, _ => g.elim
  | _ :: _, [], g, _, _ => g.elim
  | p :: ps, q0 :: qs, g, q, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨p, List.mem_cons_self .., g.1⟩
    · obtain ⟨r, hr, gr⟩ := AllGrown.mem g.2 q h
      exact ⟨r, List.mem_cons_of_mem _ hr, gr⟩

/-- Where the newest piece is the same one before and after, it is the same one before for all these bytes. -/
theorem AllGrown.same {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {T : List Node} {ρ' : Nat → Int} {T' : List Node} {n : Nat} (ag : Agree n ρ ρ')
    {a : Area} {x x' : Int} {q : Piece} : ∀ {ps qs : List Piece}, (∀ p ∈ ps, bounded n p.lo ∧ bounded n p.len) → AllGrown ctx s0 ρ T ρ' T' ps qs →
      newest ρ' a x qs = some q → newest ρ' a x' qs = some q → newest ρ a x ps = newest ρ a x' ps
  | [], [], _, _, h, _ => nomatch h
  | [], _ :: _, _, g, _, _ => g.elim
  | _ :: _, [], _, g, _, _ => g.elim
  | p :: ps, q0 :: qs, b, g, h, h' => by
    have e1 := ev_agree (b p (List.mem_cons_self ..)).1 ag
    have e2 := ev_agree (b p (List.mem_cons_self ..)).2 ag
    have iff : ∀ z, q0.has ρ' a z ↔ p.has ρ a z := fun z => by simp only [Piece.has, Piece.ev_hi, g.1.area, g.1.lo, g.1.len, e1, e2]
    by_cases hp : p.has ρ a x
    · rw [newest_cons_has ((iff x).mpr hp)] at h; injection h with h; subst h
      rw [newest_cons_has hp, newest_cons_has ((iff x').mp (newest_mem h').2)]
    · rw [newest_cons_not (fun k => hp ((iff x).mp k))] at h
      by_cases hp' : p.has ρ a x'
      · rw [newest_cons_has ((iff x').mpr hp')] at h'; injection h' with h'; subst h'
        exact absurd ((iff x).mp (newest_mem h).2) hp
      · rw [newest_cons_not (fun k => hp' ((iff x').mp k))] at h'
        rw [newest_cons_not hp, newest_cons_not hp']
        exact AllGrown.same ag (fun q hq => b q (List.mem_cons_of_mem _ hq)) g.2 h h'

theorem MemOk.grow {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {T T' : List Node} {n t : Nat} {ps qs : List Piece} {mem : Nat → Byte}
    (h : MemOk ctx s0 ρ T ps mem) (g : AllGrown ctx s0 ρ T ρ' T' ps qs) (wf : ∀ p ∈ ps, p.wf n t) (ag : Agree n ρ ρ') :
    MemOk ctx s0 ρ' T' qs mem := by
  have b : ∀ p ∈ ps, bounded n p.lo ∧ bounded n p.len := fun p hp => ⟨(wf p hp).lo, (wf p hp).len⟩
  refine ⟨fun a x q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨p, hp, gr⟩ := AllGrown.first ag b g hq
    have so := h.so a x p hp
    have m := newest_mem hp
    refine ⟨fun e => gr.area ▸ so.inside (gr.tells e), ?_⟩
    rw [gr.lo, gr.area, ← ev_agree (b p m.1).1 ag]
    exact gr.says x _ m.2.2.1 m.2.2.2 so.says
  · obtain ⟨p, mp, gr⟩ := AllGrown.mem g q hq
    exact gr.good (h.good p mp)

theorem Piece.Grown.same {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {T T' : List Node} {n : Nat} {p : Piece}
    (wf : p.wf n T.length) (a : Agree n ρ ρ') (hw : WFT T)
    (ha : ∀ (j : Nat) (r : Row), T[j]? = some (Node.atom r) → bounded n r) (e : Ext T T') : p.Grown ctx s0 ρ T ρ' T' p :=
  ⟨rfl, rfl, rfl, rfl, fun h => h, Piece.good_agree wf a, fun _ _ _ _ h y hy => Says.so_mono (wf.says y hy) a hw ha e (h y hy)⟩

theorem byte_low (v k : Nat) (hk : k < 4) : v % 4294967296 / 256 ^ k % 256 = v / 256 ^ k % 256 := by
  rcases lt4 hk with rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.div_one] <;> omega

theorem byte_high (v k : Nat) (hk : k < 4) : v / 4294967296 % 4294967296 / 256 ^ k % 256 = v / 256 ^ (4 + k) % 256 := by
  rcases lt4 hk with rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceAdd, Nat.div_one] <;> omega

/-- The words of a number of four or eight bytes, of which the first is the number's low half and the second its high half. -/
theorem words_of_num {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {T : List Node} {ids : List Nat} {lo x : Int} {v n : Nat}
    (h : ∀ k i, ids[k]? = some i → k < 2 ∧ den (inpOf ctx s0) ρ T i = v / 4294967296 ^ k % 4294967296) (hx : x - lo < (n : Int)) (h0 : lo ≤ x) (hn : n ≤ 4 * ids.length) :
    (Says.words ids).so ctx s0 ρ T lo x (v / 256 ^ (x - lo).toNat % 256) := by
  intro i hi
  obtain ⟨h2, hd⟩ := h _ i hi
  rw [hd]
  obtain ⟨d, hdx⟩ : ∃ d : Nat, x - lo = d := ⟨(x - lo).toNat, by omega⟩
  rw [hdx] at h2 ⊢
  have e1 : ((d : Int) / 4).toNat = d / 4 := by omega
  have e2 : ((d : Int) % 4).toNat = d % 4 := by omega
  rw [e1] at h2 ⊢; rw [e2, Int.toNat_natCast]
  have hq : d / 4 = 0 ∨ d / 4 = 1 := by omega
  rcases hq with hq | hq
  · rw [hq, show d % 4 = d by omega, Nat.pow_zero, Nat.div_one, byte_low v d (by omega)]
  · rw [hq, Nat.pow_one, byte_high v (d % 4) (by omega), show 4 + d % 4 = d by omega]

/-- A piece that tells more of the same bytes, in a state that has grown. -/
def Piece.Worded (ctx : Ctx) (s0 : State) (st : State) (ρ : Nat → Int) (s : Sym) (p : Piece) (r : Piece × Sym) : Prop :=
  ∃ ρ', Carried ctx s0 ρ s ρ' r.2 st ∧ Ext s.terms r.2.terms ∧ r.1.wf r.2.nvars r.2.terms.length ∧ p.Grown ctx s0 ρ s.terms ρ' r.2.terms r.1

theorem Piece.Worded.same {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {p : Piece} (hp : p.wf s.nvars s.terms.length) :
    p.Worded ctx s0 st ρ s (p, s) :=
  ⟨ρ, Carried.here H wf, Ext.refl _, hp, Piece.Grown.same hp (Agree.refl _ _) wf.words.table wf.words.atoms (Ext.refl _)⟩

/-- Words that say no more than what the piece says already. -/
theorem Piece.addWords {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (wf : WF ctx s) {p : Piece} (hp : p.wf s.nvars s.terms.length)
    {ρ' : Nat → Int} {s' : Sym} {ids : List Nat} (c : Carried ctx s0 ρ s ρ' s' st) (e : Ext s.terms s'.terms) (lt : ∀ i ∈ ids, i < s'.terms.length) (ne : p.says ≠ [])
    (h : ∀ x b, ev ρ p.lo ≤ x → x < ev ρ p.hi → (∀ y ∈ p.says, y.so ctx s0 ρ s.terms (ev ρ p.lo) x b) → (Says.words ids).so ctx s0 ρ' s'.terms (ev ρ p.lo) x b) :
    p.Worded ctx s0 st ρ s ({ p with says := p.says ++ [.words ids] }, s') := by
  have hp' := hp.wf_mono c.mono e.le
  refine ⟨ρ', c, e, ⟨hp'.lo, hp'.len, fun y hy => ?_⟩, ⟨rfl, rfl, rfl, rfl, fun _ => ne, fun hg y hy => ?_, fun x b h1 h2 so y hy => ?_⟩⟩
  · rcases List.mem_append.mp hy with hy | hy
    · exact hp'.says y hy
    · rw [List.mem_singleton.mp hy]; exact lt
  · rcases List.mem_append.mp hy with hy | hy
    · exact Piece.good_agree hp c.agree hg y hy
    · rw [List.mem_singleton.mp hy]; trivial
  · rcases List.mem_append.mp hy with hy | hy
    · exact (Piece.Grown.same hp c.agree wf.words.table wf.words.atoms e).says x b h1 h2 so y hy
    · rw [List.mem_singleton.mp hy]; exact h x b h1 h2 so

/-- A piece that is what a definition gives, all of it: so are its words. -/
theorem Piece.wordsByValue_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {p : Piece} (hp : p.wf s.nvars s.terms.length) (hg : p.good ctx s0 ρ) : p.Worded ctx s0 st ρ s (p.wordsByValue ctx s) := by
  unfold Piece.wordsByValue
  split
  · next ids s' h =>
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, my, hy⟩ := List.exists_of_findSome?_eq_some hv
    split at hy
    · next n f vs start =>
      split at hy
      · next hc =>
        injection hy with hy; subst hy
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, _⟩ := hc
        have valid : (SVal.mutCall n f vs).valid ctx s0 ρ := hg _ my
        obtain ⟨ρ', c, e, lt, val⟩ := Sym.holdWords_sound h H wf (hp.says _ my).1 valid
        refine Piece.addWords wf hp c e lt (List.ne_nil_of_mem my) fun x b h1 _ so i hi => ?_
        obtain ⟨bs, _, _, hs⟩ := SVal.mut_bytes (ctx := ctx) (s0 := s0) (ρ := ρ) (mv := .mutCall n f vs) rfl valid
        rw [hs] at val
        obtain ⟨len, get⟩ := wordBytes_get _ bs (show bs.map (fun (b : Nat) => Val.int b) = _ by simp only [Key.val, Val.bytes] at val; injection val with val; exact val.symm)
        have hk := (List.getElem?_eq_some_iff.mp hi).1
        rw [List.length_map] at len get
        have g := get _ hk ((x - ev ρ p.lo) % 4).toNat (by omega)
        have at_ : 4 * ((x - ev ρ p.lo) / 4).toNat + ((x - ev ρ p.lo) % 4).toNat = (x - ev ρ p.lo).toNat := by omega
        rw [at_, show (ids.map fun i => den (inpOf ctx s0) ρ' s'.terms i).getD ((x - ev ρ p.lo) / 4).toNat 0 = den (inpOf ctx s0) ρ' s'.terms i by simp [List.getD, hi]] at g
        have lt' : (x - ev ρ p.lo).toNat < bs.length := by omega
        rw [getD_of_lt bs 0 lt'] at g
        exact (so _ my bs hs (x - ev ρ p.lo).toNat (by omega) _ (List.getElem?_eq_getElem lt')).trans g
      · cases hy
    · cases hy
  · exact .same H wf hp

theorem Piece.withWords_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {p : Piece} (hp : p.wf s.nvars s.terms.length) (hg : p.good ctx s0 ρ) {j : Option (Nat × Nat)}
    (hj : ∀ i m w x r n, j = some (i, m) → p.area = .out w → ctx.contract.outs[w]? = some (x, r, n) → n = .const m ∧ r = i) :
    p.Worded ctx s0 st ρ s (p.withWords ctx j s) := by
  have here : p.Worded ctx s0 st ρ s (p, s) := .same H wf hp
  have value := Piece.wordsByValue_sound H wf hp hg
  have add := fun {ρ' : Nat → Int} {s' : Sym} {ids : List Nat} (c : Carried ctx s0 ρ s ρ' s' st) (e : Ext s.terms s'.terms) (lt : ∀ i ∈ ids, i < s'.terms.length) (ne : p.says ≠ []) h =>
    Piece.addWords (ids := ids) wf hp c e lt ne h
  unfold Piece.withWords
  split
  · exact here
  · split
    · next a n ha hn =>
      have ea := ev_isConst (ρ := ρ) ha
      have en := ev_isConst (ρ := ρ) hn
      dsimp only
      split
      · exact here
      · next hal =>
        have hal : a % 4 = 0 ∧ n % 4 = 0 := by simpa using hal
        split
        · next r hr =>
          obtain ⟨y, my, hy⟩ := List.exists_of_findSome?_eq_some hr
          cases y with
          | words _ | value _ _ | made _ _ _ => cases hy
          | num r' =>
            injection hy with hy; subst hy
            have ne : p.says ≠ [] := List.ne_nil_of_mem my
            have br : bounded s.nvars r' := hp.says _ my
            have r0 : 0 ≤ ev ρ r' := (hg _ my).1
            split
            · next h4 =>
              subst h4
              have S := wAtomK_step_of (t := s.tab) H wf (Ext.refl _) wf.words.ok br
              refine add (Carried.terms H wf S.ext S.ok) S.ext (fun i hi => by rw [List.mem_singleton.mp hi]; exact S.lt) ne fun x b h1 h2 so => ?_
              have rb := so _ my
              rw [Piece.ev_hi, en] at h2
              rw [rb]
              refine words_of_num (n := 4) (fun k i hk => ?_) (by omega) h1 (by simp)
              cases k with
              | succ k => simp at hk
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
                refine ⟨by omega, ?_⟩
                show den _ ρ (wAtomK s.known r' s.tab).2.list _ = _
                rw [S.den]; unfold W32i; simp only [Nat.pow_zero, Nat.div_one]; omega
            · split
              · next h8 =>
                subst h8
                · -- any other number: its low half and its high half
                  have halves : ∀ {high : Row} {s1 : Sym} {ρ1 : Nat → Int}, Carried ctx s0 ρ s ρ1 s1 st → s1.tab = s.tab → bounded s1.nvars high →
                      ev ρ1 high = ev ρ r' / W32i →
                      p.Worded ctx s0 st ρ s ({ p with says := p.says ++ [.words [(wAtomK s1.known r' s1.tab).1, (wAtomK s1.known high (wAtomK s1.known r' s1.tab).2).1]] },
                        { s1 with tab := (wAtomK s1.known high (wAtomK s1.known r' s1.tab).2).2 }) := by
                    intro high s1 ρ1 c1 ht bh eh
                    have S1 := wAtomK_step_of (t := s1.tab) c1.holds c1.wf (Ext.refl _) c1.wf.words.ok (bounded_mono c1.mono br)
                    have S2 := wAtomK_step_of (t := (wAtomK s1.known r' s1.tab).2) c1.holds c1.wf S1.ext S1.ok bh
                    have e2 := S1.ext.trans S2.ext
                    have e0 : Ext s.terms (wAtomK s1.known high (wAtomK s1.known r' s1.tab).2).2.list := by
                      have := e2; rw [show s1.tab.list = s.terms by rw [ht]] at this; exact this
                    refine add (s' := { s1 with tab := (wAtomK s1.known high (wAtomK s1.known r' s1.tab).2).2 }) (c1.then (Carried.terms c1.holds c1.wf e2 S2.ok)) e0
                      (fun i hi => ?_) ne fun x b h1 h2 so => ?_
                    · rcases List.mem_cons.mp hi with rfl | hi
                      · exact Nat.lt_of_lt_of_le S1.lt S2.ext.le
                      · rw [List.mem_singleton.mp hi]; exact S2.lt
                    · have rb := so _ my
                      have er : ev ρ1 r' = ev ρ r' := (ev_agree br c1.agree).symm
                      rw [Piece.ev_hi, en] at h2
                      rw [rb]
                      refine words_of_num (n := 8) (fun k i hik => ?_) (by omega) h1 (by simp)
                      cases k with
                      | zero =>
                        simp only [List.getElem?_cons_zero, Option.some.injEq] at hik; subst hik
                        refine ⟨by omega, ?_⟩
                        show den _ ρ1 (wAtomK s1.known high (wAtomK s1.known r' s1.tab).2).2.list _ = _
                        rw [den_ext S1.ok.wf S2.ext S1.lt, S1.den, er]; unfold W32i; simp only [Nat.pow_zero, Nat.div_one]; omega
                      | succ k =>
                        cases k with
                        | zero =>
                          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hik; subst hik
                          refine ⟨by omega, ?_⟩
                          show den _ ρ1 (wAtomK s1.known high (wAtomK s1.known r' s1.tab).2).2.list _ = _
                          rw [S2.den, eh]; unfold W32i; simp only [Nat.zero_add, Nat.pow_one]; omega
                        | succ k => simp at hik
                  split
                  · next hh =>
                    have ⟨w0, w1⟩ := isWord32Row_sound H (Bool.and_eq_true_iff.mp hh).2
                    have eh := ev_high ρ r'
                    exact halves (Carried.here H wf) rfl (bounded_high br) (by dsimp only; unfold W32i at w1 eh ⊢; omega)
                  · obtain ⟨ρ1, c1, q1, _, b1, _⟩ := symDivide_sound (ctx := ctx) (s0 := s0) H wf br (m := W32i) (by decide) r0
                    exact halves c1 (by obtain ⟨_, _, _, _, e⟩ := symDivide_same s r' W32i; rw [e]) b1 q1
              · exact here
        · -- the run as it was at entry
          next i size _ =>
          split
          · next hany =>
            obtain ⟨hany, hle⟩ := Bool.and_eq_true_iff.mp hany
            have hle := of_decide_eq_true hle
            obtain ⟨y, my, hy⟩ := List.any_eq_true.mp hany
            split at hy
            · next w start =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hy
              obtain ⟨harea, rfl⟩ := hy
              have hv := hg _ my
              obtain ⟨⟨x, rr, m⟩, hw⟩ := Option.isSome_iff_exists.mp (show (ctx.contract.outs[w]?).isSome from hv)
              obtain ⟨rfl, rfl⟩ := hj i size w x rr m rfl harea hw
              suffices source : ∀ src : SVal, src = .inRun w → p.Worded ctx s0 st ρ s
                  ({ p with says := p.says ++ [.words (termsOf (s.entryWord src rr) ((List.range (n.toNat / 4)).map (a.toNat / 4 + ·)) s.tab).1] },
                    { s with tab := (termsOf (s.entryWord src rr) ((List.range (n.toNat / 4)).map (a.toNat / 4 + ·)) s.tab).2 }) from source _ (by rw [harea])
              intro _ e; subst e
              have src : SpanSource ctx s0 ρ (.inRun w) size (fun k => (s0.mem (s0.reg rr + k)).val) := ⟨x, rr, _, hw, rfl, rfl⟩
              obtain ⟨e, ok, tlen, tlt, tdn⟩ := termsOf_step (mk := s.entryWord (.inRun w) rr) (val := inpOf ctx s0 rr)
                (inp := inpOf ctx s0) (ρ := ρ) (nv := s.nvars) (T0 := s.terms) ((List.range (n.toNat / 4)).map (a.toNat / 4 + ·)) s.tab
                (fun k _ T eT okT => Sym.entryWord_step H wf src (fun _ _ => rfl) eT okT)
                (Ext.refl _) wf.words.ok
              refine add (Carried.terms H wf e ok) e tlt (List.ne_nil_of_mem my) fun z b h1 h2 so => ?_
              rw [Piece.ev_hi, ea, en] at h2; rw [ea] at h1
              have g := so _ my _ (by simp only [semv, hw]; rfl) z.toNat (by rw [ev_const]; omega) (s0.mem (s0.reg rr + z.toNat)).val
                (by rw [List.getElem?_map, List.getElem?_range (show z.toNat < (RegionLen.const size).val s0 by show z.toNat < size; omega)]; rfl)
              intro id hid
              rw [ea] at hid ⊢
              have hk : ((z - a) / 4).toNat < n.toNat / 4 := by omega
              have hd := tdn ((z - a) / 4).toNat (by simpa using hk)
              rw [show (termsOf (s.entryWord (.inRun w) rr) _ s.tab).1.getD ((z - a) / 4).toNat 0 = id by simp only [List.getD]; rw [hid]; rfl] at hd
              show b = den _ ρ (termsOf (s.entryWord (.inRun w) rr) _ s.tab).2.list id / _ % _
              rw [hd]
              simp only [List.getElem_map, List.getElem_range, inpOf]
              rw [load_byteAt_gen 4 _ _ s0.mem (by omega), g]
              congr 2; omega
            · cases hy
          · exact value
        · exact value
    · exact here

theorem Piece.Grown.then {ctx : Ctx} {s0 : State} {ρ ρ1 ρ2 : Nat → Int} {T T1 T2 : List Node} {n1 : Nat} {p q : Piece} (g : p.Grown ctx s0 ρ T ρ1 T1 q)
    (wf : q.wf n1 T1.length) (a : Agree n1 ρ1 ρ2) (hw : WFT T1) (ha : ∀ (j : Nat) (r : Row), T1[j]? = some (Node.atom r) → bounded n1 r) (e : Ext T1 T2) :
    p.Grown ctx s0 ρ T ρ2 T2 q :=
  ⟨g.area, g.lo, g.len, g.quiet, g.nonempty, fun h => Piece.good_agree wf a (g.good h),
   fun x b h1 h2 so y hy => Says.so_mono (wf.says y hy) a hw ha e (g.says x b h1 h2 so y hy)⟩

theorem AllGrown.from {ctx : Ctx} {s0 : State} {ρ ρ1 ρ2 : Nat → Int} {T T1 T2 : List Node} {n : Nat} (a : Agree n ρ ρ1) (hw : WFT T)
    (ha : ∀ (j : Nat) (r : Row), T[j]? = some (Node.atom r) → bounded n r) (e : Ext T T1) : ∀ {ps qs : List Piece}, (∀ p ∈ ps, p.wf n T.length) →
    AllGrown ctx s0 ρ1 T1 ρ2 T2 ps qs → AllGrown ctx s0 ρ T ρ2 T2 ps qs
  | [], [], _, _ => trivial
  | [], _ :: _, _, g => g.elim
  | _ :: _, [], _, g => g.elim
  | p :: ps, q :: qs, wf, g => by
    have wp := wf p (List.mem_cons_self ..)
    have el := ev_agree wp.lo a; have eh := ev_agree wp.len a
    refine ⟨⟨g.1.area, g.1.lo, g.1.len, g.1.quiet, g.1.nonempty, fun h => g.1.good (Piece.good_agree wp a h), fun x b h1 h2 so => ?_⟩,
            AllGrown.from a hw ha e (fun q hq => wf q (List.mem_cons_of_mem _ hq)) g.2⟩
    rw [Piece.ev_hi] at h2
    rw [el]
    exact g.1.says x b (by rw [← el]; exact h1) (by rw [Piece.ev_hi, ← el, ← eh]; exact h2) fun y hy => el ▸ Says.so_mono (wp.says y hy) a hw ha e (so y hy)

theorem withWordsAll_sound {ctx : Ctx} {s0 : State} {st : State} {which : Piece → Bool} {j : Option (Nat × Nat)}
    (hj : ∀ p, which p = true → ∀ i m w x r n, j = some (i, m) → p.area = .out w → ctx.contract.outs[w]? = some (x, r, n) → n = .const m ∧ r = i) :
    ∀ (ps : List Piece) {s : Sym} {ρ : Nat → Int}, Holds ctx s0 ρ s st → WF ctx s → (∀ p ∈ ps, p.wf s.nvars s.terms.length) → (∀ p ∈ ps, p.good ctx s0 ρ) →
    ∃ ρ', Carried ctx s0 ρ s ρ' (withWordsAll ctx which j ps s).2 st ∧ Ext s.terms (withWordsAll ctx which j ps s).2.terms ∧
      (∀ q ∈ (withWordsAll ctx which j ps s).1, q.wf (withWordsAll ctx which j ps s).2.nvars (withWordsAll ctx which j ps s).2.terms.length) ∧
      AllGrown ctx s0 ρ s.terms ρ' (withWordsAll ctx which j ps s).2.terms ps (withWordsAll ctx which j ps s).1
  | [], s, ρ, H, wf, _, _ => ⟨ρ, Carried.here H wf, Ext.refl _, (fun _ h => nomatch h), trivial⟩
  | p :: older, s, ρ, H, wf, hp, hg => by
    have wp := hp p (List.mem_cons_self ..)
    have one : ∃ ρ1, Carried ctx s0 ρ s ρ1 (if which p then p.withWords ctx j s else (p, s)).2 st ∧ Ext s.terms (if which p then p.withWords ctx j s else (p, s)).2.terms ∧
        (if which p then p.withWords ctx j s else (p, s)).1.wf (if which p then p.withWords ctx j s else (p, s)).2.nvars (if which p then p.withWords ctx j s else (p, s)).2.terms.length ∧
        p.Grown ctx s0 ρ s.terms ρ1 (if which p then p.withWords ctx j s else (p, s)).2.terms (if which p then p.withWords ctx j s else (p, s)).1 := by
      split
      · next hw => exact Piece.withWords_sound H wf wp (hg p (List.mem_cons_self ..)) (hj p hw)
      · exact ⟨ρ, Carried.here H wf, Ext.refl _, wp, Piece.Grown.same wp (Agree.refl _ _) wf.words.table wf.words.atoms (Ext.refl _)⟩
    simp only [withWordsAll]
    generalize (if which p then p.withWords ctx j s else (p, s)) = r1 at one ⊢
    obtain ⟨q, s1⟩ := r1
    obtain ⟨ρ1, c1, e1, w1, g1⟩ := one
    dsimp only at c1 e1 w1 g1 ⊢
    obtain ⟨ρ2, c2, e2, w2, g2⟩ := withWordsAll_sound hj older c1.holds c1.wf (fun q hq => (hp q (List.mem_cons_of_mem _ hq)).wf_mono c1.mono e1.le)
      (fun q hq => Piece.good_agree (hp q (List.mem_cons_of_mem _ hq)) c1.agree (hg q (List.mem_cons_of_mem _ hq)))
    refine ⟨ρ2, c1.then c2, e1.trans e2, fun r hr => ?_, g1.then w1 c2.agree c1.wf.words.table c1.wf.words.atoms e2,
      AllGrown.from c1.agree wf.words.table wf.words.atoms e1 (fun q hq => hp q (List.mem_cons_of_mem _ hq)) g2⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact w1.wf_mono c2.mono e2.le
    · exact w2 r hr

/-- To put words into the table changes nothing of what is known. -/
theorem Sym.touchThese_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {which : Piece → Bool} {j : Option (Nat × Nat)}
    (hj : ∀ p, which p = true → ∀ i m w x r n, j = some (i, m) → p.area = .out w → ctx.contract.outs[w]? = some (x, r, n) → n = .const m ∧ r = i) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (s.touchThese ctx which j) st ∧ Ext s.terms (s.touchThese ctx which j).terms := by
  unfold Sym.touchThese
  have none : MemOk ctx s0 ρ s.terms [] st.mem := ⟨(fun _ _ _ h => nomatch h), (fun _ h => nomatch h)⟩
  have H0 : Holds ctx s0 ρ { s with mem := [] } st := { H with pieces := none }
  have wf0 : WF ctx { s with mem := [] } := { wf with words := wf.words.mono rfl rfl (Nat.le_refl _), pieces := fun _ h => nomatch h }
  obtain ⟨ρ', c, e, w, g⟩ := withWordsAll_sound hj s.mem H0 wf0 wf.pieces H.pieces.good
  refine ⟨ρ', ⟨c.agree, c.mono, ?_, ?_, e⟩, e⟩
  · exact { c.holds with pieces := H.pieces.grow g wf.pieces c.agree }
  · exact { c.wf with words := c.wf.words.mono rfl rfl (Nat.le_refl _), pieces := w }

theorem Sym.touch_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (w : Nat) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (s.touch ctx w) st ∧ Ext s.terms (s.touch ctx w).terms := by
  unfold Sym.touch
  · refine Sym.touchThese_sound H wf fun p hp i m w' x r n hi ha ho => ?_
    have : w' = w := by have := beq_iff_eq.mp hp; rw [ha] at this; injection this
    subst this
    obtain ⟨_, hw⟩ := Ctx.outWhole_some hi
    rw [ho] at hw; injection hw with hw; injection hw with _ hw; injection hw with h1 h2; exact ⟨h2, h1⟩

theorem Sym.touchFrame_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (lo hi : Int) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (s.touchFrame ctx lo hi) st ∧ Ext s.terms (s.touchFrame ctx lo hi).terms :=
  Sym.touchThese_sound H wf fun _ _ _ _ _ _ _ _ h _ _ => nomatch h

theorem Sym.touchAt_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (o : Int) (n : Nat) :
    ∀ a : Area, ∃ ρ', Carried ctx s0 ρ s ρ' (s.touchAt ctx o n a) st
  | .out w => let ⟨ρ', c, _⟩ := Sym.touch_sound H wf w; ⟨ρ', c⟩
  | .frame => let ⟨ρ', c, _⟩ := Sym.touchFrame_sound H wf o (o + n); ⟨ρ', c⟩

/-- What may be read of an area, may be read by the contract. -/
theorem Setting.read_ok {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {a : Area} (hr : a.readable ctx = true) {x : Int} {n : Nat}
    (h : ∀ k : Nat, k < n → a.inside ctx s0 (x + k)) : allowed (ctx.contract.perm s0).read (a.addr ctx s0 x) n = true := by
  apply allowed_of
  intro y h1 h2
  have g := h (y - a.addr ctx s0 x) (by omega)
  have h0 := h 0 (by omega)
  simp only [Int.ofNat_zero, Int.add_zero] at h0
  have e0 := (E.addr h0).1
  cases a with
  | frame =>
    have := E.stackAt
    simp only [Area.inside] at g; simp only [Area.base] at e0
    simp only [Contract.perm, Contract.inFrame, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    left; left; left; omega
  | out w =>
    obtain ⟨name, r, m, hw, g0, gm⟩ := g
    simp only [Area.base, hw] at e0
    have hin : (name, r, m) ∈ ctx.contract.inouts := by
      simp only [Area.readable, hw, Option.any_some] at hr
      exact List.contains_iff_mem.mp hr
    simp only [Contract.perm, Contract.inInout, Bool.or_eq_true]
    right
    exact List.any_eq_true.mpr ⟨_, hin, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩

theorem symLoadRegionWords_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s1 : Sym}
    {addr : Row} {l : List Nat} {width : Nat} {items rest : Items} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (nonempty : 0 < width) (a : Nat)
    (ha : ∀ A : Nat, (A : Int) = ev ρ addr → A < M64 → a = A)
    (h : (match findRegion addr ctx.contract.regions 0 with
      | some (.region k off) =>
        match Lin.isConst off, ctx.contract.regions[k]? with
        | some c, some (b, l) =>
          if !still ctx s.facts s.mem k off (Lin.add off (Lin.const (4 * (width : Int)))) then refuse mayHaveChanged
          else if 0 ≤ c ∧ c % 4 = 0 then do
            entail s.facts (Lin.sub l.row (Lin.const (c + 4 * width)))
            let made := termsOf (s.entryWord (.region k) b) ((List.range width).map (c.toNat / 4 + ·)) s.tab
            pure (made.1, { s with tab := made.2 })
          else refuse (if width = 4 then "sixteen bytes that are not four words of the run"
                       else if width = 1 then "four bytes that are not a word of the run"
                       else if width = 2 then "eight bytes that are not two words of the run"
                       else "sixty-four bytes that are not sixteen words of the run")
        | _, _ => refuse s!"{if width = 4 then "sixteen" else if width = 1 then "four" else if width = 2 then "eight" else "sixty-four"} bytes at a place of a run that is no number"
      | _ => refuse s!"{if width = 4 then "sixteen" else if width = 1 then "four" else if width = 2 then "eight" else "sixty-four"} bytes that are of no run of words given to read") items = .ok ((l, s1), rest)) :
    allowed (ctx.contract.perm s0).read a (4 * width) = true ∧ Carried ctx s0 ρ s ρ s1 st ∧ l.length = width ∧
    (∀ i ∈ l, i < s1.terms.length) ∧
    ∀ k, k < width → load st.mem (a + 4 * k) 4 = den (inpOf ctx s0) ρ s1.terms (l.getD k 0) := by
  cases hfr : findRegion addr ctx.contract.regions 0 with
  | none => simp only [hfr] at h; exact (refuse_ok h).elim
  | some w =>
    cases w with
    | out _ _ | frame _ => simp only [hfr] at h; exact (refuse_ok h).elim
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
          next => exact (refuse_ok h).elim
          next hst =>
          replace hst : still ctx s.facts s.mem k off (Lin.add off (Lin.const (4 * (width : Int)))) = true := by simpa using hst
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
              have eo : ev ρ off = c := ev_isConst hc
              have := (E.still H.facts H.entry H.mem H.pieces hk' hst (k := c.toNat + m) (by omega) (by omega) (by rw [ev_add, ev_const]; omega)).1
              rwa [← Nat.add_assoc] at this
            obtain ⟨cr, len, lt, dn⟩ := loadWords_terms (ρ := ρ) H wf
              (fun i T eT okT => Sym.entryWord_step (src := .region k) H wf ⟨b0, l0, hk', rfl, rfl⟩ (fun _ _ => rfl) eT okT) hmem (by omega)
            refine ⟨allowed_of _ _ _ ?_, cr, len, lt, ?_⟩
            · intro y hy1 hy2
              simp only [Contract.perm, Bool.or_eq_true]
              left; right
              exact List.any_eq_true.mpr ⟨(b0, l0), hm, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
            · intro m hm'
              rw [hA]; exact dn m hm'
          next => exact (refuse_ok h).elim

theorem symLoadWords_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s1 : Sym} {addr : Row} {l : List Nat}
    {items rest : Items} {ρ : Nat → Int} {st : State} {width : Nat}
    (h : symLoadWords ctx s addr width items = .ok ((l, s1), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (nonempty : 0 < width) (a : Nat)
    (ha : ∀ A : Nat, (A : Int) = ev ρ addr → A < M64 → a = A) :
    ∃ ρ', allowed (ctx.contract.perm s0).read a (4 * width) = true ∧ Carried ctx s0 ρ s ρ' s1 st ∧ l.length = width ∧
    (∀ i ∈ l, i < s1.terms.length) ∧
    ∀ k, k < width → load st.mem (a + 4 * k) 4 = den (inpOf ctx s0) ρ' s1.terms (l.getD k 0) := by
  -- the words of an area, where the pieces have them
  have area : ∀ {ar : Area} {o : Int} {ρ1 : Nat → Int} {s1 : Sym} {l : List Nat}, Carried ctx s0 ρ s ρ1 s1 st → ar.readable ctx = true →
      (ar.inside ctx s0 o → ar.base ctx s0 + o = ev ρ addr) → wordsAt s1 ar o width = some l →
      ∃ ρ', allowed (ctx.contract.perm s0).read a (4 * width) = true ∧ Carried ctx s0 ρ s ρ' s1 st ∧ l.length = width ∧
        (∀ i ∈ l, i < s1.terms.length) ∧ ∀ k, k < width → load st.mem (a + 4 * k) 4 = den (inpOf ctx s0) ρ' s1.terms (l.getD k 0) := by
    intro ar o ρ1 s1 l c hr ho hw
    obtain ⟨g1, g2, g3⟩ := wordsAt_sound E c.holds c.wf width 0 hw
    have hin : ∀ k : Nat, k < 4 * width → ar.inside ctx s0 (o + k) := fun k hk => by
      have := (g3 (k / 4) (by omega)).1 (k % 4) (by omega)
      rwa [show o + 4 * ((0 + k / 4 : Nat) : Int) + ((k % 4 : Nat) : Int) = o + k by omega] at this
    have h0 : ar.inside ctx s0 o := by have := hin 0 (by omega); simpa using this
    have hA : a = ar.addr ctx s0 o := ha _ (by rw [(E.addr h0).1]; exact ho h0) (E.addr h0).2
    refine ⟨ρ1, hA ▸ E.read_ok hr hin, c, g1, g2, fun k hk => ?_⟩
    have := (g3 k hk).2
    rw [show o + 4 * ((0 + k : Nat) : Int) = o + ((4 * k : Nat) : Int) by omega, E.addr_add h0] at this
    rw [hA]; exact this
  simp only [symLoadWords] at h
  cases hf2 : findOut addr ctx.contract.outs 0 with
  | none =>
    simp only [hf2] at h
    cases hc : Lin.isConst (Lin.sub addr (Lin.var RSP)) with
    | none => simp only [hc] at h; exact ⟨ρ, symLoadRegionWords_sound E H wf nonempty a ha h⟩
    | some o =>
      cases hsp : s.sp with
      | none => simp only [hc, hsp] at h; exact ⟨ρ, symLoadRegionWords_sound E H wf nonempty a ha h⟩
      | some sp =>
        simp only [hc, hsp] at h
        split at h
        · cases hw : wordsAt (s.touchFrame ctx o (o + 4 * (width : Int))) .frame o width with
          | none => simp only [hw] at h; exact (refuse_ok h).elim
          | some ids =>
            simp only [hw] at h
            have := V.pure_ok h; injection this with h1 _; injection h1 with h1 h2; subst h1 h2
            obtain ⟨ρ1, c, _⟩ := Sym.touchFrame_sound H wf o (o + 4 * (width : Int))
            refine area c rfl (fun _ => ?_) hw
            have eoff := ev_isConst (ρ := ρ) hc
            rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at eoff
            simp only [Area.base]; omega
        · exact (refuse_ok h).elim
  | some w0 =>
    obtain ⟨w, off, x, r, n, rfl, _, hw, ho⟩ := findOut_spec hf2
    simp only [hf2] at h
    have hw' : ctx.contract.outs[w]? = some (x, r, n) := by simpa using hw
    cases hc : Lin.isConst off with
    | none => simp only [hc] at h; exact (refuse_ok h).elim
    | some c =>
      cases hn : ctx.outSize w with
      | none => simp only [hc, hn] at h; exact (refuse_ok h).elim
      | some m => ?_
      simp only [hc, hn] at h
      split at h
      · exact (refuse_ok h).elim
      · next hr =>
        split at h
        · exact (refuse_ok h).elim
        · generalize hs2 : s.touchThese ctx (fun p => p.area == .out w && !p.apart s.facts (Lin.const c) (Lin.const (c + 4 * (width : Int)))) _ = s2 at h
          cases hws : wordsAt s2 (.out w) c width with
          | none => simp only [hws] at h; exact (refuse_ok h).elim
          | some ids =>
            simp only [hws] at h
            have := V.pure_ok h; injection this with h1 _; injection h1 with h1 h2; subst h1 h2
            obtain ⟨ρ1, c1, _⟩ := Sym.touchThese_sound (which := fun p => p.area == .out w && !p.apart s.facts (Lin.const c) (Lin.const (c + 4 * (width : Int))))
              (j := ctx.outWhole w) H wf fun p hp i m w' x' r' n' hi ha ho' => by
                have e : w' = w := by have := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hp).1; rw [ha] at this; injection this
                subst e
                obtain ⟨_, hw1⟩ := Ctx.outWhole_some hi
                rw [hw1] at ho'; injection ho' with ho'; injection ho' with _ ho'; injection ho' with h1 h2; exact ⟨h2.symm, h1.symm⟩
            rw [hs2] at c1
            refine area c1 (by simpa using hr) (fun _ => ?_) hws
            have eoff := ev_isConst (ρ := ρ) hc
            rw [ho, ev_sub, ev_var, H.entry r (outs_lt (List.mem_of_getElem? hw'))] at eoff
            simp only [Area.base, hw']; omega

theorem rowOfTerm_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s s' : Sym} {st : State} {id : Nat} {r : Row}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hid : id < s.terms.length) (h : rowOfTerm s id = (r, s')) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars r ∧
      ev ρ' r = (den (inpOf ctx s0) ρ s.terms id : Int) ∧ 0 ≤ ev ρ' r ∧ ev ρ' r < W32i := by
  have hdn_lt := den_lt (ρ := ρ) wf.words.table (inpOf_lt ctx s0) wf.words.rotrs id
  have alloc_case : (match knownTermVal id s.known with
      | some v => (Lin.var v, s)
      | none => (Lin.var s.nvars, { s with nvars := s.nvars + 1, known := .termVal s.nvars id :: .word32 s.nvars (s.nvars + 1) :: s.known })) = (r, s') →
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
        ⟨H'.entry, H'.reg, H'.small, H'.zf, H'.cf, H'.facts, H'.spans, H'.spec,
         H'.mem, H'.words, fun k mk => by
           rcases List.mem_cons.mp mk with rfl | mk
           · simp only [Known.holds]; rw [hnew, hd_ag]
           · rcases List.mem_cons.mp mk with rfl | mk
             · intro v hv1 hv2
               have hv : v = s.nvars := by omega
               subst hv; rw [hnew]; unfold W32 W32i at *; omega
             · exact H'.known k mk,
         H'.pieces, H'.vecIntact, H'.choices⟩
      have wf1 : WF ctx { s with nvars := s.nvars + 1, known := .termVal s.nvars id :: .word32 s.nvars (s.nvars + 1) :: s.known } :=
        ⟨Nat.le_succ_of_le wf.regs, fun r hr => bounded_mono (Nat.le_succ _) (wf.reg r hr),
         Flag.bounded_mono (Nat.le_succ _) wf.zf, Flag.bounded_mono (Nat.le_succ _) wf.cf,
         fun f mf => bounded_mono (Nat.le_succ _) (wf.facts f mf),
         fun v src o w m => ⟨Nat.lt_succ_of_lt (wf.spans v src o w m).1, SVal.bounded_mono (Nat.le_succ _) (wf.spans v src o w m).2.1, bounded_mono (Nat.le_succ _) (wf.spans v src o w m).2.2⟩,
         fun f mf => SFact.bounded_mono (Nat.le_succ _) (wf.spec f mf),
         wf.words.mono rfl rfl (Nat.le_succ _),
         fun k mk => by
           rcases List.mem_cons.mp mk with rfl | mk
           · exact ⟨Nat.lt_succ_self _, hid⟩
           · rcases List.mem_cons.mp mk with rfl | mk
             · exact Nat.le_refl _
             · exact Known.wf_mono (Nat.le_succ _) (Nat.le_refl _) (wf.known k mk),
         fun p hp => (wf.pieces p hp).wf_mono (Nat.le_succ _) (Nat.le_refl _), fun x m => (wf.choices x m).mono (Nat.le_succ _)⟩
      refine ⟨ρ', ⟨ag, Nat.le_succ _, H1, wf1, Ext.refl _⟩, bounded_var (Nat.lt_succ_self _), ?_, ?_, ?_⟩
      · rw [ev_var, hnew]
      · rw [ev_var, hnew]; exact Int.natCast_nonneg _
      · rw [ev_var, hnew]; unfold W32 W32i at *; omega
  unfold rowOfTerm at h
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
        have heq : ev ρ r0 = (den (inpOf ctx s0) ρ s.terms id : Int) := by
          rw [hd]
          have : ev ρ r0 % W32i = ev ρ r0 := Int.emod_eq_of_lt h0 h1
          omega
        exact ⟨ρ, Carried.here H wf, hb, heq, h0, h1⟩
      · simp only [hw32, ↓reduceIte] at h
        exact alloc_case h
    | input _ _ | add _ | bin _ _ _ | shift _ _ _ | sel _ _ _ =>
      simp only [hget] at h; exact alloc_case h

theorem valOfTerm_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s s' : Sym} {st : State} {id : Nat} {r : Row}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hid : id < s.terms.length) (h : valOfTerm s id = (r, s')) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars r ∧
      ev ρ' r = (den (inpOf ctx s0) ρ s.terms id : Int) ∧ 0 ≤ ev ρ' r ∧ ev ρ' r < W32i := by
  unfold valOfTerm at h
  cases hv : rowOfTerm s id with
  | mk r0 s1 =>
  obtain ⟨ρ', c, hb, heq, h0, h1⟩ := rowOfTerm_sound H wf hid hv
  rw [hv] at h; dsimp only at h
  injection h with hr hs; subst hr hs
  split
  · exact ⟨ρ', c, hb, heq, h0, h1⟩
  · have H' := c.holds.more [r0, Lin.sub (Lin.const (W32i - 1)) r0] fun f mf => by
      rcases List.mem_cons.mp mf with rfl | mf
      · exact holds_iff.mpr h0
      · rw [List.mem_singleton.mp mf, holds_iff, ev_sub, ev_const]; omega
    have wf' := c.wf.more [r0, Lin.sub (Lin.const (W32i - 1)) r0] fun f mf => by
      rcases List.mem_cons.mp mf with rfl | mf
      · exact hb
      · rw [List.mem_singleton.mp mf]; exact bounded_sub (bounded_const _ _) hb
    exact ⟨ρ', ⟨c.agree, c.mono, H', wf', c.ext⟩, hb, heq, h0, h1⟩

theorem symMemWords_sound {ctx : Ctx} {p : Program} {s0 st : State} {ρ : Nat → Int} {s s' : Sym} {l : List Nat}
    {bind : Bind} {args : List Expr} {width : Nat} {items rest : Items} (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (nonempty : 0 < width) (h : symMemWords ctx bind s args width items = .ok ((l, s'), rest)) :
    ∃ vs ρ', values (ctx.contract.perm s0) bind st args = some vs ∧
      let a := sumList vs % M64
      allowed (ctx.contract.perm s0).read a (4 * width) = true ∧ Carried ctx s0 ρ s ρ' s' st ∧ l.length = width ∧
      (∀ i ∈ l, i < s'.terms.length) ∧ ∀ k, k < width → load st.mem (a + 4 * k) 4 = den (inpOf ctx s0) ρ' s'.terms (l.getD k 0) := by
  unfold symMemWords at h
  cases ha : symWordAddr ctx bind s args <;> simp only [ha] at h
  · exact (refuse_ok h).elim
  · obtain ⟨vs, vv, _, loc⟩ := symWordAddr_sound E H wf ha
    obtain ⟨ρ', g⟩ := symLoadWords_sound E h H wf nonempty _ loc
    exact ⟨vs, ρ', vv, g⟩

/-! ## The four words a row sets a vector register to -/

theorem vec4_getD {f : Nat → Nat} {k : Nat} (hk : k < 4) : [f 0, f 1, f 2, f 3].getD k 0 = f k := by
  rcases lt4 hk with rfl | rfl | rfl | rfl <;> rfl

theorem getD_index {α : Type} {xs : List α} {k : Nat} (h : k < xs.length) (d : α) : xs.getD k d = xs[k] := by
  simp only [List.getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD4_mem {l : List Nat} (h : l.length = 4) {k : Nat} (hk : k < 4) : l.getD k 0 ∈ l := by
  have h' : k < l.length := by simpa only [h] using hk
  rw [getD_index h']
  exact List.getElem_mem h'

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
  step_of_made ok (wShift_made (op := .shl) (t' := (wShl a n t).2) (i := (wShl a n t).1) rfl ok.wf ha) (fun r e => by cases e) (fun a k e => by cases e)

theorem wShr_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab} {a n : Nat} (ok : TableOk nv t.list)
    (ha : a < t.list.length) : Step inp ρ nv t.list (wShr a n t).2.list (wShr a n t).1 (den inp ρ t.list a >>> n) :=
  step_of_made ok (wShift_made (op := .shr) (t' := (wShr a n t).2) (i := (wShr a n t).1) rfl ok.wf ha) (fun r e => by cases e) (fun a k e => by cases e)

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
    ∃ ρ', Carried ctx s0 ρ s ρ' s1 st ∧ ∃ lanes, lanesOf (ctx.contract.perm s0) bind st (.call "each32" args) = some lanes ∧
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
              obtain ⟨n0, n_lt, vn, vecn⟩ := symNumber_sound (perm := ctx.contract.perm s0) (st := st) hn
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
                obtain ⟨n0, n_lt, vn, vecn⟩ := symNumber_sound (perm := ctx.contract.perm s0) (st := st) hn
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
                  obtain ⟨n0, n_lt, vn, vecn⟩ := symNumber_sound (perm := ctx.contract.perm s0) (st := st) hn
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
    ∃ ρ', Carried ctx s0 ρ s ρ' s1 st ∧ ∃ lanes, lanesOf (ctx.contract.perm s0) bind st (.call "shuffle_bytes" args) = some lanes ∧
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

private theorem shl_and_hiMask {v n : Nat} (hn1 : 0 < n) (hn2 : n < 32) :
    ((v <<< (32 - n)) % W32) &&& (W32 - 2 ^ (32 - n)) = (v <<< (32 - n)) % W32 := by
  have hmask : W32 - 2 ^ (32 - n) = (2 ^ n - 1) * 2 ^ (32 - n) := by
    have hpow : 2 ^ n * 2 ^ (32 - n) = W32 := by
      rw [← Nat.pow_add, show n + (32 - n) = 32 by omega]; rfl
    rw [Nat.sub_mul, Nat.one_mul, hpow]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  have hmod : (v <<< (32 - n)) % (2 ^ 32) = (v <<< (32 - n)) % W32 := rfl
  by_cases hj : j < 32
  · by_cases hlo : j < 32 - n
    · have hf : ((v <<< (32 - n)) % W32).testBit j = false := by
        rw [← hmod, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
        simp [show ¬(32 - n ≤ j) by omega]
      rw [hf, Bool.false_and]
    · have hmt : (W32 - 2 ^ (32 - n)).testBit j = true := by
        rw [hmask, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        have hge : 32 - n ≤ j := by omega
        have hlt : j - (32 - n) < n := by omega
        simp [hge, Nat.testBit_two_pow_sub_one, hlt]
      rw [hmt, Bool.and_true]
  · have hf : ((v <<< (32 - n)) % W32).testBit j = false := by
      rw [← hmod, Nat.testBit_mod_two_pow]
      simp [show ¬(j < 32) by omega]
    rw [hf, Bool.false_and]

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

private theorem wSri32Lane_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab}
    {a b n : Nat}
    (ok : TableOk nv t.list) (hinp : ∀ j o, inp j o < W32)
    (ha : a < t.list.length) (hb : b < t.list.length) :
    Step inp ρ nv t.list (wSri32Lane a b n t).2.list (wSri32Lane a b n t).1
      (sri32Lane (den inp ρ t.list a) (den inp ρ t.list b) n) := by
  unfold wSri32Lane sri32Lane
  have da_lt : den inp ρ t.list a < W32 := den_lt ok.wf hinp ok.rotrs _
  have db_lt : den inp ρ t.list b < W32 := den_lt ok.wf hinp ok.rotrs _
  by_cases hn0 : n = 0
  · subst hn0
    simp only [beq_self_eq_true, ↓reduceIte, Nat.mod_eq_of_lt db_lt]
    exact ⟨Ext.refl _, ok, hb, rfl⟩
  · simp only [show (n == 0) = false from beq_false_of_ne hn0, Bool.false_eq_true, hn0, ↓reduceIte]
    by_cases hn32 : 32 ≤ n
    · simp only [hn32, ↓reduceIte, Nat.mod_eq_of_lt da_lt]
      exact ⟨Ext.refl _, ok, ha, rfl⟩
    · simp only [hn32, ↓reduceIte, Nat.mod_eq_of_lt da_lt, Nat.mod_eq_of_lt db_lt]
      have hn1 : 0 < n := by omega
      have hn2 : n < 32 := by omega
      have hle : 2 ^ (32 - n) ≤ W32 := by
        have h1 : 2 ^ (32 - n) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
        exact h1
      have hmask_lt : W32 - 2 ^ (32 - n) < W32 := by
        have hpos : 0 < 2 ^ (32 - n) := Nat.pow_pos (by decide)
        unfold W32; omega
      have hgen :
          let (mask, t1) := wAtom (Lin.const (((W32 : Int) - 2 ^ (32 - n)) % (W32 : Int))) t
          let (hi, t2) := wAnd a mask t1
          let (lo, t3) := wShr b n t2
          let (r, t4) := wOr hi lo t3
          Step inp ρ nv t.list t4.list r
            ((den inp ρ t.list a &&& (W32 - 2 ^ (32 - n))) ||| (den inp ρ t.list b >>> n)) := by
        dsimp only
        have s1 := wAtom_step (inp := inp) (ρ := ρ) ok (bounded_const nv (((W32 : Int) - 2 ^ (32 - n)) % (W32 : Int)))
        have s2 := wAnd_step (inp := inp) (ρ := ρ) s1.ok (Nat.lt_of_lt_of_le ha s1.ext.le) s1.lt
        have e12 := s1.ext.trans s2.ext
        have s3 := wShr_step (inp := inp) (ρ := ρ) (n := n) s2.ok (Nat.lt_of_lt_of_le hb e12.le)
        have e13 := e12.trans s3.ext
        have s4 := wOr_step (inp := inp) (ρ := ρ) hinp s3.ok (Nat.lt_of_lt_of_le s2.lt s3.ext.le) s3.lt
        refine ⟨e13.trans s4.ext, s4.ok, s4.lt, ?_⟩
        have hconst : (ev ρ (Lin.const (((W32 : Int) - 2 ^ (32 - n)) % (W32 : Int))) % W32i).toNat = W32 - 2 ^ (32 - n) := by
          simp only [ev_const, W32i]
          have hsub : (W32 : Int) - (2 : Int) ^ (32 - n) = ((W32 - 2 ^ (32 - n) : Nat) : Int) := by
            rw [Int.ofNat_sub hle]; simp
          have hmod : ((W32 - 2 ^ (32 - n) : Nat) : Int) % (W32 : Int) = ((W32 - 2 ^ (32 - n) : Nat) : Int) :=
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hmask_lt)
          have hmod2 : ((W32 - 2 ^ (32 - n) : Nat) : Int) % 4294967296 = ((W32 - 2 ^ (32 - n) : Nat) : Int) :=
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (by have : W32 = 4294967296 := rfl; omega)
          rw [hsub, hmod, hmod2, Int.toNat_natCast]
        rw [s4.den, den_ext s2.ok.wf s3.ext s2.lt, s2.den, s3.den,
            den_ext ok.wf s1.ext ha, s1.den, hconst, den_ext ok.wf e12 hb]
      cases hta : t.arr[a]? with
      | none =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hgen
      | some nd =>
        cases nd with
        | shift op x k =>
          cases op with
          | shl =>
            by_cases hcond : (x == b && k + n == 32) = true
            · simp only [hcond, ↓reduceIte]
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              obtain ⟨rfl, hkn⟩ := hcond
              have hk : k = 32 - n := by omega
              subst hk
              have hda : den inp ρ t.list a = (den inp ρ t.list x <<< (32 - n)) % W32 := by
                have hgl : t.list[a]? = some (.shift .shl x (32 - n)) := by
                  have e : t.arr[a]? = t.list[a]? := by simp [Tab.list]
                  rw [← e, hta]
                rw [den_node ok.wf hgl]; rfl
              have sr := wRotr_step (inp := inp) (ρ := ρ) ok hb (by omega : n ≤ 32)
              refine ⟨sr.ext, sr.ok, sr.lt, ?_⟩
              rw [sr.den, hda, shl_and_hiMask hn1 hn2, shl_or_shr db_lt (by omega : 32 - n + n = 32)]
            · simp only [hcond]
              exact hgen
          | _ =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact hgen
        | _ =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hgen

private theorem wSri32_step {inp : Nat → Nat → Nat} {ρ : Nat → Int} {nv : Nat} {t : Tab}
    {x y : List Nat} {n : Nat}
    (ok : TableOk nv t.list) (hinp : ∀ j o, inp j o < W32)
    (hx : ∀ i ∈ x, i < t.list.length) (hy : ∀ i ∈ y, i < t.list.length)
    (lx : x.length = 4) (ly : y.length = 4) :
    let res := wSri32 x y n t
    let want := sri32 (x.map (den inp ρ t.list)) (y.map (den inp ρ t.list)) n
    Ext t.list res.2.list ∧ TableOk nv res.2.list ∧
    (∀ i ∈ res.1, i < res.2.list.length) ∧
    ∀ j, j < 4 → want.getD j 0 = den inp ρ res.2.list (res.1.getD j 0) := by
  unfold wSri32 sri32
  dsimp only
  have hx0 : x.getD 0 0 < t.list.length := hx _ (getD4_mem lx (by omega))
  have hx1 : x.getD 1 0 < t.list.length := hx _ (getD4_mem lx (by omega))
  have hx2 : x.getD 2 0 < t.list.length := hx _ (getD4_mem lx (by omega))
  have hx3 : x.getD 3 0 < t.list.length := hx _ (getD4_mem lx (by omega))
  have hy0 : y.getD 0 0 < t.list.length := hy _ (getD4_mem ly (by omega))
  have hy1 : y.getD 1 0 < t.list.length := hy _ (getD4_mem ly (by omega))
  have hy2 : y.getD 2 0 < t.list.length := hy _ (getD4_mem ly (by omega))
  have hy3 : y.getD 3 0 < t.list.length := hy _ (getD4_mem ly (by omega))
  have s0 := wSri32Lane_step (inp := inp) (ρ := ρ) (n := n) ok hinp hx0 hy0
  have s1 := wSri32Lane_step (inp := inp) (ρ := ρ) (n := n) s0.ok hinp
    (Nat.lt_of_lt_of_le hx1 s0.ext.le) (Nat.lt_of_lt_of_le hy1 s0.ext.le)
  have e01 := s0.ext.trans s1.ext
  have s2 := wSri32Lane_step (inp := inp) (ρ := ρ) (n := n) s1.ok hinp
    (Nat.lt_of_lt_of_le hx2 e01.le) (Nat.lt_of_lt_of_le hy2 e01.le)
  have e02 := e01.trans s2.ext
  have s3 := wSri32Lane_step (inp := inp) (ρ := ρ) (n := n) s2.ok hinp
    (Nat.lt_of_lt_of_le hx3 e02.le) (Nat.lt_of_lt_of_le hy3 e02.le)
  have hxm : ∀ j, j < 4 → (x.map (den inp ρ t.list)).getD j 0 = den inp ρ t.list (x.getD j 0) := by
    intro j hj; simp [List.getD, show j < x.length by omega]
  have hym : ∀ j, j < 4 → (y.map (den inp ρ t.list)).getD j 0 = den inp ρ t.list (y.getD j 0) := by
    intro j hj; simp [List.getD, show j < y.length by omega]
  refine ⟨e02.trans s3.ext, s3.ok, ?_, ?_⟩
  · intro i mi
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mi
    rcases mi with rfl | rfl | rfl | rfl
    · exact Nat.lt_of_lt_of_le s0.lt (s1.ext.trans (s2.ext.trans s3.ext)).le
    · exact Nat.lt_of_lt_of_le s1.lt (s2.ext.trans s3.ext).le
    · exact Nat.lt_of_lt_of_le s2.lt s3.ext.le
    · exact s3.lt
  · intro j hj
    rcases lt4 hj with rfl | rfl | rfl | rfl
    · have g0 : ∀ a b c d : Nat, [a, b, c, d].getD 0 0 = a := fun _ _ _ _ => rfl
      rw [g0, g0, hxm 0 (by omega), hym 0 (by omega), den_ext s0.ok.wf (s1.ext.trans (s2.ext.trans s3.ext)) s0.lt, s0.den]
    · have g1 : ∀ a b c d : Nat, [a, b, c, d].getD 1 0 = b := fun _ _ _ _ => rfl
      rw [g1, g1, hxm 1 (by omega), hym 1 (by omega), den_ext s1.ok.wf (s2.ext.trans s3.ext) s1.lt, s1.den,
          den_ext ok.wf s0.ext hx1, den_ext ok.wf s0.ext hy1]
    · have g2 : ∀ a b c d : Nat, [a, b, c, d].getD 2 0 = c := fun _ _ _ _ => rfl
      rw [g2, g2, hxm 2 (by omega), hym 2 (by omega), den_ext s2.ok.wf s3.ext s2.lt, s2.den,
          den_ext ok.wf e01 hx2, den_ext ok.wf e01 hy2]
    · have g3 : ∀ a b c d : Nat, [a, b, c, d].getD 3 0 = d := fun _ _ _ _ => rfl
      rw [g3, g3, hxm 3 (by omega), hym 3 (by omega), s3.den,
          den_ext ok.wf e02 hx3, den_ext ok.wf e02 hy3]

/-- `pick4`, `blend4`, `blend_halves`, `xar64`: what the verifier takes the four words to be, the machine sets. -/
theorem symMoved_sound {ctx : Ctx} {s0 : State} (bind : Bind) {s s1 : Sym} {f : String} {args : List Expr} {l : List Nat}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symMoved bind s f args items = .ok ((l, s1), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s1 st ∧ ∃ lanes, lanesOf (ctx.contract.perm s0) bind st (.call f args) = some lanes ∧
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
    obtain ⟨i0, i_lt, vi, _⟩ := symNumber_sound (perm := ctx.contract.perm s0) (st := st) hi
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
          next =>
            split at h
            next hsri =>
              have fe : f = "sri32" := by simpa using hsri
              subst fe
              obtain ⟨rfl, rfl⟩ := pure_pair h
              obtain ⟨e, ok, lt, dn⟩ := wSri32_step (inp := inpOf ctx s0) (ρ := ρ) (n := iv.toNat) wf.words.ok (inpOf_lt ctx s0) ltx lty lenx leny
              have hxmap : x.map (den (inpOf ctx s0) ρ s.terms) = [st.vec rx 0, st.vec rx 1, st.vec rx 2, st.vec rx 3] := by
                rcases x with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at lenx
                simp only [List.map_cons, List.map_nil]
                rw [hdx 0 (by omega), hdx 1 (by omega), hdx 2 (by omega), hdx 3 (by omega)]; rfl
              have hymap : y.map (den (inpOf ctx s0) ρ s.terms) = [st.vec ry 0, st.vec ry 1, st.vec ry 2, st.vec ry 3] := by
                rcases y with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩⟩ <;> simp at leny
                simp only [List.map_cons, List.map_nil]
                rw [hdy 0 (by omega), hdy 1 (by omega), hdy 2 (by omega), hdy 3 (by omega)]; rfl
              refine ⟨ρ, Carried.terms H wf e ok,
                sri32 [st.vec rx 0, st.vec rx 1, st.vec rx 2, st.vec rx 3]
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
    ∃ ρ', Carried ctx s0 ρ s ρ' s1 st ∧ ∃ lanes, lanesOf (ctx.contract.perm s0) bind st (.call f args) = some lanes ∧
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
    ∃ ρ', Carried ctx s0 ρ s ρ' s1 st ∧ ∃ lanes, lanesOf (ctx.contract.perm s0) bind st v = some lanes ∧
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
      obtain ⟨vs, ρ', vv, al, c, _, lt, dn⟩ := symMemWords_sound E H wf (by decide) h
      let a := sumList vs % M64
      refine ⟨ρ', c, (List.range 4).map (fun i => Ode.load st.mem (a + 4 * i) 4), ?_, lt, ?_⟩
      · simp [lanesOf, vv, al, a]
      · intro k hk
        rw [← dn k hk]
        rcases lt4 hk with rfl | rfl | rfl | rfl <;> rfl
    next hf =>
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

/-! ### A store: one lemma for all -/

/-- What a function may write of an area, the contract allows it to write. -/
theorem Setting.write_ok {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {a : Area} {x : Int} (h : a.inside ctx s0 x) :
    ctx.contract.inFrame s0 (a.addr ctx s0 x) = true ∨ ctx.contract.inOut s0 (a.addr ctx s0 x) = true := by
  have e := (E.addr h).1
  cases a with
  | frame =>
    have := E.stackAt
    simp only [Area.inside] at h; simp only [Area.base] at e
    left; simp only [Contract.inFrame, Bool.and_eq_true, decide_eq_true_eq]; omega
  | out w =>
    obtain ⟨name, r, m, hw, g0, gm⟩ := h
    simp only [Area.base, hw] at e
    right; unfold Contract.inOut
    exact List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hw, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩

/-- Two bytes at one address are the same byte of the same area. -/
theorem Setting.addr_inj {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {a b : Area} {x y : Int} (ha : a.inside ctx s0 x) (hb : b.inside ctx s0 y)
    (h : a.addr ctx s0 x = b.addr ctx s0 y) : a = b ∧ x = y := by
  have ea := (E.addr ha).1; have eb := (E.addr hb).1
  have hs := E.stackAt
  cases a with
  | frame =>
    cases b with
    | frame => refine ⟨rfl, ?_⟩; simp only [Area.base] at ea eb; omega
    | out w =>
      obtain ⟨name, r, m, hw, g0, gm⟩ := hb
      have := (E.outAt (List.mem_of_getElem? hw)).2
      simp only [Area.inside] at ha; simp only [Area.base, hw] at ea eb; omega
  | out v =>
    obtain ⟨name, r, m, hv, g0, gm⟩ := ha
    cases b with
    | frame =>
      have := (E.outAt (List.mem_of_getElem? hv)).2
      simp only [Area.inside] at hb; simp only [Area.base, hv] at ea eb; omega
    | out w =>
      obtain ⟨name', r', m', hw, g0', gm'⟩ := hb
      by_cases e : v = w
      · subst e; rw [hv] at hw; injection hw with hw; injection hw with _ hw; injection hw with h1 h2; subst h1 h2
        refine ⟨rfl, ?_⟩; simp only [Area.base, hv] at ea eb; omega
      · have := E.outOut hv hw e
        simp only [Area.base, hv, hw] at ea eb; omega

theorem Piece.under_sound {ρ : Nat → Int} {p q : Piece} (h : p.under q = true) {a : Area} {x : Int} (hq : q.has ρ a x) : p.has ρ a x := by
  unfold Piece.under at h
  obtain ⟨ha, h⟩ := Bool.and_eq_true_iff.mp h
  have ha := beq_iff_eq.mp ha
  obtain ⟨q1, q2, q3⟩ := hq
  rw [Piece.ev_hi] at q3
  refine ⟨ha.trans q1, ?_⟩
  rw [Piece.ev_hi]
  split at h
  · next a n b m h1 h2 h3 h4 =>
    have h := of_decide_eq_true h
    rw [ev_isConst h1, ev_isConst h2]; rw [ev_isConst h3] at q2 q3; rw [ev_isConst h4] at q3; omega
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2]; exact ⟨q2, q3⟩

theorem newest_write {ρ : Nat → Int} {s : Sym} {q : Piece} {a : Area} {x : Int} (h : ¬ q.has ρ a x) : newest ρ a x (s.write q).mem = newest ρ a x s.mem := by
  unfold Sym.write
  rw [newest_cons_not h]
  exact newest_filter fun p _ hk hp => h (Piece.under_sound (by simpa using hk) hp)

/-- The bytes that a piece stands for, written: what the state says with this piece in front is so of the new memory. -/
theorem Holds.write {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st)
    {q : Piece} {n : Nat} {mem : Nat → Byte} (hlen : ev ρ q.len = n) (hin : ∀ k : Nat, k < n → q.area.inside ctx s0 (ev ρ q.lo + k))
    (other : ∀ y, (∀ k : Nat, k < n → y ≠ q.area.addr ctx s0 (ev ρ q.lo + k)) → mem y = st.mem y)
    (good : q.good ctx s0 ρ)
    (so : ∀ k : Nat, k < n → ∀ y ∈ q.says, y.so ctx s0 ρ s.terms (ev ρ q.lo) (ev ρ q.lo + k) (mem (q.area.addr ctx s0 (ev ρ q.lo + k)))) :
    Holds ctx s0 ρ (s.write q) { st with mem := mem } := by
  have mine : ∀ {a x}, q.has ρ a x → a = q.area ∧ ∃ k : Nat, k < n ∧ x = ev ρ q.lo + k := fun {a x} h => by
    obtain ⟨h1, h2, h3⟩ := h
    rw [Piece.ev_hi, hlen] at h3
    exact ⟨h1.symm, (x - ev ρ q.lo).toNat, by omega, by omega⟩
  -- a byte that is not of this piece, of an area, holds what it held
  have rest : ∀ {a x}, ¬ q.has ρ a x → a.inside ctx s0 x → mem (a.addr ctx s0 x) = st.mem (a.addr ctx s0 x) := fun {a x} h hi =>
    other _ fun k hk e => by
      obtain ⟨rfl, rfl⟩ := E.addr_inj hi (hin k hk) e
      exact h ⟨rfl, by omega, by rw [Piece.ev_hi, hlen]; omega⟩
  refine { H with mem := fun a h1 h2 => ?_, pieces := ⟨fun a x p hp => ?_, fun p hp => ?_⟩ }
  · refine (other a fun k hk e => ?_).trans (H.mem a h1 h2)
    rcases E.write_ok (hin k hk) with g | g <;> rw [← e] at g
    · rw [h1] at g; cases g
    · rw [h2] at g; cases g
  · by_cases hq : q.has ρ a x
    · have : p = q := by have := hp; unfold Sym.write at this; rw [newest_cons_has hq] at this; injection this with this; exact this.symm
      subst this
      obtain ⟨rfl, k, hk, rfl⟩ := mine hq
      exact ⟨fun _ => hin k hk, so k hk⟩
    · rw [newest_write hq] at hp
      have g := H.pieces.so a x p hp
      have ha : p.area = a := (newest_mem hp).2.1
      refine ⟨g.inside, fun y hy => ?_⟩
      have := g.inside (Or.inl (List.ne_nil_of_mem hy))
      show y.so ctx s0 ρ s.terms (ev ρ p.lo) x (mem (p.area.addr ctx s0 x))
      rw [rest (a := p.area) (ha ▸ hq) this]; exact g.says y hy
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact good
    · exact H.pieces.good p (List.mem_filter.mp hp).1

theorem WF.write {ctx : Ctx} {s : Sym} (wf : WF ctx s) {q : Piece} (hq : q.wf s.nvars s.terms.length) : WF ctx (s.write q) :=
  { wf with
    words := wf.words.mono rfl rfl (Nat.le_refl _)
    pieces := fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ hq) fun hp => wf.pieces p (List.mem_filter.mp hp).1 }

/-- The marks after a store: of the bytes written as is said of the piece, of all others as before. -/
theorem MemMarksOk.write {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st)
    {q : Piece} {n : Nat} {m m' : Nat → Bool} (hlen : ev ρ q.len = n) (hin : ∀ k : Nat, k < n → q.area.inside ctx s0 (ev ρ q.lo + k))
    (other : ∀ y, (∀ k : Nat, k < n → y ≠ q.area.addr ctx s0 (ev ρ q.lo + k)) → m' y = m y)
    (hq : q.quiet = true → ∀ k : Nat, k < n → m' (q.area.addr ctx s0 (ev ρ q.lo + k)) = false)
    (Mm : MemMarksOk ctx s0 ρ s.mem m) : MemMarksOk ctx s0 ρ (s.write q).mem m' := fun a x r hr hc => by
  by_cases h : q.has ρ a x
  · have : r = q := by unfold Sym.write at hr; rw [newest_cons_has h] at hr; injection hr with hr; exact hr.symm
    subst this
    obtain ⟨rfl, h2, h3⟩ := h
    rw [Piece.ev_hi, hlen] at h3
    have := hq hc (x - ev ρ r.lo).toNat (by omega)
    rwa [show ev ρ r.lo + ((x - ev ρ r.lo).toNat : Int) = x by omega] at this
  · rw [newest_write h] at hr
    have ha : r.area = a := (newest_mem hr).2.1
    have hi := (H.pieces.so a x r hr).inside (Or.inr hc)
    rw [ha] at hi
    refine (other _ fun k hk e => ?_).trans (Mm a x r hr hc)
    obtain ⟨rfl, rfl⟩ := E.addr_inj hi (hin k hk) e
    exact h ⟨rfl, by omega, by rw [Piece.ev_hi, hlen]; omega⟩

theorem Area.span_frame {ctx : Ctx} {s : Sym} {lo : Int} {hi : Row} (h : Area.frame.span ctx s = some (lo, hi)) :
    s.sp = some lo ∧ lo ≤ 0 ∧ -(ctx.contract.stack : Int) ≤ lo ∧ hi = Lin.const 0 := by
  unfold Area.span at h
  cases hs : s.sp with
  | none => rw [hs] at h; cases h
  | some sp =>
    rw [hs] at h; simp only [Option.bind] at h
    split at h
    · next g => injection h with h; injection h with h1 h2; subst h1 h2; exact ⟨rfl, g.1, g.2, rfl⟩
    · cases h

theorem Area.span_bounded {ctx : Ctx} {s : Sym} {a : Area} {lo : Int} {hi : Row} (wf : WF ctx s) (h : a.span ctx s = some (lo, hi)) : bounded s.nvars hi := by
  cases a with
  | frame => obtain ⟨_, _, _, rfl⟩ := Area.span_frame h; exact bounded_const _ _
  | out w =>
    obtain ⟨⟨_, _, n⟩, hw, e⟩ := Option.map_eq_some_iff.mp h
    injection e with _ e; subst e
    exact RegionLen.row_bounded wf.regs n fun r _ e => outs_reg_lt (List.mem_of_getElem? hw) e

theorem areaOf_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {addr : Row} {a : Area} {o : Row} (h : areaOf ctx addr = some (a, o)) :
    a.base ctx s0 + ev ρ o = ev ρ addr ∧ (bounded s.nvars addr → bounded s.nvars o) := by
  unfold areaOf at h
  split at h
  · next w off hf =>
    injection h with h; injection h with h1 h2; subst h1 h2
    obtain ⟨j, off', x, r, n, e, _, hj, ho⟩ := findOut_spec hf
    injection e with e1 e2; subst e1 e2
    have hj' : ctx.contract.outs[w]? = some (x, r, n) := by simpa using hj
    have hr := outs_lt (List.mem_of_getElem? hj')
    refine ⟨?_, fun b => ho ▸ bounded_sub b (bounded_var (Nat.lt_of_lt_of_le hr wf.regs))⟩
    rw [ho, ev_sub, ev_var, H.entry r hr]; simp only [Area.base, hj']; omega
  · unfold frameOff at h
    split at h
    · simp only [Option.map] at h
      injection h with h; injection h with h1 h2; subst h1 h2
      refine ⟨?_, fun b => bounded_sub b (bounded_var (Nat.lt_of_lt_of_le ctx.rsp_lt wf.regs))⟩
      rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt]; simp only [Area.base]; omega
    · cases h

/-- What `inArea` has seen: all the bytes lie in the area. It only adds facts. -/
theorem inArea_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s s1 : Sym} {st : State} {a : Area} {o : Row} {size : Nat} {items rest : Items}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (ho : bounded s.nvars o) (h : inArea ctx s a o size items = .ok (s1, rest)) :
    Carried ctx s0 ρ s ρ s1 st ∧ (∀ k : Nat, k < size → a.inside ctx s0 (ev ρ o + k)) ∧ ∃ fs, s1 = { s with facts := fs } := by
  unfold inArea at h
  vsplit at h
  · exact (refuse_ok h).elim
  · next lo hi hs =>
    obtain ⟨_, _, e1, h⟩ := V.bind_ok h
    obtain ⟨_, _, e2, h⟩ := V.bind_ok h
    have p1 := entail_sound e1 ρ H.facts
    have p2 := entail_sound e2 ρ H.facts
    have := V.pure_ok h; injection this with h1 _; subst h1
    refine ⟨?_, fun k hk => ?_, ?_⟩
    · split
      · exact Carried.here H wf
      · exact carried_addFacts (Carried.here H wf) (rows := [_, _])
          (fun f m => by rcases List.mem_cons.mp m with rfl | m; · exact p1
                         · rw [List.mem_singleton.mp m]; exact p2)
          (fun f m => by rcases List.mem_cons.mp m with rfl | m; · exact bounded_sub ho (bounded_const _ _)
                         · rw [List.mem_singleton.mp m]; exact bounded_sub (bounded_sub (Area.span_bounded wf hs) (bounded_const _ _)) ho)
    · simp only [ev_sub, ev_const] at p1 p2
      cases a with
      | frame =>
        obtain ⟨_, _, h3, rfl⟩ := Area.span_frame hs
        rw [ev_const] at p2
        have hle := Contract.stack_le_stackAt ctx.contract s0
        simp only [Area.inside]; omega
      | out w =>
        change (ctx.contract.outs[w]?).map _ = _ at hs
        cases hw : ctx.contract.outs[w]? with
        | none => rw [hw] at hs; cases hs
        | some t =>
          obtain ⟨name, r, n⟩ := t
          rw [hw] at hs; simp only [Option.map] at hs
          injection hs with hs; injection hs with h1 h2; subst h1 h2
          rw [RegionLen.ev_row H.entry n fun r _ e => outs_reg_lt (List.mem_of_getElem? hw) e] at p2
          exact ⟨name, r, n, hw, by omega, by omega⟩
    · split
      · exact ⟨s.facts, rfl⟩
      · exact ⟨_, rfl⟩

theorem symStoreWords_sound {ctx : Ctx} {p : Program} {s0 st : State} {ρ : Nat → Int} {s s' : Sym}
    {addr : Row} {l lanes : List Nat} {width a : Nat} {items rest : Items} (E : Setting ctx p s0)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (nonempty : 0 < width) (hb : bounded s.nvars addr)
    (h : symStoreWords ctx s addr l width items = .ok (s', rest))
    (ha : ∀ A : Nat, (A : Int) = ev ρ addr → A < M64 → a = A)
    (hl : lanes.length = width) (hlt : ∀ i ∈ l, i < s.terms.length)
    (hd : ∀ k, k < width → lanes.getD k 0 = den (inpOf ctx s0) ρ s.terms (l.getD k 0)) :
    allowed (ctx.contract.perm s0).write a (4 * width) = true ∧
      (∀ m b, MemMarksOk ctx s0 ρ s.mem m → MemMarksOk ctx s0 ρ s'.mem (markBytes m a (4 * width) b)) ∧
      Carried ctx s0 ρ s ρ s' { st with mem := storeWords st.mem a lanes } := by
  unfold symStoreWords at h
  vsplit at h
  · next ar o hao =>
    vsplit at h
    · exact (refuse_ok h).elim
    next hlen =>
    have len : l.length = width := by simpa using hlen
    obtain ⟨s1, r1, e1, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with h1 _; subst h1
    obtain ⟨hbase, hbo⟩ := areaOf_sound H wf hao
    obtain ⟨c, hin, fs, rfl⟩ := inArea_sound H wf (hbo hb) e1
    have h0 : ar.inside ctx s0 (ev ρ o) := by have := hin 0 (by omega); rwa [Int.ofNat_zero, Int.add_zero] at this
    have hA : a = ar.addr ctx s0 (ev ρ o) := ha _ (by rw [(E.addr h0).1]; exact hbase) (E.addr h0).2
    have at' : ∀ k : Nat, ar.addr ctx s0 (ev ρ o + k) = a + k := fun k => by rw [E.addr_add h0, hA]
    have hlen' : ev ρ (Lin.const ((4 * width : Nat) : Int)) = ((4 * width : Nat) : Int) := ev_const ..
    refine ⟨?_, fun m b Mm => ?_, ⟨Agree.refl _ _, Nat.le_refl _, ?_, ?_, Ext.refl _⟩⟩
    · exact allowed_of _ _ _ fun y h1 h2 => by
        have := E.write_ok (hin (y - a) (by omega))
        rw [at', show a + (y - a) = y by omega] at this
        simp only [Contract.perm, Bool.or_eq_true]; exact this
    · refine MemMarksOk.write E c.holds hlen' hin (fun y hy => ?_) (fun hq => by cases hq) Mm
      unfold markBytes
      rw [ite_eq_right fun g => hy (y - a) (by omega) (by rw [at']; omega)]
    · refine c.holds.write E hlen' hin (fun y hy => storeWords_other _ _ _ _ ?_) (fun y hy => ?_) (fun k hk y hy => ?_)
      · rcases Nat.lt_or_ge y a with g | g
        · exact Or.inl g
        · refine Or.inr (Nat.le_of_not_lt fun g2 => hy (y - a) (by omega) (by rw [at']; omega))
      · rw [List.mem_singleton.mp hy]; trivial
      · rw [List.mem_singleton.mp hy]
        intro i hi
        have e1 : ((ev ρ o + (k : Int) - ev ρ o) / 4).toNat = k / 4 := by omega
        have e2 : ((ev ρ o + (k : Int) - ev ρ o) % 4).toNat = k % 4 := by omega
        rw [e1] at hi; rw [e2, at']
        have := storeWords_at st.mem a lanes (k / 4) (k % 4) (by omega) (Nat.mod_lt _ (by decide))
        rw [show a + 4 * (k / 4) + k % 4 = a + k by omega, hd _ (by omega)] at this
        rw [this, List.getD, hi]; rfl
    · exact c.wf.write ⟨hbo hb, bounded_const _ _, fun y hy => by rw [List.mem_singleton.mp hy]; exact hlt⟩
  · exact (refuse_ok h).elim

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
    ∃ xb, values (ctx.contract.perm s0) bind st [b, n] = some [xb, k.toNat] ∧
      ((xb + k.toNat) % M64) % al = 0 ∧
      ∀ A : Nat, (A : Int) = ev ρ (Lin.add (signed x) (signed (Lin.const k))) → A < M64 → (xb + k.toNat) % M64 = A := by
  obtain ⟨xb, vb, xb_lt, xb_ev, _⟩ := symReg_sound E H wf hx
  obtain ⟨k0, k_lt, vn, _⟩ := symNumber_sound (perm := ctx.contract.perm s0) (st := st) hk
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
    ∃ xb, values (ctx.contract.perm s0) bind st [b, n, .number d] = some [xb, k.toNat, d] ∧
      (isAligned ctx.contract (Lin.add (Lin.add (signed x) (signed (Lin.const k))) (Lin.const d)) 16 = true →
        ((xb + k.toNat + d) % M64) % 16 = 0) ∧
      ∀ A : Nat, (A : Int) = ev ρ (Lin.add (Lin.add (signed x) (signed (Lin.const k))) (Lin.const d)) → A < M64 →
        (xb + k.toNat + d) % M64 = A := by
  obtain ⟨xb, vb, xb_lt, xb_ev, _⟩ := symReg_sound E H wf hx
  obtain ⟨k0, k_lt, vn, _⟩ := symNumber_sound (perm := ctx.contract.perm s0) (st := st) hk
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

theorem symMemWords_shape {ctx : Ctx} {bind : Bind} {s s' : Sym} {args : List Expr} {width : Nat} {l : List Nat} {items rest : Items}
    (h : symMemWords ctx bind s args width items = .ok ((l, s'), rest)) : s'.shape = s.shape := by
  unfold symMemWords at h
  cases ha : symWordAddr ctx bind s args <;> simp only [ha] at h
  · exact (refuse_ok h).elim
  · exact symLoadWords_shape h

theorem symLanes_shape {ctx : Ctx} {bind : Bind} {s s' : Sym} {e : Expr} {l : List Nat} {items rest : Items}
    (h : symLanes ctx bind s e items = .ok ((l, s'), rest)) : s'.shape = s.shape := by
  have hpure : ∀ {xs : List Nat} {s1 : Sym} {it : Items},
      (pure (xs, s1) : V (List Nat × Sym)) it = .ok ((l, s'), rest) → s'.shape = s1.shape := by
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
    split at h; · exact symMemWords_shape h
    split at h
    · rcases args with _ | ⟨a, _ | _⟩ <;> try exact (refuse_ok h).elim
      cases h1 : symReg ctx bind s a <;> simp only [h1] at h
      · exact (refuse_ok h).elim
      · unfold symHalves at h; split at h
        · exact (withTab_shape h).trans (symDivide_shape s _ _)
        · dsimp only at h; split at h
          · obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; exact withTab_shape h
          · exact withTab_shape h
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
        repeat (first | exact (refuse_ok h).elim | exact withTab_shape h | split at h)
      · rename_i y
        split at h; · exact withTab_shape h
        split at h; · exact withTab_shape h
        split at h; · exact withTab_shape h
        split at h
        · split at h; · exact hpure h
          cases ho : orTurns s.terms (x.zip y) <;> simp only [ho] at h
          · exact (refuse_ok h).elim
          · exact withTab_shape h
        · exact (refuse_ok h).elim
    split at h
    · unfold symShuffle at h
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try exact (refuse_ok h).elim
      cases ha : symVec bind s a <;> cases hb : symVec bind s b <;> simp only [ha, hb] at h <;> try exact (refuse_ok h).elim
      rename_i x y
      cases ht : (constWords s.terms y).bind shuffleTurn <;> simp only [ht] at h
      · exact (refuse_ok h).elim
      · exact withTab_shape h
    split at h
    · unfold symSha256 at h
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> try exact (refuse_ok h).elim
      · cases ha : symVec bind s a <;> cases hb : symVec bind s b <;> simp only [ha, hb] at h <;> try exact (refuse_ok h).elim
        repeat (first | exact (refuse_ok h).elim | exact withTab_shape h | split at h)
      · cases ha : symVec bind s a <;> cases hb : symVec bind s b <;> cases hc : symVec bind s c <;> simp only [ha, hb, hc] at h <;> try exact (refuse_ok h).elim
        repeat (first | exact (refuse_ok h).elim | exact withTab_shape h | split at h)
    · unfold symMoved at h
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨i, _ | _⟩⟩⟩ <;> try exact (refuse_ok h).elim
      cases ha : symVec bind s a <;> cases hb : symVec bind s b <;> cases hi : symNumber bind i <;> simp only [ha, hb, hi] at h <;> try exact (refuse_ok h).elim
      repeat (first | exact (refuse_ok h).elim | exact withTab_shape h | exact hpure h | split at h)

theorem symVset_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (bind : Bind) {s s' : Sym} {place v : Expr} {storeClean : Bool}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symStmtC ctx bind s (.vset place v) storeClean items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (base u : Nat) :
    ∃ ρ' st', Carried ctx s0 ρ s ρ' s' st' ∧ execStmt (ctx.contract.perm s0) bind base u st (.vset place v) = some st' ∧
      st'.rip = st.rip ∧
      MemMarkEffect ctx s0 (ctx.contract.perm s0) bind (.vset place v) storeClean ρ s st ρ' s' := by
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
          ⟨Agree.refl _ _, Nat.le_refl _, ?_, ?_, Ext.refl _⟩, ?_, rfl, Or.inl ⟨fun _ _ _ hp => (by cases hp), fun _ Mm => Mm⟩⟩
        · exact { H with
            words := ⟨fun x ids hx k hk => by
               obtain ⟨old, ho, rfl⟩ := forgetHigh_lookup hx
               show (if k < 4 ∨ 16 ≤ x then st.vec x k else _) = _
               by_cases low : x < 16
               · rw [ite_eq_left low, List.length_take] at hk
                 have h4 : k < 4 := by omega
                 rw [ite_eq_left (Or.inl h4), ite_eq_left low]
                 simpa only [List.getD, List.getElem?_take_of_lt h4] using H.words.vec x old ho k (by omega)
               · rw [ite_eq_left (Or.inr (by omega)), ite_eq_right low]
                 rw [ite_eq_right low] at hk
                 exact H.words.vec x old ho k hk⟩
            vecIntact := fun x hx => by
              have h16 : 16 ≤ x := by have := (List.mem_filter.mp hx).2; simpa using this
              funext k; simp only [ite_eq_left (Or.inr h16)]
              exact congrFun (H.vecIntact x (List.mem_filter.mp hx).1) k }
        · exact { wf with words := ⟨wf.words.table, wf.words.atoms,
             fun x ids hx => by
               obtain ⟨old, ho, rfl⟩ := forgetHigh_lookup hx
               obtain ⟨len, lt⟩ := wf.words.vec x old ho
               split
               · exact ⟨Or.inl (by rw [List.length_take]; omega), fun i m => lt i (List.mem_of_mem_take m)⟩
               · exact ⟨len, lt⟩,
             wf.words.rotrs⟩ }
        · simp [execStmt, hn, hu]
      next => exact (refuse_ok h).elim
    next hn =>
      cases hr : vecOf bind n with
      | none => simp only [hr] at h; exact (refuse_ok h).elim
      | some r =>
        simp only [hr] at h
        obtain ⟨⟨l, s1⟩, r1, e1, h⟩ := V.bind_ok h
        obtain ⟨ρ', c, lanes, hl, lt, dn⟩ := symLanes_sound E bind e1 H wf
        have shape : s1.shape = s.shape := symLanes_shape e1
        dsimp only at h
        split at h
        next hlen =>
          have := V.pure_ok h
          injection this with h1 _
          subst h1
          have len : l.length = 4 := by simpa using hlen
          refine ⟨ρ', setVec st r lanes u, ⟨c.agree, c.mono, ?_, ?_, c.ext⟩, ?_, rfl, Or.inl ⟨fun _ _ _ hp => (by cases hp), fun _ Mm => MemMarksOk.carry (s := s) (s' := s1) shape wf c.agree Mm⟩⟩
          · exact { c.holds with
              words := ⟨fun x ids hx k hk => by
                 show (if x = r then (if k < 4 then lanes.getD k 0 else _) else st.vec x k) = _
                 rcases lookup_cons_cases hx with ⟨e, e2⟩ | ⟨ne, hx'⟩
                 · have h4 : k < 4 := by simpa only [e2, len] using hk
                   rw [if_pos e, if_pos h4, e2]; exact dn k h4
                 · rw [if_neg ne]; exact c.holds.words.vec x ids hx' k hk⟩
              vecIntact := fun x hx => by
                have hne : x ≠ r := by have := (List.mem_filter.mp hx).2; simpa using this
                funext k; simp only [setVec, ite_eq_right hne]
                exact congrFun (c.holds.vecIntact x (List.mem_filter.mp hx).1) k }
          · exact { c.wf with words := ⟨c.wf.words.table, c.wf.words.atoms,
               fun x ids hx => by
                 rcases lookup_cons_cases hx with ⟨e, e2⟩ | ⟨ne, hx'⟩
                 · rw [e2]; exact ⟨Or.inl len, lt⟩
                 · exact c.wf.words.vec x ids hx',
               c.wf.words.rotrs⟩ }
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
        values (ctx.contract.perm s0) bind st args = some vs → bounded s.nvars addr →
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
          execStmt (ctx.contract.perm s0) bind base u st (.vset (.call f args) v) = some st' ∧ st'.rip = st.rip ∧
          MemMarkEffect ctx s0 (ctx.contract.perm s0) bind (.vset (.call f args) v) storeClean ρ s st ρ' s' := by
      intro args addr vs a_nat hvs hb hsum halign ha hh
      split at hh
      next hf =>
        simp only [beq_iff_eq] at hf; subst f
        cases hl : symVec bind s v <;> simp only [hl] at hh
        · exact (refuse_ok hh).elim
        rename_i l
        obtain ⟨rv, _, lt, hv, hd⟩ := symVec_sound H wf hl
        let lanes := [st.vec rv 0, st.vec rv 1, st.vec rv 2, st.vec rv 3]
        obtain ⟨al, marks, c⟩ := symStoreWords_sound (lanes := lanes) E H wf (by decide) hb hh ha rfl lt (fun j hj => by
          simp only [lanes, vec4_getD hj, hd j hj])
        refine ⟨ρ, _, c, ?_, rfl, Or.inr ⟨_, _, _, vs, _, rfl, rfl, hvs, fun m b _ Mm => hsum ▸ marks m b Mm⟩⟩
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
            obtain ⟨al, marks, c⟩ := symStoreWords_sound (lanes := lanes) E H wf (by decide) hb hh ha rfl lt (fun j hj => by
              simp only [lanes, vec4_getD hj, hd j hj])
            have ha16 : a_nat % 16 = 0 := halign hal
            refine ⟨ρ, _, c, ?_, rfl, Or.inr ⟨_, _, _, vs, _, rfl, rfl, hvs, fun m b _ Mm => hsum ▸ marks m b Mm⟩⟩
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
        obtain ⟨_, _, _, _, hxb⟩ := symReg_sound E H wf hx
        exact hrun vs (bounded_add (bounded_signed hxb) (bounded_signed (bounded_const _ _))) (by simp [sumList])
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
            obtain ⟨_, _, _, _, hxb⟩ := symReg_sound E H wf hx
            exact hrun vs (bounded_add (bounded_add (bounded_signed hxb) (bounded_signed (bounded_const _ _))) (bounded_const _ _)) (by simp [sumList, Nat.add_assoc]) h16 ha h

end Ode
