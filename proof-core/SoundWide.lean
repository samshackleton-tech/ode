import SoundLoad
/-!
# Soundness of 512-bit vector effects

The verifier records term numbers for the lanes it knows. Reading a 512-bit register requires all
sixteen lanes; writing a 128-bit register does not preserve facts about its upper lanes.
-/
namespace Ode
open Arithmetic

theorem symVec512_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} {bind : Bind} {e : Expr} {l : List Nat}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (h : symVec512 bind s e = some l) :
    l.length = 16 ∧ (∀ i ∈ l, i < s.terms.length) ∧
      vecArg512 bind st e = some (l.map (den (inpOf ctx s0) ρ s.terms)) := by
  cases e with
  | name n =>
    simp only [symVec512] at h
    cases hr : vecOf512 bind n with
    | none => simp [hr] at h
    | some r =>
      cases hl : s.vec.lookup r with
      | none => simp [hr, hl] at h
      | some ids =>
        simp only [hr, hl, Option.bind_some, Option.filter_some] at h
        split at h
        next le =>
          injection h with he; subst l
          have len : ids.length = 16 := by simpa using le
          refine ⟨len, (wf.words.vec r ids hl).2, ?_⟩
          simp only [vecArg512, hr, Option.map_some, Option.some.injEq]
          apply List.ext_getElem
          · simp [len]
          · intro k h1 h2
            simp only [List.getElem_map, List.getElem_range]
            have hk : k < ids.length := by simpa only [List.length_map] using h2
            simpa only [List.getD, List.getElem?_eq_getElem hk, Option.getD_some] using H.words.vec r ids hl k hk
        next => cases h
  | number _ => simp [symVec512] at h
  | lane _ _ => simp [symVec512] at h
  | call _ _ => simp [symVec512] at h

/-- The term numbers stand for all sixteen machine lanes. -/
def WideValue (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (s : Sym) (l lanes : List Nat) : Prop :=
  l.length = 16 ∧ (∀ i ∈ l, i < s.terms.length) ∧ lanes = l.map (den (inpOf ctx s0) ρ s.terms)

theorem wideReplicate {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} {r : Row}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : bounded s.nvars r) :
    let made := wAtom r s.tab
    let s' := { s with tab := made.2 }
    Carried ctx s0 ρ s ρ s' st ∧ WideValue ctx s0 ρ s' (List.replicate 16 made.1) (List.replicate 16 (ev ρ r % W32i).toNat) := by
  have h := wAtom_step (inp := inpOf ctx s0) (ρ := ρ) wf.words.ok hb
  exact ⟨Carried.terms H wf h.ext h.ok, by simp [WideValue, h.lt, h.den]⟩

theorem symSpreadScalar16_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (bind : Bind)
    {s s' : Sym} {a : Expr} {items rest : Items} {ρ : Nat → Int} {st : State} {l : List Nat}
    (h : symSpreadScalar16 ctx bind s a items = .ok ((l, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ' x, Carried ctx s0 ρ s ρ' s' st ∧ value (ctx.contract.perm s0) bind st a = some x ∧
      WideValue ctx s0 ρ' s' l (List.replicate 16 (x % W32)) := by
  unfold symSpreadScalar16 at h
  obtain ⟨⟨v, s1⟩, r1, h1, h⟩ := V.bind_ok h
  obtain ⟨ρ1, x, c, hx, sem⟩ := symValue_sound E (symLoad_sound E) bind a h1 H wf
  cases v with
  | lin r =>
    obtain ⟨rfl, rfl⟩ := pure_pair h
    have hs := wAtomK_step_of c.holds c.wf (Ext.refl _) c.wf.words.ok sem.2.2
    have eq : (ev ρ1 r % W32i).toNat = x % W32 := by
      rw [← sem.2.1]
      change ((x : Int) % (W32 : Int)).toNat = x % W32
      rw [← Int.natCast_emod]
      rfl
    exact ⟨ρ1, x, c.then (Carried.terms c.holds c.wf hs.ext hs.ok), hx, eq ▸ (by simp [WideValue, hs.lt, hs.den])⟩
  | equal _ _ => exact (refuse_ok h).elim
  | below _ _ => exact (refuse_ok h).elim

theorem symSpread16_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (bind : Bind)
    {s s' : Sym} {a : Expr} {items rest : Items} {ρ : Nat → Int} {st : State} {l : List Nat}
    (h : symSpread16 ctx bind s a items = .ok ((l, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ' x, Carried ctx s0 ρ s ρ' s' st ∧ value (ctx.contract.perm s0) bind st a = some x ∧
      WideValue ctx s0 ρ' s' l (List.replicate 16 (x % W32)) := by
  cases a with
  | number _ | name _ | lane _ _ => exact symSpreadScalar16_sound E bind h H wf
  | call f args =>
    simp only [symSpread16] at h
    split at h
    next hf =>
      simp only [beq_iff_eq] at hf; subst f
      obtain ⟨⟨ids, s1⟩, r1, h1, h⟩ := V.bind_ok h
      obtain ⟨vs, ρ1, vv, al, c, len, lt, dn⟩ := symMemWords_sound E H wf (by decide) h1
      obtain ⟨rfl, rfl⟩ := pure_pair h
      let b := sumList vs % M64
      have hword : Ode.load st.mem b 4 < W32 := load_lt _ _ _
      have h0 : 0 < ids.length := by omega
      have i0 := lt (ids.getD 0 0) (by rw [getD_index h0]; exact List.getElem_mem h0)
      have eq0 := dn 0 (by decide)
      simp only [Nat.mul_zero, Nat.add_zero] at eq0
      refine ⟨ρ1, Ode.load st.mem b 4, c, ?_, ?_⟩
      · simp [value, vv, memSize, b, al]
      · rw [Nat.mod_eq_of_lt hword]
        refine ⟨List.length_replicate, fun i m => ?_, ?_⟩
        · rw [(List.mem_replicate.mp m).2]; exact i0
        · have h0 := eq0
          change Ode.load st.mem b 4 = _ at h0
          rw [List.map_replicate, h0]
    next =>
      split at h
      next hl =>
        -- the low half of a number, as a word, is the number as a word
        simp only [beq_iff_eq] at hl; subst f
        match args, h with
        | [b], h =>
          obtain ⟨ρ', y, c, hy, val⟩ := symSpreadScalar16_sound E bind h H wf
          refine ⟨ρ', y % 2 ^ 32, c, by simp [value, values, hy, memSize, prim], ?_⟩
          have e : y % 2 ^ 32 % W32 = y % W32 := by unfold W32; exact Nat.mod_mod _ _
          rw [e]; exact val
        | [], h => exact (refuse_ok h).elim
        | _ :: _ :: _, h => exact (refuse_ok h).elim
      next => exact symSpreadScalar16_sound E bind h H wf

/-- Lane-wise arithmetic uses the existing word terms and their soundness lemmas. -/
theorem symLaneTerms_sound {α : Type} {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s s' : Sym} {l : List Nat}
    {mk : α → Tab → Nat × Tab} {xs : List α} {val : α → Nat} {items rest : Items}
    (h : symLaneTerms s mk xs items = .ok ((l, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xlen : xs.length = 16)
    (step : ∀ a ∈ xs, ∀ T : Tab, Ext s.terms T.list → TableOk s.nvars T.list →
      Step (inpOf ctx s0) ρ s.nvars T.list (mk a T).2.list (mk a T).1 (val a)) :
    Carried ctx s0 ρ s ρ s' st ∧ WideValue ctx s0 ρ s' l (xs.map val) := by
  unfold symLaneTerms at h
  obtain ⟨rfl, rfl⟩ := pure_pair h
  obtain ⟨e, ok, len, lt, dn⟩ := termsOf_step xs s.tab step (Ext.refl _) wf.words.ok
  refine ⟨Carried.terms H wf e ok, len.trans xlen, lt, ?_⟩
  apply List.ext_getElem
  · simp [len]
  · intro k h1 h2
    have hmk : k < (termsOf mk xs s.tab).1.length := by simpa only [List.length_map] using h2
    simpa only [List.getElem_map, List.getD, List.getElem?_eq_getElem hmk, Option.getD_some] using (dn k (by simpa using h1)).symm

theorem symPair512_ok {bind : Bind} {s s' : Sym} {a b : Expr} {f : List Nat → List Nat → V (List Nat × Sym)}
    {items rest : Items} {l : List Nat} (h : symPair512 bind s a b f items = .ok ((l, s'), rest)) :
    ∃ x y, symVec512 bind s a = some x ∧ symVec512 bind s b = some y ∧ f x y items = .ok ((l, s'), rest) := by
  unfold symPair512 at h
  cases hx : symVec512 bind s a <;> cases hy : symVec512 bind s b <;> simp only [hx, hy] at h
  all_goals first | exact (refuse_ok h).elim | exact ⟨_, _, rfl, rfl, h⟩

theorem symNumber_notWide {bind : Bind} {e : Expr} {n : Int} (h : symNumber bind e = some n) :
    ∀ st, vecArg512 bind st e = none := by
  intro st
  cases e with
  | name name =>
    by_cases hX : name = "X512"
    · simp [symNumber, isNumberLetter, hX] at h
    by_cases hY : name = "Y512"
    · simp [symNumber, isNumberLetter, hY] at h
    by_cases hZ : name = "Z512"
    · simp [symNumber, isNumberLetter, hZ] at h
    by_cases hM : name = "M"
    · simp [symNumber, isNumberLetter, hM] at h
    simp [vecArg512, vecOf512, maskOf, hX, hY, hZ, hM]
  | number _ | lane _ _ | call _ _ => rfl

@[local simp] theorem mapM_some {α β : Type} (xs : List α) (f : α → β) :
    xs.mapM (fun a => some (f a)) = some (xs.map f) := List.mapM_pure (m := Option)

/-- One operation on each pair of words of two lists of sixteen known terms. -/
theorem eachTerms_sound {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s s' : Sym} {l x y : List Nat}
    {mk : Nat → Nat → Tab → Nat × Tab} {fn : Nat → Nat → Nat}
    {items rest : Items} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (lx : x.length = 16) (ly : y.length = 16) (ltx : ∀ i ∈ x, i < s.terms.length) (lty : ∀ i ∈ y, i < s.terms.length)
    (h : symLaneTerms s (fun (q : Nat × Nat) => mk q.1 q.2) (x.zip y) items = .ok ((l, s'), rest))
    (step : ∀ (T : Tab) (p q : Nat), TableOk s.nvars T.list → p < T.list.length → q < T.list.length →
      Step (inpOf ctx s0) ρ s.nvars T.list (mk p q T).2.list (mk p q T).1
        (fn (den (inpOf ctx s0) ρ T.list p) (den (inpOf ctx s0) ρ T.list q))) :
    Carried ctx s0 ρ s ρ s' st ∧
      WideValue ctx s0 ρ s' l ((x.zip y).map fun p => fn (den (inpOf ctx s0) ρ s.terms p.1) (den (inpOf ctx s0) ρ s.terms p.2)) := by
  let d := den (inpOf ctx s0) ρ s.terms
  let val (p : Nat × Nat) := fn (d p.1) (d p.2)
  exact symLaneTerms_sound (val := val) h H wf (by simp [lx, ly]) (by
    intro p mp T e ok
    obtain ⟨mx, my⟩ := List.of_mem_zip mp
    have bx := ltx _ mx
    have by' := lty _ my
    have z := step T p.1 p.2 ok (Nat.lt_of_lt_of_le bx e.le) (Nat.lt_of_lt_of_le by' e.le)
    simpa only [val, d, den_ext wf.words.table e bx, den_ext wf.words.table e by'] using z)

theorem symEachOp_sound {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s s' : Sym} {l x y : List Nat} {op : String}
    {items rest : Items} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (lx : x.length = 16) (ly : y.length = 16) (ltx : ∀ i ∈ x, i < s.terms.length) (lty : ∀ i ∈ y, i < s.terms.length)
    (h : symEachOp s op x y items = .ok ((l, s'), rest)) :
    ∃ fn : Nat → Nat → Nat, (∀ p q, prim32 op p q = some (fn p q)) ∧ Carried ctx s0 ρ s ρ s' st ∧
      WideValue ctx s0 ρ s' l ((x.zip y).map fun p => fn (den (inpOf ctx s0) ρ s.terms p.1) (den (inpOf ctx s0) ρ s.terms p.2)) := by
  unfold symEachOp at h
  split at h
  next hA =>
    simp only [beq_iff_eq] at hA
    subst op
    exact ⟨fun p q => (p + q) % W32, fun _ _ => rfl,
      eachTerms_sound (fn := fun p q => (p + q) % W32) H wf lx ly ltx lty h (fun _ _ _ ok hp hq => wAdd_step (inpOf_lt ctx s0) ok hp hq)⟩
  next =>
    split at h
    next hX =>
      simp only [beq_iff_eq] at hX
      subst op
      exact ⟨fun p q => p ^^^ q, fun _ _ => rfl,
        eachTerms_sound (fn := fun p q => p ^^^ q) H wf lx ly ltx lty h (fun _ _ _ ok hp hq => wXor_step ok hp hq)⟩
    next =>
      split at h
      next hA =>
        simp only [beq_iff_eq] at hA
        subst op
        exact ⟨fun p q => p &&& q, fun _ _ => rfl,
          eachTerms_sound (fn := fun p q => p &&& q) H wf lx ly ltx lty h (fun _ _ _ ok hp hq => wAnd_step ok hp hq)⟩
      next =>
        split at h
        next hU =>
          simp only [beq_iff_eq] at hU
          subst op
          exact ⟨fun p q => if p < q then 1 else 0, fun _ _ => rfl,
            eachTerms_sound (fn := fun p q => if p < q then 1 else 0) H wf lx ly ltx lty h (fun _ _ _ ok hp hq => wUlt_step ok hp hq)⟩
        next => exact (refuse_ok h).elim

/-- Terms made lane by lane change no register's lanes. -/
theorem symLaneTerms_vec {α : Type} {s s' : Sym} {l : List Nat} {mk : α → Tab → Nat × Tab} {xs : List α} {items rest : Items}
    (h : symLaneTerms s mk xs items = .ok ((l, s'), rest)) : s'.vec = s.vec := by
  unfold symLaneTerms at h
  obtain ⟨rfl, rfl⟩ := pure_pair h
  rfl

theorem symEachOp_vec {s s' : Sym} {l x y : List Nat} {op : String} {items rest : Items}
    (h : symEachOp s op x y items = .ok ((l, s'), rest)) : s'.vec = s.vec := by
  unfold symEachOp at h
  split at h
  · exact symLaneTerms_vec h
  · split at h
    · exact symLaneTerms_vec h
    · split at h
      · exact symLaneTerms_vec h
      · split at h
        · exact symLaneTerms_vec h
        · exact (refuse_ok h).elim

theorem symVec512_vec {bind : Bind} {s s' : Sym} (hv : s'.vec = s.vec) (e : Expr) : symVec512 bind s' e = symVec512 bind s e := by
  cases e <;> simp [symVec512, hv]

theorem getD_map_index {xs : List Nat} {k : Nat} (h : k < xs.length) (d : Nat → Nat) :
    (xs.map d).getD k 0 = d (xs.getD k 0) := by
  rw [getD_index (by simpa using h), getD_index h, List.getElem_map]

theorem flatMap_congr_in {α β : Type} {f g : α → List β} {xs : List α} (h : ∀ x ∈ xs, f x = g x) :
    xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h x (List.mem_cons_self ..), ih (fun y my => h y (List.mem_cons_of_mem _ my))]

theorem wideInQuarters {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {x y pick : List Nat}
    (lx : x.length = 16) (ly : y.length = 16) (ltx : ∀ i ∈ x, i < s.terms.length) (lty : ∀ i ∈ y, i < s.terms.length)
    (lp : pick.length = 4) :
    let d := den (inpOf ctx s0) ρ s.terms
    WideValue ctx s0 ρ s (inQuarters x y pick) (inQuarters (x.map d) (y.map d) pick) := by
  dsimp only
  refine ⟨by simp [inQuarters, List.length_flatMap, lp, List.map_const'], ?_, ?_⟩
  · intro i hi
    simp only [inQuarters] at hi
    obtain ⟨q, hq, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    have bq := List.mem_range.mp hq
    have b : 4 * q + j % 4 < 16 := by omega
    split
    · rw [getD_index (by omega)]
      exact ltx _ (List.getElem_mem (by omega))
    · rw [getD_index (by omega)]
      exact lty _ (List.getElem_mem (by omega))
  · unfold inQuarters
    rw [List.map_flatMap]
    apply flatMap_congr_in
    intro q mq
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro j _
    have bq := List.mem_range.mp mq
    have b : 4 * q + j % 4 < 16 := by omega
    split
    · exact getD_map_index (by omega) _
    · exact getD_map_index (by omega) _

theorem wideQuarters {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {x y : List Nat}
    (lx : x.length = 16) (ly : y.length = 16) (ltx : ∀ i ∈ x, i < s.terms.length) (lty : ∀ i ∈ y, i < s.terms.length) (n : Nat) :
    let d := den (inpOf ctx s0) ρ s.terms
    WideValue ctx s0 ρ s (quarters x y n) (quarters (x.map d) (y.map d) n) := by
  dsimp only
  refine ⟨by simp [quarters], ?_, ?_⟩
  · intro i hi
    simp only [quarters] at hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    have b : 4 * (n / 4 ^ (j / 4) % 4) + j % 4 < 16 := by omega
    split
    · rw [getD_index (by omega)]
      exact ltx _ (List.getElem_mem (by omega))
    · rw [getD_index (by omega)]
      exact lty _ (List.getElem_mem (by omega))
  · simp only [quarters, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro j _
    have b : 4 * (n / 4 ^ (j / 4) % 4) + j % 4 < 16 := by omega
    split
    · exact getD_map_index (by omega) _
    · exact getD_map_index (by omega) _

theorem symShuffle512_sound {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s s' : Sym} {l : List Nat}
    {bind : Bind} {f : String} {args : List Expr} {items rest : Items} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (h : symShuffle512 bind s f args items = .ok ((l, s'), rest)) :
    ∃ lanes, Carried ctx s0 ρ s ρ s' st ∧ lanesOf512 (ctx.contract.perm s0) bind st (.call f args) = some lanes ∧
      WideValue ctx s0 ρ s' l lanes := by
  unfold symShuffle512 at h
  split at h
  next a b p0 p1 p2 p3 =>
    obtain ⟨x, y, hx, hy, he⟩ := symPair512_ok h
    split at he
    next hf =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨rfl, hp⟩ := hf
      obtain ⟨rfl, rfl⟩ := pure_pair he
      obtain ⟨lx, ltx, vx⟩ := symVec512_sound H wf hx
      obtain ⟨ly, lty, vy⟩ := symVec512_sound H wf hy
      exact ⟨_, Carried.here H wf, by simp [lanesOf512, vx, vy, hp], wideInQuarters lx ly ltx lty rfl⟩
    next => exact (refuse_ok he).elim
  next a b i =>
    obtain ⟨x, y, hx, hy, he⟩ := symPair512_ok h
    split at he
    next hf =>
      simp only [beq_iff_eq] at hf
      subst f
      cases hn : symNumber bind i <;> simp only [hn] at he
      · exact (refuse_ok he).elim
      rename_i n
      obtain ⟨rfl, rfl⟩ := pure_pair he
      obtain ⟨lx, ltx, vx⟩ := symVec512_sound H wf hx
      obtain ⟨ly, lty, vy⟩ := symVec512_sound H wf hy
      obtain ⟨_, _, vi, _⟩ := symNumber_sound (perm := ctx.contract.perm s0) (st := st) hn
      exact ⟨_, Carried.here H wf, by simp [lanesOf512, vx, vy, vi], wideQuarters lx ly ltx lty n.toNat⟩
    next =>
      split at he
      next hf =>
        simp only [beq_iff_eq] at hf
        subst f
        cases hn : symNumber bind i <;> simp only [hn] at he
        · exact (refuse_ok he).elim
        rename_i n
        obtain ⟨rfl, rfl⟩ := pure_pair he
        obtain ⟨lx, ltx, vx⟩ := symVec512_sound H wf hx
        obtain ⟨ly, lty, vy⟩ := symVec512_sound H wf hy
        obtain ⟨_, _, vi, _⟩ := symNumber_sound (perm := ctx.contract.perm s0) (st := st) hn
        exact ⟨_, Carried.here H wf, by simp [lanesOf512, vx, vy, vi], wideInQuarters lx ly ltx lty rfl⟩
      next => exact (refuse_ok he).elim
  next => exact (refuse_ok h).elim

theorem wideAddress {ctx : Ctx} {p : Program} {s0 st : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {bind : Bind} {b n : Expr} {x : Row} {k : Int}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hx : symReg ctx bind s b = some x) (hk : symNumber bind n = some k) :
    ∃ a, addr512 (ctx.contract.perm s0) bind st "mem512" [b, n] = some a ∧
      ∀ A : Nat, (A : Int) = ev ρ (Lin.add (signed x) (signed (Lin.const k))) → A < M64 → a = A := by
  obtain ⟨xb, vs, ha⟩ := wordAddress_sound E H wf hx hk
  exact ⟨(xb + k.toNat) % M64, by simp [addr512, vs, sumList], ha⟩

theorem symLoad512_sound {ctx : Ctx} {p : Program} {s0 st : State} {ρ : Nat → Int} {s s' : Sym} {l : List Nat}
    {bind : Bind} {args : List Expr} {items rest : Items} (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (h : symMemWords ctx bind s args 16 items = .ok ((l, s'), rest)) :
    ∃ ρ' lanes, Carried ctx s0 ρ s ρ' s' st ∧ lanesOf512 (ctx.contract.perm s0) bind st (.call "mem512" args) = some lanes ∧
      WideValue ctx s0 ρ' s' l lanes := by
  obtain ⟨vs, ρ', vv, al, c, len, lt, dn⟩ := symMemWords_sound E H wf (by decide) h
  let a := sumList vs % M64
  refine ⟨ρ', (List.range 16).map (fun k => Ode.load st.mem (a + 4 * k) 4), c, ?_, len, lt, ?_⟩
  · simp [lanesOf512, memLanes512, addr512, vv, al, a]
  · apply List.ext_getElem
    · simp [len]
    · intro k h1 h2
      have hk : k < 16 := by simpa using h1
      simp only [List.getElem_map, List.getElem_range]
      simpa only [getD_index (by rw [len]; exact hk)] using dn k hk

theorem symMem512_name {ctx : Ctx} {bind : Bind} {s : Sym} {f : String} {args : List Expr} {items : Items}
    {r : (List Nat × Sym) × Items} (h : symMem512 ctx bind s f args items = .ok r) : f = "mem512" := by
  unfold symMem512 at h
  split at h
  next hf => simpa using hf
  next => exact (refuse_ok h).elim

/-- Sixty-four bytes of memory as sixteen words, as the machine reads them. -/
theorem symMem512_sound {ctx : Ctx} {p : Program} {s0 st : State} {ρ : Nat → Int} {s s' : Sym} {l : List Nat}
    {bind : Bind} {f : String} {args : List Expr} {items rest : Items} (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (h : symMem512 ctx bind s f args items = .ok ((l, s'), rest)) :
    ∃ ρ' lanes, Carried ctx s0 ρ s ρ' s' st ∧ lanesOf512 (ctx.contract.perm s0) bind st (.call f args) = some lanes ∧
      WideValue ctx s0 ρ' s' l lanes := by
  obtain rfl := symMem512_name h
  exact symLoad512_sound E H wf (by simpa [symMem512] using h)

theorem symEach512_sound {ctx : Ctx} {p : Program} {s0 st : State} {ρ : Nat → Int} {s s' : Sym} {l : List Nat}
    {bind : Bind} {a b : Expr} {op : String} {items rest : Items} (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (h : symEach512 ctx bind s op a b items = .ok ((l, s'), rest)) :
    ∃ ρ' lanes, Carried ctx s0 ρ s ρ' s' st ∧ lanesOf512 (ctx.contract.perm s0) bind st (.call "each32" [.name op, a, b]) = some lanes ∧
      WideValue ctx s0 ρ' s' l lanes := by
  unfold symEach512 at h
  split at h
  next hr =>
    simp only [beq_iff_eq] at hr
    subst op
    cases hv : symVec512 bind s a <;> cases hn : symNumber bind b <;> simp only [hv, hn] at h
    all_goals try exact (refuse_ok h).elim
    rename_i x n
    obtain ⟨len, lt, vx⟩ := symVec512_sound H wf hv
    obtain ⟨_, _, vn, _⟩ := symNumber_sound (perm := ctx.contract.perm s0) (st := st) hn
    let val (i : Nat) := rotr (den (inpOf ctx s0) ρ s.terms i) (n.toNat % 32)
    obtain ⟨c, vv⟩ := symLaneTerms_sound (val := val) h H wf len (by
      intro i mi T e ok
      have bi := lt i mi
      have z := wRotr_step (inp := inpOf ctx s0) (ρ := ρ) (n := n.toNat % 32) ok (Nat.lt_of_lt_of_le bi e.le) (by omega)
      simpa only [val, den_ext wf.words.table e bi] using z)
    refine ⟨ρ, _, c, ?_, vv⟩
    cases b with
    | call _ _ => simp [symNumber] at hn
    | lane _ _ => simp [symNumber] at hn
    | number _ => simp [lanesOf512, vx, symNumber_notWide hn st, vn, prim32, List.map_map, val, Function.comp_def]
    | name _ => simp [lanesOf512, vx, symNumber_notWide hn st, vn, prim32, List.map_map, val, Function.comp_def]
  next =>
    split at h
    next f args =>
      -- the second operand is read from memory, and then the register is looked up
      obtain ⟨⟨y, s1⟩, r1, h1, h⟩ := V.bind_ok h
      obtain ⟨ρ1, lanesY, c1, evy, ly, lty, rfl⟩ := symMem512_sound E H wf h1
      simp only at h
      cases hx : symVec512 bind s1 a <;> simp only [hx] at h
      · exact (refuse_ok h).elim
      rename_i x
      obtain ⟨lx, ltx, evx⟩ := symVec512_sound c1.holds c1.wf hx
      obtain ⟨fn, prim, c2, val⟩ := symEachOp_sound c1.holds c1.wf lx ly ltx lty h
      refine ⟨ρ1, _, c1.then c2, ?_, val⟩
      obtain rfl := symMem512_name h1
      have my : memLanes512 (ctx.contract.perm s0) bind st "mem512" args = some (y.map (den (inpOf ctx s0) ρ1 s1.terms)) := by
        simpa [lanesOf512] using evy
      have nb : vecArg512 bind st (.call "mem512" args) = none := rfl
      simp [lanesOf512, evx, nb, my, prim, List.zip_map, Function.comp_def]
    next =>
      cases hx : symVec512 bind s a <;> cases hy : symVec512 bind s b <;> simp only [hx, hy] at h
      all_goals try exact (refuse_ok h).elim
      rename_i x y
      have he := h
      obtain ⟨lx, ltx, evx⟩ := symVec512_sound H wf hx
      obtain ⟨ly, lty, evy⟩ := symVec512_sound H wf hy
      obtain ⟨fn, prim, c, val⟩ := symEachOp_sound H wf lx ly ltx lty he
      refine ⟨ρ, _, c, ?_, val⟩
      simp [lanesOf512, evx, evy, prim, List.zip_map, Function.comp_def]

theorem symLanes512_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (bind : Bind)
    {s s' : Sym} {v : Expr} {items rest : Items} {ρ : Nat → Int} {st : State} {l : List Nat}
    (h : symLanes512 ctx bind s v items = .ok ((l, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ' lanes, Carried ctx s0 ρ s ρ' s' st ∧ lanesOf512 (ctx.contract.perm s0) bind st v = some lanes ∧
      WideValue ctx s0 ρ' s' l lanes := by
  cases v with
  | number _ => simp only [symLanes512] at h; exact (refuse_ok h).elim
  | lane _ _ => simp only [symLanes512] at h; exact (refuse_ok h).elim
  | name n =>
    simp only [symLanes512] at h
    cases hv : symVec512 bind s (.name n) <;> simp only [hv] at h
    · exact (refuse_ok h).elim
    · obtain ⟨rfl, rfl⟩ := pure_pair h
      obtain ⟨len, lt, move⟩ := symVec512_sound H wf hv
      exact ⟨ρ, _, Carried.here H wf, move, len, lt, rfl⟩
  | call f args =>
    simp only [symLanes512] at h
    split at h
    next hz =>
      obtain ⟨rfl, rfl⟩ := pure_pair h
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hz
      obtain ⟨rfl, rfl⟩ := hz
      obtain ⟨c, val⟩ := wideReplicate H wf (bounded_const s.nvars 0)
      exact ⟨ρ, _, c, rfl, by simpa [ev_const] using val⟩
    next =>
      split at h
      next hf =>
        have hf' : f = "spread16" := by simpa using hf
        subst f
        split at h
        next =>
          split at h
          next hg =>
            simp only [beq_iff_eq] at hg
            subst_vars
            obtain ⟨ρ', x, c, eval, val⟩ := symSpread16_sound E bind h H wf
            exact ⟨ρ', _, c, by simp [lanesOf512, eval], val⟩
          next => exact (refuse_ok h).elim
        next => exact (refuse_ok h).elim
      next =>
        split at h
        next hf =>
          simp only [beq_iff_eq] at hf
          subst f
          split at h
          next =>
            exact symEach512_sound E H wf h
          next => exact (refuse_ok h).elim
        next =>
          split at h
          next => exact symMem512_sound E H wf h
          next =>
            split at h
            next hc =>
              -- an operation under a mask: its result where the mask's lane is not 0, else what was there
              have hf' : f = "choose16" := by simpa using hc
              subst f
              split at h
              next m g op a b c _ =>
                split at h
                next hg =>
                  simp only [beq_iff_eq] at hg
                  subst g
                  cases hk : symVec512 bind s m <;> cases hx : symVec512 bind s a <;> cases hy : symVec512 bind s b <;>
                    cases ho : symVec512 bind s c <;> simp only [hk, hx, hy, ho] at h
                  all_goals try exact (refuse_ok h).elim
                  rename_i k x y old
                  obtain ⟨⟨new, s1⟩, r1, h1, h2⟩ := V.bind_ok h
                  simp only at h2
                  obtain ⟨lx, ltx, evx⟩ := symVec512_sound H wf hx
                  obtain ⟨ly, lty, evy⟩ := symVec512_sound H wf hy
                  obtain ⟨fn, prim, c1, ln, ltn, vn⟩ := symEachOp_sound H wf lx ly ltx lty h1
                  have hv := symEachOp_vec h1
                  rw [← symVec512_vec hv] at hk ho
                  obtain ⟨lk, ltk, evk⟩ := symVec512_sound c1.holds c1.wf hk
                  obtain ⟨lo, lto, evo⟩ := symVec512_sound c1.holds c1.wf ho
                  let d1 := den (inpOf ctx s0) ρ s1.terms
                  let val (p : Nat × Nat × Nat) := if d1 p.1 = 0 then d1 p.2.2 else d1 p.2.1
                  obtain ⟨c2, vv⟩ := symLaneTerms_sound (val := val) h2 c1.holds c1.wf (by simp [lk, ln, lo]) (by
                    intro p mp T e ok
                    have mr := (List.of_mem_zip mp).2
                    have b1 := ltk _ (List.of_mem_zip mp).1
                    have b2 := ltn _ (List.of_mem_zip mr).1
                    have b3 := lto _ (List.of_mem_zip mr).2
                    have z := wSel_step (inp := inpOf ctx s0) (ρ := ρ) (m := p.1) (a := p.2.1) (b := p.2.2) ok
                      (Nat.lt_of_lt_of_le b1 e.le) (Nat.lt_of_lt_of_le b2 e.le) (Nat.lt_of_lt_of_le b3 e.le)
                    simpa only [val, d1, den_ext c1.wf.words.table e b1, den_ext c1.wf.words.table e b2,
                      den_ext c1.wf.words.table e b3] using z)
                  refine ⟨ρ, _, c1.then c2, ?_, vv⟩
                  have en : (x.zip y).mapM (fun (pq : Nat × Nat) =>
                      prim32 op (den (inpOf ctx s0) ρ s.terms pq.1) (den (inpOf ctx s0) ρ s.terms pq.2)) = some (new.map d1) := by
                    rw [← vn]; simp [prim]
                  simp [lanesOf512, evk, evx, evy, evo, en, List.zip_map, List.map_map, Function.comp_def, val]
                  intro _ _ _ _; rfl
                next => exact (refuse_ok h).elim
              next => exact (refuse_ok h).elim
            next =>
              obtain ⟨lanes, c, eval, val⟩ := symShuffle512_sound H wf h
              exact ⟨ρ, lanes, c, eval, val⟩

theorem lanesOf512_of_vecArg {perm : Perm} {bind : Bind} {st : State} {v : Expr} {lanes : List Nat}
    (h : vecArg512 bind st v = some lanes) : lanesOf512 perm bind st v = some lanes := by
  cases v with
  | name _ => exact h
  | number _ | lane _ _ | call _ _ => simp [vecArg512] at h

private theorem symEachOp_shape {s s' : Sym} {op : String} {x y l : List Nat} {items rest : Items}
    (h : symEachOp s op x y items = .ok ((l, s'), rest)) : s'.shape = s.shape := by
  unfold symEachOp symLaneTerms at h
  repeat (first | exact (refuse_ok h).elim | exact withTab_shape h | split at h)

private theorem symMem512_shape {ctx : Ctx} {bind : Bind} {s s' : Sym} {f : String} {args : List Expr} {l : List Nat} {items rest : Items}
    (h : symMem512 ctx bind s f args items = .ok ((l, s'), rest)) : s'.shape = s.shape := by
  unfold symMem512 at h
  split at h
  · exact symMemWords_shape h
  · exact (refuse_ok h).elim

private theorem symSpreadScalar16_shape {ctx : Ctx} {bind : Bind} {s s' : Sym} {a : Expr} {l : List Nat} {items rest : Items}
    (h : symSpreadScalar16 ctx bind s a items = .ok ((l, s'), rest)) : s'.shape = s.shape := by
  unfold symSpreadScalar16 at h
  obtain ⟨⟨v, s1⟩, _, e1, h⟩ := V.bind_ok h
  cases v with
  | lin _ => exact (withTab_shape h).trans (symValue_shape a e1)
  | equal _ _ | below _ _ => exact (refuse_ok h).elim

theorem symLanes512_shape {ctx : Ctx} {bind : Bind} {s s' : Sym} {e : Expr} {l : List Nat} {items rest : Items}
    (h : symLanes512 ctx bind s e items = .ok ((l, s'), rest)) : s'.shape = s.shape := by
  have hpure : ∀ {xs : List Nat} {s1 : Sym} {it : Items},
      (pure (xs, s1) : V (List Nat × Sym)) it = .ok ((l, s'), rest) → s'.shape = s1.shape := by
    intro xs s1 it hp; have := V.pure_ok hp; injection this with h1 _; injection h1 with _ hs; subst hs; rfl
  cases e with
  | number _ | lane _ _ => simp only [symLanes512] at h; exact (refuse_ok h).elim
  | name n =>
    simp only [symLanes512] at h
    cases hv : symVec512 bind s (.name n) <;> simp only [hv] at h
    · exact (refuse_ok h).elim
    · exact hpure h
  | call f args =>
    simp only [symLanes512] at h
    split at h; · exact withTab_shape h
    split at h
    · rcases args with _ | ⟨a0, _ | _⟩
      · dsimp only at h; exact (refuse_ok h).elim
      · cases a0 with
        | call g as =>
          rcases as with _ | ⟨a, _ | _⟩
          · dsimp only at h; exact (refuse_ok h).elim
          · dsimp only at h; split at h
            · cases a with
              | call g' as' =>
                unfold symSpread16 at h; dsimp only at h
                split at h
                · obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
                  exact (hpure h).trans (symMemWords_shape e1)
                · split at h
                  · rcases as' with _ | ⟨a', _ | _⟩ <;> try (dsimp only at h; exact (refuse_ok h).elim)
                    exact symSpreadScalar16_shape h
                  · exact symSpreadScalar16_shape h
              | _ => unfold symSpread16 at h; exact symSpreadScalar16_shape h
            · exact (refuse_ok h).elim
          · dsimp only at h; exact (refuse_ok h).elim
        | _ => dsimp only at h; exact (refuse_ok h).elim
      · simp at h; exact (refuse_ok h).elim
    split at h
    · rcases args with _ | ⟨op0, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩ <;> try (simp at h; exact (refuse_ok h).elim)
      cases op0 with
      | name op =>
        simp only [symEach512, symLaneTerms] at h
        split at h
        · cases ha : symVec512 bind s a <;> cases hb : symNumber bind b <;> simp only [ha, hb] at h <;>
            first | exact (refuse_ok h).elim | exact withTab_shape h
        · cases b with
          | call bf bargs =>
            dsimp only at h
            obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
            cases ha : symVec512 bind s1 a <;> simp only [ha] at h
            · exact (refuse_ok h).elim
            · exact (symEachOp_shape h).trans (symMem512_shape e1)
          | name bn =>
            dsimp only at h
            cases ha : symVec512 bind s a <;> cases hb : symVec512 bind s (.name bn) <;> simp only [ha, hb] at h <;>
              first | exact (refuse_ok h).elim | exact symEachOp_shape h
          | number bn =>
            dsimp only at h
            cases ha : symVec512 bind s a <;> cases hb : symVec512 bind s (.number bn) <;> simp only [ha, hb] at h <;>
              first | exact (refuse_ok h).elim | exact symEachOp_shape h
          | lane bn bk =>
            dsimp only at h
            cases ha : symVec512 bind s a <;> cases hb : symVec512 bind s (.lane bn bk) <;> simp only [ha, hb] at h <;>
              first | exact (refuse_ok h).elim | exact symEachOp_shape h
      | _ => simp at h; exact (refuse_ok h).elim
    split at h; · exact symMem512_shape h
    split at h
    · rcases args with _ | ⟨m, _ | ⟨opE, _ | ⟨c, _ | _⟩⟩⟩ <;> try (simp at h; exact (refuse_ok h).elim)
      cases opE with
      | call g as =>
        rcases as with _ | ⟨op0, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩ <;> try (simp at h; exact (refuse_ok h).elim)
        cases op0 with
        | name op =>
          dsimp only at h; split at h
          · cases hm : symVec512 bind s m <;> cases ha : symVec512 bind s a <;> cases hb : symVec512 bind s b <;> cases hc : symVec512 bind s c <;>
              simp only [hm, ha, hb, hc] at h <;> try exact (refuse_ok h).elim
            obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
            exact (withTab_shape h).trans (symEachOp_shape e1)
          · exact (refuse_ok h).elim
        | _ => simp at h; exact (refuse_ok h).elim
      | _ => simp at h; exact (refuse_ok h).elim
    · rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c0, rest0⟩⟩⟩
      · simp only [symShuffle512] at h; exact (refuse_ok h).elim
      · simp only [symShuffle512] at h; exact (refuse_ok h).elim
      · simp only [symShuffle512] at h; exact (refuse_ok h).elim
      · cases rest0 with
        | nil =>
          simp only [symShuffle512, symPair512] at h
          cases ha : symVec512 bind s a <;> cases hb : symVec512 bind s b <;> simp only [ha, hb] at h <;> try exact (refuse_ok h).elim
          split at h
          · cases hc : symNumber bind c0 <;> simp only [hc] at h; · exact (refuse_ok h).elim
            exact hpure h
          · split at h
            · cases hc : symNumber bind c0 <;> simp only [hc] at h; · exact (refuse_ok h).elim
              exact hpure h
            · exact (refuse_ok h).elim
        | cons c1 rest1 =>
          cases rest1 with
          | nil => simp only [symShuffle512] at h; exact (refuse_ok h).elim
          | cons c2 rest2 =>
            cases rest2 with
            | nil => simp only [symShuffle512] at h; exact (refuse_ok h).elim
            | cons c3 rest3 =>
              cases rest3 with
              | cons _ _ => simp only [symShuffle512] at h; exact (refuse_ok h).elim
              | nil =>
                cases c0 with
                | number _ =>
                  cases c1 with
                  | number _ =>
                    cases c2 with
                    | number _ =>
                      cases c3 with
                      | number _ =>
                        simp only [symShuffle512, symPair512] at h
                        cases ha : symVec512 bind s a <;> cases hb : symVec512 bind s b <;> simp only [ha, hb] at h <;> try exact (refuse_ok h).elim
                        split at h
                        · exact hpure h
                        · exact (refuse_ok h).elim
                      | name _ | lane _ _ | call _ _ => simp only [symShuffle512] at h; exact (refuse_ok h).elim
                    | name _ | lane _ _ | call _ _ => simp only [symShuffle512] at h; exact (refuse_ok h).elim
                  | name _ | lane _ _ | call _ _ => simp only [symShuffle512] at h; exact (refuse_ok h).elim
                | name _ | lane _ _ | call _ _ => simp only [symShuffle512] at h; exact (refuse_ok h).elim

private theorem addr512_sumList {perm : Perm} {bind : Bind} {st : State} {f : String} {args : List Expr} {a : Nat} {vs : List Nat}
    (va : addr512 perm bind st f args = some a) (hvs : values perm bind st args = some vs) :
    sumList vs % M64 = a := by
  simp [addr512, hvs] at va
  exact va.2

theorem symVset512_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (bind : Bind) {s s' : Sym} {place v : Expr} {storeClean : Bool}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symStmtC ctx bind s (.vset512 place v) storeClean items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (base u : Nat) :
    ∃ ρ' st', Carried ctx s0 ρ s ρ' s' st' ∧ execStmt (ctx.contract.perm s0) bind base u st (.vset512 place v) = some st' ∧
      st'.rip = st.rip ∧
      MemMarkEffect ctx s0 (ctx.contract.perm s0) bind (.vset512 place v) storeClean ρ s st ρ' s' := by
  cases place with
  | number _ => simp only [symStmtC] at h; exact (refuse_ok h).elim
  | lane _ _ => simp only [symStmtC] at h; exact (refuse_ok h).elim
  | call f args =>
    rcases args with _ | ⟨b, _ | ⟨n, _ | ⟨_, _⟩⟩⟩
    · simp only [symStmtC] at h; exact (refuse_ok h).elim
    · simp only [symStmtC] at h; exact (refuse_ok h).elim
    · simp only [symStmtC] at h
      split at h
      next hf =>
        simp only [beq_iff_eq] at hf
        subst f
        cases hv : symVec512 bind s v <;> cases hx : symReg ctx bind s b <;> cases hk : symNumber bind n <;> simp only [hv, hx, hk] at h
        all_goals try exact (refuse_ok h).elim
        rename_i l x k
        obtain ⟨len, lt, src⟩ := symVec512_sound H wf hv
        let d := den (inpOf ctx s0) ρ s.terms
        let lanes := l.map d
        have load := lanesOf512_of_vecArg (perm := ctx.contract.perm s0) src
        have hl : lanes.length = 16 := by simp [lanes, len]
        obtain ⟨a, va, ha⟩ := wideAddress E H wf hx hk
        obtain ⟨_, _, _, _, hxb⟩ := symReg_sound E H wf hx
        have bad := bounded_add (bounded_signed hxb) (bounded_signed (bounded_const s.nvars k))
        obtain ⟨vs, hvs⟩ : ∃ vs, values (ctx.contract.perm s0) bind st [b, n] = some vs := by
          obtain ⟨_, h1, _⟩ := wordAddress_sound E H wf hx hk; exact ⟨_, h1⟩
        obtain ⟨al, marks, c⟩ := symStoreWords_sound E H wf (by decide) bad h ha hl lt (fun j hj => getD_map_index (by omega) d)
        refine ⟨ρ, _, c, ?_, rfl, Or.inr ⟨_, _, _, vs, _, rfl, rfl, hvs, fun m b _ Mm => addr512_sumList va hvs ▸ marks m b Mm⟩⟩
        simp [execStmt, execVec512, load, len, va, al, lanes, d]
      next =>
        split at h
        next hf =>
          simp only [beq_iff_eq] at hf; subst f
          cases hv : symVec512 bind s v <;> cases hx : symReg ctx bind s b <;> cases hk : symNumber bind n <;> simp only [hv, hx, hk] at h
          all_goals try exact (refuse_ok h).elim
          rename_i l x k
          obtain ⟨len, lt, src⟩ := symVec512_sound H wf hv
          have load := lanesOf512_of_vecArg (perm := ctx.contract.perm s0) src
          split at h
          next hal =>
            let d := den (inpOf ctx s0) ρ s.terms
            let lanes := l.map d
            have hl : lanes.length = 16 := by simp [lanes, len]
            obtain ⟨xb, vs, h64, ha⟩ := wordAddress_align E H wf hx hk hal (Or.inr rfl)
            have va : addr512 (ctx.contract.perm s0) bind st "mem512a" [b, n] = some ((xb + k.toNat) % M64) := by
              simp [addr512, vs, sumList, h64]
            obtain ⟨_, _, _, _, hxb⟩ := symReg_sound E H wf hx
            have bad := bounded_add (bounded_signed hxb) (bounded_signed (bounded_const s.nvars k))
            obtain ⟨al, marks, c⟩ := symStoreWords_sound E H wf (by decide) bad h ha hl lt (fun j hj => getD_map_index (by omega) d)
            refine ⟨ρ, _, c, ?_, rfl, Or.inr ⟨_, _, _, _, _, rfl, rfl, vs, fun m b _ Mm => addr512_sumList va vs ▸ marks m b Mm⟩⟩
            simp [execStmt, execVec512, load, len, va, al, lanes, d]
          next => exact (refuse_ok h).elim
        next => exact (refuse_ok h).elim
    · simp only [symStmtC] at h; exact (refuse_ok h).elim
  | name n =>
    simp only [symStmtC] at h
    cases hr : vecOf512 bind n <;> simp only [hr] at h
    · exact (refuse_ok h).elim
    rename_i r
    obtain ⟨⟨l, s1⟩, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨ρ', lanes, c, ev, len, lt, eq⟩ := symLanes512_sound E bind e1 H wf
    have shape : s1.shape = s.shape := symLanes512_shape e1
    simp only [len, beq_self_eq_true, ite_true] at h
    have he := V.pure_ok h
    injection he with h1 _; subst s'
    refine ⟨ρ', setVec512 st r lanes, ⟨c.agree, c.mono, ?_, ?_, c.ext⟩, ?_, rfl, Or.inl ⟨fun _ _ _ hp => (by cases hp), fun _ Mm => MemMarksOk.carry (s := s) (s' := s1) shape wf c.agree Mm⟩⟩
    · exact { c.holds with
        words := ⟨fun x ids hx k hk => by
          show (if x = r then lanes.getD k 0 else st.vec x k) = _
          rcases lookup_cons_cases hx with ⟨rfl, rfl⟩ | ⟨ne, hx'⟩
          · rw [ite_eq_left rfl, eq]
            simp only [List.getD, List.getElem?_eq_getElem hk, List.getElem?_map, Option.map_some, Option.getD_some]
          · rw [ite_eq_right ne]; exact c.holds.words.vec x ids hx' k hk⟩
        vecIntact := fun x hx => by
          have hne : x ≠ r := by have := (List.mem_filter.mp hx).2; simpa using this
          funext k; simp only [setVec512, ite_eq_right hne]
          exact congrFun (c.holds.vecIntact x (List.mem_filter.mp hx).1) k }
    · exact { c.wf with words := ⟨c.wf.words.table, c.wf.words.atoms,
         fun x ids hx => by
           rcases lookup_cons_cases hx with ⟨_, rfl⟩ | ⟨_, hx'⟩
           · exact ⟨Or.inr len, lt⟩
           · exact c.wf.words.vec x ids hx',
         c.wf.words.rotrs⟩ }
    · have l16 : lanes.length = 16 := by simp [eq, len]
      simp [execStmt, execVec512, ev, l16, hr]

end Ode
