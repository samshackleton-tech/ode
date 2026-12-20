import Arithmetic
import Arith256Math

/-!
# Soundness of Sparse 254-bit Report-269 Stream Verification (`Arith256Model`)

Defines an independent sparse-stream decoder `parseArith256Stream` producing
`(given, starts, steps)` triples of `Ode.Arithmetic.Row` and `Ode.Arithmetic.Step`,
and proves `streamOk_sound`: whenever `Arith256Spec.streamOk s = 1`, `s` decodes to
a non-empty list of proof groups every one of which satisfies `Ode.Arithmetic.refutes`
and (by `Ode.Arithmetic.refutes_sound`) has no satisfying integer assignment.
-/

namespace Arith256Model
open Ode.Arithmetic Arith256Spec Arith256Math

/-! ## Coordinate-wise `Ode.Arithmetic` list lemmas -/

theorem getD_scale (n : Int) (cs : List Int) (k : Nat) :
    (scale n cs).getD k 0 = n * cs.getD k 0 := by
  induction cs generalizing k with
  | nil => simp [scale]
  | cons c cs ih =>
    cases k with
    | zero => simp [scale]
    | succ k' => simp only [scale, List.getD_cons_succ]; exact ih k'

theorem getD_sum (xs ys : List Int) (k : Nat) :
    (sum xs ys).getD k 0 = xs.getD k 0 + ys.getD k 0 := by
  induction xs generalizing ys k with
  | nil => simp [sum]
  | cons x xs ih =>
    cases ys with
    | nil => simp [sum]
    | cons y ys =>
      cases k with
      | zero => simp [sum]
      | succ k' => simp only [sum, List.getD_cons_succ]; exact ih ys k'

theorem getD_quotient (d : Int) (cs : List Int) (k : Nat) :
    (quotient d cs).getD k 0 = cs.getD k 0 / d := by
  induction cs generalizing k with
  | nil => simp [quotient]
  | cons c cs ih =>
    cases k with
    | zero => simp [quotient]
    | succ k' => simp only [quotient, List.getD_cons_succ]; exact ih k'

theorem getD_combine (a : Int) (p : Row) (b : Int) (q : Row) (k : Nat) :
    (combine a p b q).coeff.getD k 0 = a * p.coeff.getD k 0 + b * q.coeff.getD k 0 := by
  unfold combine; dsimp only
  rw [getD_sum]
  have ha : (if a == 1 then p.coeff else scale a p.coeff).getD k 0 = a * p.coeff.getD k 0 := by
    split
    · next h => rw [beq_iff_eq.mp h, Int.one_mul]
    · exact getD_scale a p.coeff k
  have hb : (if b == 1 then q.coeff else scale b q.coeff).getD k 0 = b * q.coeff.getD k 0 := by
    split
    · next h => rw [beq_iff_eq.mp h, Int.one_mul]
    · exact getD_scale b q.coeff k
  rw [ha, hb]

theorem scale_quotient_eq (d : Int) (cs : List Int)
    (h : ∀ k, d * (cs.getD k 0 / d) = cs.getD k 0) :
    scale d (quotient d cs) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [quotient, scale, List.cons.injEq]
    refine ⟨h 0, ih fun k => h (k + 1)⟩

theorem divide_of_exact (d : Int) (r : Row) (h : ∀ k, d * (r.coeff.getD k 0 / d) = r.coeff.getD k 0) :
    divide d r = some ⟨quotient d r.coeff, r.constant / d⟩ := by
  unfold divide
  by_cases hd1 : d == 1
  · have hdeq : d = 1 := beq_iff_eq.mp hd1
    subst hdeq
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
    cases r with
    | mk cs c =>
      have hq : quotient 1 cs = cs := by
        induction cs with
        | nil => rfl
        | cons x xs ih => simp [quotient, ih]
      simp [hq]
  · simp only [hd1, Bool.false_eq_true, ↓reduceIte, scale_quotient_eq d r.coeff h]

theorem allZero_of_getD (cs : List Int) (h : ∀ k, cs.getD k 0 = 0) : allZero cs = true := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [allZero, Bool.and_eq_true, beq_iff_eq]
    exact ⟨h 0, ih fun k => h (k + 1)⟩

theorem among_of_mem {r : Row} {gs : List Row} (h : r ∈ gs) : among r gs = true := by
  induction gs with
  | nil => contradiction
  | cons g gs ih =>
    simp only [among, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    cases h with
    | head => exact Or.inl ⟨rfl, rfl⟩
    | tail _ hm => exact Or.inr (ih hm)

theorem allAmong_of_subset {given starts : List Row} (h : ∀ r ∈ starts, r ∈ given) :
    allAmong given starts = true := by
  induction starts with
  | nil => rfl
  | cons r rs ih =>
    simp only [allAmong, Bool.and_eq_true]
    exact ⟨among_of_mem (h r (List.mem_cons_self ..)),
           ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-! ## Canonical sparse pairs -> dense `List Int` -/

/-- Build canonical dense coefficient vector from strictly-ascending `(col, val)` pairs. -/
def buildCoeff (cur : Nat) : List (Nat × Int) → List Int
  | [] => []
  | (c, v) :: rest => List.replicate (c - cur) 0 ++ v :: buildCoeff (c + 1) rest

/-- Strictly ascending pairs with `cur ≤ col`, `col < 65536`, and `v ≠ 0`. -/
def PairsSorted (cur : Nat) : List (Nat × Int) → Prop
  | [] => True
  | (c, v) :: rest => cur ≤ c ∧ c < 65536 ∧ v ≠ 0 ∧ PairsSorted (c + 1) rest

theorem getD_replicate_zero (n k : Nat) : (List.replicate n (0 : Int)).getD k 0 = 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k' => simp only [List.replicate_succ, List.getD_cons_succ]; exact ih k'

theorem getD_append_left {xs ys : List Int} {k : Nat} (hk : k < xs.length) :
    (xs ++ ys).getD k 0 = xs.getD k 0 := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k' => simp only [List.cons_append, List.getD_cons_succ]; exact ih (by simp at hk; omega)

theorem getD_append_right {xs ys : List Int} {k : Nat} (hk : xs.length ≤ k) :
    (xs ++ ys).getD k 0 = ys.getD (k - xs.length) 0 := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp at hk
    | succ k' =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons, Nat.succ_sub_succ]
      exact ih (by simp at hk; omega)

/-! ## Binary `0 ∨ 1` helper lemmas for boolean-valued spec validators -/

private theorem sparsePairsOk_bin (s : List Nat) (p cend hasPrev prevCol : Nat) :
    sparsePairsOk s p cend hasPrev prevCol = 0 ∨ sparsePairsOk s p cend hasPrev prevCol = 1 := by
  rw [sparsePairsOk.eq_def]; dsimp only
  split; · exact Or.inr rfl
  · split; · exact Or.inl rfl
    · split; · exact Or.inl rfl
      · split; · exact Or.inl rfl
        · split; · exact Or.inl rfl
          · split; · exact Or.inl rfl
            · split; · exact Or.inl rfl
              · split; · exact Or.inl rfl
                · exact sparsePairsOk_bin s _ cend 1 _
termination_by cend - p
decreasing_by omega

private theorem sparseRowOk_bin (s : List Nat) (p cend tag : Nat) :
    sparseRowOk s p cend tag = 0 ∨ sparseRowOk s p cend tag = 1 := by
  unfold sparseRowOk; dsimp only
  split; · exact Or.inl rfl
  · split; · exact Or.inl rfl
    · split; · exact Or.inl rfl
      · split; · exact Or.inl rfl
        · split; · exact Or.inl rfl
          · split; · exact Or.inl rfl
            · exact sparsePairsOk_bin s _ cend 0 0

private theorem rowInGiven_bin (s : List Nat) (p lim rp rce : Nat) :
    rowInGiven s p lim rp rce = 0 ∨ rowInGiven s p lim rp rce = 1 := by
  rw [rowInGiven.eq_def]; dsimp only
  split; · exact Or.inl rfl
  · split; · exact Or.inl rfl
    · split
      · split; · exact Or.inr rfl
        · exact rowInGiven_bin s _ lim rp rce
      · exact rowInGiven_bin s _ lim rp rce
termination_by lim - p
decreasing_by all_goals omega

private theorem checkQColRows_bin (s : List Nat) (dictStart ql qend nr isConst col idx total : Nat) :
    checkQColRows s dictStart ql qend nr isConst col idx total = 0 ∨
    checkQColRows s dictStart ql qend nr isConst col idx total = 1 := by
  rw [checkQColRows.eq_def]; dsimp only
  split
  · exact Or.inr rfl
  · split
    · split
      · split
        · exact Or.inr rfl
        · exact Or.inl rfl
      · split
        · exact Or.inr rfl
        · exact Or.inl rfl
    · split
      · exact checkQColRows_bin s dictStart ql qend nr isConst col (idx + 1) total
      · split
        · exact Or.inl rfl
        · exact checkQColRows_bin s dictStart ql qend nr isConst col (idx + 1) total
termination_by total - idx

private theorem checkQPremises_bin (s : List Nat) (dictStart gStart ql idsStart pipe nr k : Nat) :
    checkQPremises s dictStart gStart ql idsStart pipe nr k = 0 ∨
    checkQPremises s dictStart gStart ql idsStart pipe nr k = 1 := by
  rw [checkQPremises.eq_def]; dsimp only
  split; · exact Or.inr rfl
  · split; · exact Or.inl rfl
    · split; · exact Or.inl rfl
      · split; · exact Or.inl rfl
        · exact checkQPremises_bin s dictStart gStart ql idsStart pipe nr (k + 1)
termination_by nr - k

private theorem checkQDictRowCols_bin (s : List Nat) (dictStart ql qend nr firstRow total p dce : Nat) :
    checkQDictRowCols s dictStart ql qend nr firstRow total p dce = 0 ∨
    checkQDictRowCols s dictStart ql qend nr firstRow total p dce = 1 := by
  rw [checkQDictRowCols.eq_def]; dsimp only
  split; · exact Or.inr rfl
  · split; · exact Or.inl rfl
    · split; · exact Or.inl rfl
      · split; · exact Or.inl rfl
        · split; · exact Or.inl rfl
          · split; · exact Or.inl rfl
            · exact checkQDictRowCols_bin s dictStart ql qend nr firstRow total _ dce
termination_by dce - p
decreasing_by omega

private theorem checkQAllCols_bin (s : List Nat) (dictStart ql qend idsStart pipe nr firstRow total k : Nat) :
    checkQAllCols s dictStart ql qend idsStart pipe nr firstRow total k = 0 ∨
    checkQAllCols s dictStart ql qend idsStart pipe nr firstRow total k = 1 := by
  rw [checkQAllCols.eq_def]; dsimp only
  split; · exact Or.inr rfl
  · split; · exact Or.inl rfl
    · split; · exact Or.inl rfl
      · split; · exact Or.inl rfl
        · split; · exact Or.inl rfl
          · split; · exact Or.inl rfl
            · split; · exact Or.inl rfl
              · exact checkQAllCols_bin s dictStart ql qend idsStart pipe nr firstRow total (k + 1)
termination_by nr - k

private theorem checkQLine_bin (s : List Nat) (dictStart gStart ql qend nDict : Nat) :
    checkQLine s dictStart gStart ql qend nDict = 0 ∨
    checkQLine s dictStart gStart ql qend nDict = 1 := by
  unfold checkQLine
  let a := skipSp s ql qend
  by_cases h1 : a < ql ∨ a ≥ qend ∨ byteAt s a ≠ 113 ∨ a + 1 ≥ qend ∨ byteAt s (a + 1) ≠ 32
  · exact Or.inl (by dsimp only [a] at h1; simp only [h1, ↓reduceIte])
  · dsimp only [a] at h1; simp only [h1, ↓reduceIte]
    let pipe := findQPipe s (a + 1) qend
    by_cases h2 : pipe < a + 1 ∨ pipe > qend
    · exact Or.inl (by dsimp only [pipe, a] at h2; simp only [h2, ↓reduceIte])
    · dsimp only [pipe, a] at h2; simp only [h2, ↓reduceIte]
      let nr := countQIds s (a + 1) pipe nDict 0
      by_cases h3 : nr = 0
      · exact Or.inl (by dsimp only [nr, pipe, a] at h3; simp only [h3, ↓reduceIte])
      · dsimp only [nr, pipe, a] at h3; simp only [h3, ↓reduceIte]
        let ns := if pipe ≥ qend then nr - 1 else countQSteps s (pipe + 1) qend nr 0
        let firstRow := if ns = 0 then 0 else nr
        by_cases h4 : pipe < qend ∧ ns = 0
        · exact Or.inl (by dsimp only [ns, nr, pipe, a] at h4; simp only [h4, and_self, ↓reduceIte])
        · dsimp only [ns, nr, pipe, a] at h4; simp only [h4, ↓reduceIte]
          by_cases h5 : nr + ns > 256
          · exact Or.inl (by dsimp only [ns, nr, pipe, a] at h5; simp only [h5, ↓reduceIte])
          · dsimp only [ns, nr, pipe, a] at h5; simp only [h5, ↓reduceIte]
            by_cases h6 : checkQPremises s dictStart gStart ql (a + 1) pipe nr 0 = 0
            · exact Or.inl (by dsimp only [nr, pipe, a] at h6; simp only [h6, ↓reduceIte])
            · dsimp only [nr, pipe, a] at h6; simp only [h6, ↓reduceIte]
              by_cases h7 : checkQColRows s dictStart ql qend nr 1 0 firstRow (nr + ns) = 0
              · exact Or.inl (by dsimp only [firstRow, ns, nr, pipe, a] at h7; simp only [h7, ↓reduceIte])
              · dsimp only [firstRow, ns, nr, pipe, a] at h7; simp only [h7, ↓reduceIte]
                exact checkQAllCols_bin s dictStart ql qend (a + 1) pipe nr firstRow (nr + ns) 0

theorem pairsLookup_none_of_lt {cur col : Nat} {ps : List (Nat × Int)}
    (hs : PairsSorted cur ps) (hlt : col < cur) : ps.lookup col = none := by
  induction ps generalizing cur with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    obtain ⟨hle, _, _, htl⟩ := hs
    simp only [List.lookup]
    have hne : (col == c) = false := Bool.eq_false_iff.mpr (by intro h; have := beq_iff_eq.mp h; omega)
    rw [hne]; exact ih htl (by omega)

private theorem mem_of_lookup_eq_some {ps : List (Nat × Int)} {col : Nat} {v : Int}
    (h : ps.lookup col = some v) : (col, v) ∈ ps := by
  induction ps with
  | nil => contradiction
  | cons hd tl ih =>
    rcases hd with ⟨c, w⟩
    simp only [List.lookup] at h
    cases hbc : (col == c)
    · rw [hbc] at h; exact List.mem_cons_of_mem _ (ih h)
    · rw [hbc] at h; injection h with hw
      rw [beq_iff_eq.mp hbc, hw]; exact List.mem_cons_self ..

theorem getD_buildCoeff {cur col : Nat} {ps : List (Nat × Int)}
    (hs : PairsSorted cur ps) (hge : cur ≤ col) :
    (buildCoeff cur ps).getD (col - cur) 0 = (ps.lookup col).getD 0 := by
  induction ps generalizing cur with
  | nil => simp [buildCoeff]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    obtain ⟨hle, _, _, htl⟩ := hs
    unfold buildCoeff
    by_cases hlt : col < c
    · have hk : col - cur < (List.replicate (c - cur) (0 : Int)).length := by simp; omega
      rw [getD_append_left hk, getD_replicate_zero]
      have hne : (col == c) = false := Bool.eq_false_iff.mpr (by intro h; have := beq_iff_eq.mp h; omega)
      simp only [List.lookup, hne]
      rw [pairsLookup_none_of_lt htl (by omega)]; rfl
    · by_cases heq : col = c
      · subst heq
        have hk : (List.replicate (col - cur) (0 : Int)).length ≤ col - cur := by simp
        rw [getD_append_right hk]; simp [List.lookup]
      · have hgt : c + 1 ≤ col := by omega
        have hk : (List.replicate (c - cur) (0 : Int)).length ≤ col - cur := by simp; omega
        rw [getD_append_right hk]
        have hlen : (List.replicate (c - cur) (0 : Int)).length = c - cur := List.length_replicate
        rw [hlen]
        have hsub : col - cur - (c - cur) = (col - (c + 1)) + 1 := by omega
        rw [hsub]
        simp only [List.getD_cons_succ]
        have hne : (col == c) = false := Bool.eq_false_iff.mpr (by intro h; exact heq (beq_iff_eq.mp h))
        simp only [List.lookup, hne]
        exact ih htl hgt

theorem getD_buildCoeff_zero {ps : List (Nat × Int)} (hs : PairsSorted 0 ps) (col : Nat) :
    (buildCoeff 0 ps).getD col 0 = (ps.lookup col).getD 0 := by
  simpa using getD_buildCoeff hs (Nat.zero_le col)

/-! ## Independent sparse-row parser & soundness of `sparseRowOk` / `sparseRowValH` / `sparseRowsEq` -/

def parseSparsePairs (s : List Nat) (p cend : Nat) : Option (List (Nat × Int)) :=
  let a := skipSp s p cend
  if a ≥ cend ∨ a ≥ s.length then some []
  else if a < p then none
  else
    let e := tokEnd s a cend
    if e ≤ a ∨ e > cend then none
    else
      let cp := findColon s a e
      if cp < a ∨ cp + 1 ≥ e then none
      else
        let col := parseSmallNat s a cp 65536
        if col ≥ 65536 then none
        else
          match decode254 (parseS254H s (cp + 1) e 1) (parseS254H s (cp + 1) e 0) with
          | none => none
          | some v =>
            if v = 0 then none
            else (parseSparsePairs s e cend).map ((col, v) :: ·)
termination_by cend - p
decreasing_by dsimp only [a, e] at *; omega

def parseSparseRow (s : List Nat) (p cend tag : Nat) : Option Row :=
  let a := skipSp s p cend
  if a < p ∨ a ≥ cend ∨ a ≥ s.length then none
  else if byteAt s a ≠ tag then none
  else if a + 1 ≥ cend ∨ byteAt s (a + 1) ≠ 32 then none
  else
    let c0 := skipSp s (a + 1) cend
    if c0 < a + 1 ∨ c0 ≥ cend then none
    else
      let c1 := tokEnd s c0 cend
      if c1 < c0 ∨ c1 > cend then none
      else
        match decode254 (parseS254H s c0 c1 1) (parseS254H s c0 c1 0) with
        | none => none
        | some cv =>
          match parseSparsePairs s c1 cend with
          | none => none
          | some ps => some ⟨buildCoeff 0 ps, cv⟩

private theorem parseSparseRow_pairs {s : List Nat} {p cend tag : Nat} {r : Row} {ps : List (Nat × Int)}
    (hr : parseSparseRow s p cend tag = some r)
    (hp : parseSparsePairs s (tokEnd s (skipSp s (skipSp s p cend + 1) cend) cend) cend = some ps) :
    r.coeff = buildCoeff 0 ps := by
  unfold parseSparseRow at hr; dsimp only at hr
  split at hr; · contradiction
  · split at hr; · contradiction
    · split at hr; · contradiction
      · split at hr; · contradiction
        · split at hr; · contradiction
          · split at hr; · contradiction
            · rw [hp] at hr; injection hr with h; rw [← h]

theorem sparsePairsOk_parse (s : List Nat) (p cend hasPrev prevCol : Nat)
    (hok : sparsePairsOk s p cend hasPrev prevCol = 1) :
    ∃ ps, parseSparsePairs s p cend = some ps ∧
      PairsSorted (if hasPrev = 1 then prevCol + 1 else 0) ps ∧
      ∀ col, decode254 (sparseColValH s p cend col 1) (sparseColValH s p cend col 0) =
        some ((ps.lookup col).getD 0) := by
  rw [sparsePairsOk.eq_def] at hok; dsimp only at hok
  rw [parseSparsePairs.eq_def]; dsimp only
  let a := skipSp s p cend
  by_cases h1 : a ≥ cend ∨ a ≥ s.length
  · dsimp only [a] at h1
    simp only [h1, ↓reduceIte]
    refine ⟨[], rfl, trivial, fun col => ?_⟩
    rw [sparseColValH.eq_def, sparseColValH.eq_def]
    simp only [h1, ↓reduceIte, show (0 : Nat) ≠ 1 from by decide]
    exact decode254_zero
  · dsimp only [a] at h1
    simp only [h1, ↓reduceIte] at hok ⊢
    by_cases h2 : a < p
    · dsimp only [a] at h2; simp only [h2, ↓reduceIte] at hok; contradiction
    · dsimp only [a] at h2; simp only [h2, ↓reduceIte] at hok ⊢
      let e := tokEnd s a cend
      by_cases h3 : e ≤ a ∨ e > cend
      · dsimp only [e, a] at h3; simp only [h3, ↓reduceIte] at hok; contradiction
      · dsimp only [e, a] at h3; simp only [h3, ↓reduceIte] at hok ⊢
        let cp := findColon s a e
        by_cases h4 : cp < a ∨ cp + 1 ≥ e
        · dsimp only [cp, e, a] at h4; simp only [h4, ↓reduceIte] at hok; contradiction
        · dsimp only [cp, e, a] at h4; simp only [h4, ↓reduceIte] at hok ⊢
          let col0 := parseSmallNat s a cp 65536
          by_cases h5 : col0 ≥ 65536
          · dsimp only [col0, cp, a] at h5; rw [ite_eq_left_iff.mpr fun h => absurd h5 h] at hok; contradiction
          · dsimp only [col0, cp, a] at h5
            rw [ite_eq_right_iff.mpr fun h => absurd h h5] at hok ⊢
            by_cases h6 : hasPrev = 1 ∧ col0 ≤ prevCol
            · dsimp only [col0, cp, a] at h6; rw [ite_eq_left_iff.mpr fun h => absurd h6 h] at hok; contradiction
            · dsimp only [col0, cp, a] at h6; rw [ite_eq_right_iff.mpr fun h => absurd h h6] at hok
              let vh := parseS254H s (cp + 1) e 1
              let vl := parseS254H s (cp + 1) e 0
              by_cases h7 : vh = 0 ∧ vl = 0
              · dsimp only [vh, vl, cp, e, a] at h7; rw [ite_eq_left_iff.mpr fun h => absurd h7 h] at hok; contradiction
              · dsimp only [vh, vl, cp, e, a] at h7; rw [ite_eq_right_iff.mpr fun h => absurd h h7] at hok
                by_cases h8 : vh = B126 ∧ vl = 0
                · dsimp only [vh, vl, cp, e, a] at h8; rw [ite_eq_left_iff.mpr fun h => absurd h8 h] at hok; contradiction
                · dsimp only [vh, vl, cp, e, a] at h8; rw [ite_eq_right_iff.mpr fun h => absurd h h8] at hok
                  obtain ⟨v, hv⟩ := parseS254H_decode_of_ne_zero h7
                  have hvne : v ≠ 0 := by
                    intro hv0; subst hv0
                    exact h8 (decode254_inj hv decode254_zero)
                  obtain ⟨ps, hps, hsort, hlu⟩ := sparsePairsOk_parse s e cend 1 col0 hok
                  refine ⟨(col0, v) :: ps, ?_, ?_, ?_⟩
                  · change (match decode254 vh vl with | none => none | some v => if v = 0 then none else (parseSparsePairs s e cend).map ((col0, v) :: ·)) = _
                    rw [hv]; simp [hvne, hps]
                  · refine ⟨?_, by dsimp only [col0, cp, e, a] at h5 ⊢; omega, hvne, ?_⟩
                    · split
                      · rename_i hp1; dsimp only [col0, cp, a] at h6 ⊢; omega
                      · exact Nat.zero_le _
                    · simpa using hsort
                  · intro col
                    rw [sparseColValH.eq_def, sparseColValH.eq_def]
                    have hcp_lt : ¬ (cp < a ∨ cp ≥ e) := by dsimp only [cp, e, a] at h4 ⊢; omega
                    dsimp only [cp, e, a] at hcp_lt
                    simp only [h1, h2, h3, hcp_lt, ↓reduceIte]
                    by_cases heqc : col0 = col
                    · dsimp only [col0, cp, a] at heqc
                      rw [ite_eq_left_iff.mpr fun h0 => absurd heqc h0,
                          ite_eq_left_iff.mpr fun h0 => absurd heqc h0]
                      have hbeq : (col == col0) = true := beq_iff_eq.mpr heqc.symm
                      simp only [List.lookup, hbeq, Option.getD_some]
                      exact hv
                    · dsimp only [col0, cp, a] at heqc
                      rw [ite_eq_right_iff.mpr fun h0 => absurd h0 heqc,
                          ite_eq_right_iff.mpr fun h0 => absurd h0 heqc]
                      have hbeq : (col == col0) = false := Bool.eq_false_iff.mpr fun h => heqc (beq_iff_eq.mp h).symm
                      simp only [List.lookup, hbeq]
                      exact hlu col
termination_by cend - p
decreasing_by dsimp only [e, a] at *; omega

theorem sparseRowOk_parse {s : List Nat} {p cend tag : Nat}
    (hok : sparseRowOk s p cend tag = 1) :
    ∃ r ps, parseSparseRow s p cend tag = some r ∧
      r = ⟨buildCoeff 0 ps, r.constant⟩ ∧ PairsSorted 0 ps ∧
      decode254 (sparseRowValH s p cend 1 0 1) (sparseRowValH s p cend 1 0 0) = some r.constant ∧
      ∀ col, decode254 (sparseRowValH s p cend 0 col 1) (sparseRowValH s p cend 0 col 0) =
        some (r.coeff.getD col 0) := by
  unfold sparseRowOk at hok; dsimp only at hok
  unfold parseSparseRow; dsimp only
  let a := skipSp s p cend
  by_cases h1 : a < p ∨ a ≥ cend ∨ a ≥ s.length
  · dsimp only [a] at h1; simp only [h1, ↓reduceIte] at hok; contradiction
  · dsimp only [a] at h1; simp only [h1, ↓reduceIte] at hok ⊢
    by_cases h2 : byteAt s a ≠ tag
    · dsimp only [a] at h2; rw [ite_eq_left_iff.mpr fun h => absurd h2 h] at hok; contradiction
    · dsimp only [a] at h2; rw [ite_eq_right_iff.mpr fun h => absurd h h2] at hok ⊢
      by_cases h3 : a + 1 ≥ cend ∨ byteAt s (a + 1) ≠ 32
      · dsimp only [a] at h3; simp only [h3, ↓reduceIte] at hok; contradiction
      · dsimp only [a] at h3; simp only [h3, ↓reduceIte] at hok ⊢
        let c0 := skipSp s (a + 1) cend
        by_cases h4 : c0 < a + 1 ∨ c0 ≥ cend
        · dsimp only [c0, a] at h4; simp only [h4, ↓reduceIte] at hok; contradiction
        · dsimp only [c0, a] at h4; simp only [h4, ↓reduceIte] at hok ⊢
          let c1 := tokEnd s c0 cend
          by_cases h5 : c1 < c0 ∨ c1 > cend
          · dsimp only [c1, c0, a] at h5; simp only [h5, ↓reduceIte] at hok; contradiction
          · dsimp only [c1, c0, a] at h5; simp only [h5, ↓reduceIte] at hok ⊢
            by_cases h6 : parseS254H s c0 c1 1 = 0 ∧ parseS254H s c0 c1 0 = 0
            · dsimp only [c1, c0, a] at h6; rw [ite_eq_left_iff.mpr fun h => absurd h6 h] at hok; contradiction
            · dsimp only [c1, c0, a] at h6; rw [ite_eq_right_iff.mpr fun h => absurd h h6] at hok
              obtain ⟨cv, hcv⟩ := parseS254H_decode_of_ne_zero h6
              obtain ⟨ps, hps, hsort, hlu⟩ := sparsePairsOk_parse s c1 cend 0 0 hok
              have hsort0 : PairsSorted 0 ps := by simpa using hsort
              have hc0_le : ¬ (c0 < a + 1 ∨ c0 > cend) := by dsimp only [c0, a] at h4 ⊢; omega
              dsimp only [c0, a] at hc0_le
              refine ⟨⟨buildCoeff 0 ps, cv⟩, ps, ?_, rfl, hsort0, ?_, ?_⟩
              · rw [hcv, hps]
              · unfold sparseRowValH
                simp only [h1, hc0_le, h5, ↓reduceIte]
                exact hcv
              · intro col
                unfold sparseRowValH
                simp only [h1, hc0_le, h5, show (0 : Nat) ≠ 1 from by decide, ↓reduceIte]
                rw [getD_buildCoeff_zero hsort0 col]
                exact hlu col

theorem sparsePairsEq_sound (s : List Nat) (p1 e1 p2 e2 : Nat)
    (he1 : e1 ≤ s.length) (he2 : e2 ≤ s.length)
    {ps1 ps2 : List (Nat × Int)}
    (hp1 : parseSparsePairs s p1 e1 = some ps1)
    (hp2 : parseSparsePairs s p2 e2 = some ps2)
    (heq : sparsePairsEq s p1 e1 p2 e2 = 1) : ps1 = ps2 := by
  rw [sparsePairsEq.eq_def] at heq; dsimp only at heq
  rw [parseSparsePairs.eq_def] at hp1 hp2; dsimp only at hp1 hp2
  let a1 := skipSp s p1 e1
  let a2 := skipSp s p2 e2
  by_cases h1 : a1 ≥ e1 ∧ a2 ≥ e2
  · dsimp only [a1, a2] at h1
    have ha1 : skipSp s p1 e1 ≥ e1 ∨ skipSp s p1 e1 ≥ s.length := Or.inl h1.1
    have ha2 : skipSp s p2 e2 ≥ e2 ∨ skipSp s p2 e2 ≥ s.length := Or.inl h1.2
    simp only [ha1, ha2, ↓reduceIte] at hp1 hp2
    injection hp1 with h1'; injection hp2 with h2'; rw [← h1', ← h2']
  · dsimp only [a1, a2] at h1; simp only [h1, ↓reduceIte] at heq
    by_cases h2 : a1 ≥ e1 ∨ a2 ≥ e2 ∨ a1 < p1 ∨ a2 < p2
    · dsimp only [a1, a2] at h2; simp only [h2, ↓reduceIte] at heq; contradiction
    · dsimp only [a1, a2] at h2; simp only [h2, ↓reduceIte] at heq
      let t1 := tokEnd s a1 e1
      let t2 := tokEnd s a2 e2
      by_cases h3 : t1 ≤ a1 ∨ t1 > e1 ∨ t2 ≤ a2 ∨ t2 > e2
      · dsimp only [t1, t2, a1, a2] at h3; simp only [h3, ↓reduceIte] at heq; contradiction
      · dsimp only [t1, t2, a1, a2] at h3; simp only [h3, ↓reduceIte] at heq
        let cp1 := findColon s a1 t1
        let cp2 := findColon s a2 t2
        by_cases h4 : cp1 < a1 ∨ cp1 ≥ t1 ∨ cp2 < a2 ∨ cp2 ≥ t2
        · dsimp only [cp1, cp2, t1, t2, a1, a2] at h4; simp only [h4, ↓reduceIte] at heq; contradiction
        · dsimp only [cp1, cp2, t1, t2, a1, a2] at h4; simp only [h4, ↓reduceIte] at heq
          by_cases h5 : parseSmallNat s a1 cp1 65536 ≠ parseSmallNat s a2 cp2 65536
          · dsimp only [cp1, cp2, t1, t2, a1, a2] at h5; rw [ite_eq_left_iff.mpr fun h => absurd h5 h] at heq; contradiction
          · dsimp only [cp1, cp2, t1, t2, a1, a2] at h5; rw [ite_eq_right_iff.mpr fun h => absurd h h5] at heq
            by_cases h6 : s254TokEq s (cp1 + 1) t1 (cp2 + 1) t2 = 0
            · dsimp only [cp1, cp2, t1, t2, a1, a2] at h6; rw [ite_eq_left_iff.mpr fun h => absurd h6 h] at heq; contradiction
            · dsimp only [cp1, cp2, t1, t2, a1, a2] at h6; rw [ite_eq_right_iff.mpr fun h => absurd h h6] at heq
              have htok : parseS254H s (cp1 + 1) t1 1 = parseS254H s (cp2 + 1) t2 1 ∧
                  parseS254H s (cp1 + 1) t1 0 = parseS254H s (cp2 + 1) t2 0 := by
                unfold s254TokEq at h6
                by_cases hh : parseS254H s (cp1 + 1) t1 1 ≠ parseS254H s (cp2 + 1) t2 1
                · rw [ite_eq_left_iff.mpr fun h => absurd hh h] at h6; contradiction
                · rw [ite_eq_right_iff.mpr fun h => absurd h hh] at h6
                  by_cases hl : parseS254H s (cp1 + 1) t1 0 ≠ parseS254H s (cp2 + 1) t2 0
                  · rw [ite_eq_left_iff.mpr fun h => absurd hl h] at h6; contradiction
                  · exact ⟨by omega, by omega⟩
              have ha1' : ¬ (skipSp s p1 e1 ≥ e1 ∨ skipSp s p1 e1 ≥ s.length) := by omega
              have ha2' : ¬ (skipSp s p2 e2 ≥ e2 ∨ skipSp s p2 e2 ≥ s.length) := by omega
              have hlt1 : ¬ skipSp s p1 e1 < p1 := by omega
              have hlt2 : ¬ skipSp s p2 e2 < p2 := by omega
              have ht1' : ¬ (tokEnd s (skipSp s p1 e1) e1 ≤ skipSp s p1 e1 ∨ tokEnd s (skipSp s p1 e1) e1 > e1) := by omega
              have ht2' : ¬ (tokEnd s (skipSp s p2 e2) e2 ≤ skipSp s p2 e2 ∨ tokEnd s (skipSp s p2 e2) e2 > e2) := by omega
              simp only [ha1', hlt1, ht1', ↓reduceIte] at hp1
              simp only [ha2', hlt2, ht2', ↓reduceIte] at hp2
              split at hp1
              · contradiction
              · split at hp2
                · contradiction
                · split at hp1
                  · contradiction
                  · split at hp2
                    · contradiction
                    · cases hd1 : decode254 (parseS254H s (cp1 + 1) t1 1) (parseS254H s (cp1 + 1) t1 0) with
                      | none => dsimp only [cp1, t1, a1] at hd1; rw [hd1] at hp1; contradiction
                      | some v1 =>
                        dsimp only [cp1, t1, a1] at hd1; rw [hd1] at hp1; dsimp only at hp1
                        cases hd2 : decode254 (parseS254H s (cp2 + 1) t2 1) (parseS254H s (cp2 + 1) t2 0) with
                        | none => dsimp only [cp2, t2, a2] at hd2; rw [hd2] at hp2; contradiction
                        | some v2 =>
                          dsimp only [cp2, t2, a2] at hd2; rw [hd2] at hp2; dsimp only at hp2
                          split at hp1
                          · contradiction
                          · split at hp2
                            · contradiction
                            · cases hr1 : parseSparsePairs s t1 e1 with
                              | none => dsimp only [t1, a1] at hr1; rw [hr1] at hp1; simp at hp1
                              | some rest1 =>
                                dsimp only [t1, a1] at hr1; rw [hr1] at hp1
                                cases hr2 : parseSparsePairs s t2 e2 with
                                | none => dsimp only [t2, a2] at hr2; rw [hr2] at hp2; simp at hp2
                                | some rest2 =>
                                  dsimp only [t2, a2] at hr2; rw [hr2] at hp2
                                  dsimp only [Option.map] at hp1 hp2
                                  injection hp1 with hp1'; injection hp2 with hp2'
                                  have hveq : v1 = v2 := decode254_val_inj hd1 hd2 htok.1 htok.2
                                  have hceq : parseSmallNat s a1 cp1 65536 = parseSmallNat s a2 cp2 65536 := by
                                    dsimp only [cp1, cp2, t1, t2, a1, a2] at h5 ⊢; omega
                                  have hreq := sparsePairsEq_sound s t1 e1 t2 e2 he1 he2 hr1 hr2 heq
                                  rw [← hp1', ← hp2', hceq, hveq, hreq]
termination_by e1 - p1
decreasing_by dsimp only [t1, a1] at *; omega

theorem sparseRowsEq_sound {s : List Nat} {p1 e1 t1 p2 e2 t2 : Nat}
    (he1 : e1 ≤ s.length) (he2 : e2 ≤ s.length)
    {r1 r2 : Row}
    (hr1 : parseSparseRow s p1 e1 t1 = some r1)
    (hr2 : parseSparseRow s p2 e2 t2 = some r2)
    (heq : sparseRowsEq s p1 e1 p2 e2 = 1) : r1 = r2 := by
  unfold sparseRowsEq at heq; dsimp only at heq
  unfold parseSparseRow at hr1 hr2; dsimp only at hr1 hr2
  let a1 := skipSp s p1 e1; let a2 := skipSp s p2 e2
  by_cases h1 : a1 < p1 ∨ a2 < p2 ∨ a1 ≥ e1 ∨ a2 ≥ e2 ∨ a1 ≥ s.length ∨ a2 ≥ s.length
  · dsimp only [a1, a2] at h1; simp only [h1, ↓reduceIte] at heq; contradiction
  · dsimp only [a1, a2] at h1; simp only [h1, ↓reduceIte] at heq
    have ha1 : ¬ (skipSp s p1 e1 < p1 ∨ skipSp s p1 e1 ≥ e1 ∨ skipSp s p1 e1 ≥ s.length) := by omega
    have ha2 : ¬ (skipSp s p2 e2 < p2 ∨ skipSp s p2 e2 ≥ e2 ∨ skipSp s p2 e2 ≥ s.length) := by omega
    simp only [ha1, ↓reduceIte] at hr1; simp only [ha2, ↓reduceIte] at hr2
    split at hr1
    · contradiction
    · split at hr2
      · contradiction
      · split at hr1
        · contradiction
        · split at hr2
          · contradiction
          · let c1s := skipSp s (a1 + 1) e1; let c2s := skipSp s (a2 + 1) e2
            by_cases h2 : c1s < a1 + 1 ∨ c1s > e1 ∨ c2s < a2 + 1 ∨ c2s > e2
            · dsimp only [c1s, c2s, a1, a2] at h2; simp only [h2, ↓reduceIte] at heq; contradiction
            · dsimp only [c1s, c2s, a1, a2] at h2; simp only [h2, ↓reduceIte] at heq
              split at hr1
              · contradiction
              · split at hr2
                · contradiction
                · let c1e := tokEnd s c1s e1; let c2e := tokEnd s c2s e2
                  by_cases h3 : c1e < c1s ∨ c1e > e1 ∨ c2e < c2s ∨ c2e > e2
                  · dsimp only [c1e, c2e, c1s, c2s, a1, a2] at h3; simp only [h3, ↓reduceIte] at heq; contradiction
                  · dsimp only [c1e, c2e, c1s, c2s, a1, a2] at h3; simp only [h3, ↓reduceIte] at heq
                    split at hr1
                    · contradiction
                    · split at hr2
                      · contradiction
                      · by_cases h4 : s254TokEq s c1s c1e c2s c2e = 0
                        · dsimp only [c1e, c2e, c1s, c2s, a1, a2] at h4; simp only [h4, ↓reduceIte] at heq; contradiction
                        · dsimp only [c1e, c2e, c1s, c2s, a1, a2] at h4; simp only [h4, ↓reduceIte] at heq
                          have htok : parseS254H s c1s c1e 1 = parseS254H s c2s c2e 1 ∧
                              parseS254H s c1s c1e 0 = parseS254H s c2s c2e 0 := by
                            unfold s254TokEq at h4
                            by_cases hh : parseS254H s c1s c1e 1 ≠ parseS254H s c2s c2e 1
                            · rw [ite_eq_left_iff.mpr fun h => absurd hh h] at h4; contradiction
                            · rw [ite_eq_right_iff.mpr fun h => absurd h hh] at h4
                              by_cases hl : parseS254H s c1s c1e 0 ≠ parseS254H s c2s c2e 0
                              · rw [ite_eq_left_iff.mpr fun h => absurd hl h] at h4; contradiction
                              · exact ⟨by omega, by omega⟩
                          cases hd1 : decode254 (parseS254H s c1s c1e 1) (parseS254H s c1s c1e 0) with
                          | none => dsimp only [c1e, c1s, a1] at hd1; rw [hd1] at hr1; contradiction
                          | some cv1 =>
                            dsimp only [c1e, c1s, a1] at hd1; rw [hd1] at hr1
                            cases hd2 : decode254 (parseS254H s c2s c2e 1) (parseS254H s c2s c2e 0) with
                            | none => dsimp only [c2e, c2s, a2] at hd2; rw [hd2] at hr2; contradiction
                            | some cv2 =>
                              dsimp only [c2e, c2s, a2] at hd2; rw [hd2] at hr2
                              cases hp1 : parseSparsePairs s c1e e1 with
                              | none => dsimp only [c1e, c1s, a1] at hp1; rw [hp1] at hr1; contradiction
                              | some ps1 =>
                                dsimp only [c1e, c1s, a1] at hp1; rw [hp1] at hr1
                                cases hp2 : parseSparsePairs s c2e e2 with
                                | none => dsimp only [c2e, c2s, a2] at hp2; rw [hp2] at hr2; contradiction
                                | some ps2 =>
                                  dsimp only [c2e, c2s, a2] at hp2; rw [hp2] at hr2
                                  injection hr1 with hr1'; injection hr2 with hr2'
                                  have hcveq : cv1 = cv2 := decode254_val_inj hd1 hd2 htok.1 htok.2
                                  have hpseq : ps1 = ps2 := sparsePairsEq_sound s c1e e1 c2e e2 he1 he2 hp1 hp2 heq
                                  rw [← hr1', ← hr2', hcveq, hpseq]

/-! ## Section dictionary & `given` range invariants -/

/-- Exact list of valid `d ` rows parsed from `[p, lim)` in order. -/
def collectDict (s : List Nat) (p lim : Nat) : Option (List Row) :=
  if p ≥ lim ∨ p ≥ s.length then some []
  else
    let ce := lineCend s p
    let nx := lineNext s p
    if nx ≤ p ∨ nx > s.length ∨ ce < p ∨ ce > s.length then none
    else
      let a := skipSp s p ce
      if a ≥ p ∧ a < ce ∧ byteAt s a = 100 ∧ a + 1 < ce ∧ byteAt s (a + 1) = 32 then
        if sparseRowOk s p ce 100 = 1 then
          match parseSparseRow s p ce 100, collectDict s nx lim with
          | some r, some rs => some (r :: rs)
          | _, _ => none
        else none
      else collectDict s nx lim
termination_by lim - p

/-- Exact list of `g ` rows parsed from `[p, lim)` in order. -/
def collectGiven (s : List Nat) (p lim : Nat) : Option (List Row) :=
  if p ≥ lim ∨ p ≥ s.length then some []
  else
    let ce := lineCend s p
    let nx := lineNext s p
    if nx ≤ p ∨ nx > s.length ∨ ce < p ∨ ce > s.length then none
    else
      let a := skipSp s p ce
      if a ≥ p ∧ a < ce ∧ byteAt s a = 103 ∧ a + 1 < ce ∧ byteAt s (a + 1) = 32 then
        match parseSparseRow s p ce 103, collectGiven s nx lim with
        | some r, some rs => some (r :: rs)
        | _, _ => none
      else collectGiven s nx lim
termination_by lim - p

/-- `p` reaches `lim` by stepping `lineNext` zero or more times. -/
inductive LineChain (s : List Nat) : Nat → Nat → Prop
  | refl (p : Nat) : LineChain s p p
  | step {p q : Nat} (hlt : p < s.length) (hnx : p < lineNext s p)
      (hce : p ≤ lineCend s p ∧ lineCend s p ≤ s.length) (hnxl : lineNext s p ≤ s.length)
      (hc : LineChain s (lineNext s p) q) : LineChain s p q

theorem LineChain.le {s : List Nat} {p q : Nat} (h : LineChain s p q) : p ≤ q := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step _ hnx _ _ _ ih => omega

theorem LineChain.snoc {s : List Nat} {p lim : Nat} (hc : LineChain s p lim)
    (hlt : lim < s.length) (hnx : lim < lineNext s lim)
    (hce : lim ≤ lineCend s lim ∧ lineCend s lim ≤ s.length) (hnxl : lineNext s lim ≤ s.length) :
    LineChain s p (lineNext s lim) := by
  induction hc with
  | refl _ => exact .step hlt hnx hce hnxl (.refl _)
  | step h1 h2 h3 h4 _ ih => exact .step h1 h2 h3 h4 (ih hlt hnx hce hnxl)

/-- Predicate: `[p, lim)` is a line chain whose `d ` lines parse to `dict`. -/
def DictValid (s : List Nat) (p lim : Nat) (dict : List Row) : Prop :=
  LineChain s p lim ∧ collectDict s p lim = some dict

theorem dictValid_empty (s : List Nat) (p : Nat) : DictValid s p p [] :=
  ⟨.refl p, by rw [collectDict.eq_def]; simp⟩

theorem nthDLine_sound (s : List Nat) (p lim k : Nat) {dict : List Row}
    (hcd : collectDict s p lim = some dict) (hk : k < dict.length) :
    let dl := nthDLine s p lim k
    dl < lim ∧ dl ≤ lineCend s dl ∧ lineCend s dl ≤ s.length ∧
    sparseRowOk s dl (lineCend s dl) 100 = 1 ∧
    parseSparseRow s dl (lineCend s dl) 100 = some (dict[k]'hk) := by
  rw [collectDict.eq_def] at hcd; dsimp only at hcd
  dsimp only; rw [nthDLine.eq_def]; dsimp only
  by_cases h1 : p ≥ lim ∨ p ≥ s.length
  · simp only [h1, ↓reduceIte] at hcd; injection hcd with hd; subst hd; simp at hk
  · simp only [h1, ↓reduceIte] at hcd ⊢
    by_cases h2 : lineNext s p ≤ p ∨ lineNext s p > s.length ∨ lineCend s p < p ∨ lineCend s p > s.length
    · simp only [h2, ↓reduceIte] at hcd; contradiction
    · simp only [h2, ↓reduceIte] at hcd ⊢
      let a := skipSp s p (lineCend s p)
      by_cases h3 : a ≥ p ∧ a < lineCend s p ∧ byteAt s a = 100 ∧ a + 1 < lineCend s p ∧ byteAt s (a + 1) = 32
      · dsimp only [a] at h3; simp only [h3, and_self, ↓reduceIte] at hcd ⊢
        by_cases hok : sparseRowOk s p (lineCend s p) 100 = 1
        · simp only [hok, ↓reduceIte] at hcd
          cases hr0 : parseSparseRow s p (lineCend s p) 100 with
          | none => rw [hr0] at hcd; contradiction
          | some r0 =>
            rw [hr0] at hcd
            cases hds : collectDict s (lineNext s p) lim with
            | none => rw [hds] at hcd; contradiction
            | some ds =>
              rw [hds] at hcd; injection hcd with hdeq; subst hdeq
              cases k with
              | zero =>
                simp only [↓reduceIte]
                exact ⟨by omega, by omega, by omega, hok, hr0⟩
              | succ k' =>
                simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
                exact nthDLine_sound s (lineNext s p) lim k' hds (by simp at hk; omega)
        · simp only [hok, ↓reduceIte] at hcd; contradiction
      · dsimp only [a] at h3; simp only [h3, ↓reduceIte] at hcd ⊢
        exact nthDLine_sound s (lineNext s p) lim k hcd hk
termination_by lim - p
decreasing_by all_goals omega

private theorem dictValid_snoc_aux {s : List Nat} {p lim : Nat} (hc : LineChain s p lim)
    (hlt : lim < s.length) (hnx : lim < lineNext s lim)
    (hce : lim ≤ lineCend s lim ∧ lineCend s lim ≤ s.length) (hnxl : lineNext s lim ≤ s.length) :
    ∀ (dict : List Row), collectDict s p lim = some dict →
      let a := skipSp s lim (lineCend s lim)
      let isD := a ≥ lim ∧ a < lineCend s lim ∧ byteAt s a = 100 ∧ a + 1 < lineCend s lim ∧ byteAt s (a + 1) = 32
      (¬ isD → DictValid s p (lineNext s lim) dict) ∧
      (∀ r, isD → sparseRowOk s lim (lineCend s lim) 100 = 1 →
        parseSparseRow s lim (lineCend s lim) 100 = some r →
        DictValid s p (lineNext s lim) (dict ++ [r])) := by
  induction hc with
  | refl q =>
    intro dict hcd
    rw [collectDict.eq_def] at hcd; simp only [Nat.le_refl, true_or, ↓reduceIte] at hcd
    injection hcd with hdeq; subst hdeq
    have h1 : ¬ (q ≥ lineNext s q ∨ q ≥ s.length) := by omega
    have h2 : ¬ (lineNext s q ≤ q ∨ lineNext s q > s.length ∨ lineCend s q < q ∨ lineCend s q > s.length) := by omega
    dsimp only; constructor
    · intro hnotd
      refine ⟨.step hlt hnx hce hnxl (.refl _), ?_⟩
      rw [collectDict.eq_def]; simp only [h1, h2, hnotd, ↓reduceIte]; rw [collectDict.eq_def]; simp
    · intro r hisd hok hr
      refine ⟨.step hlt hnx hce hnxl (.refl _), ?_⟩
      rw [collectDict.eq_def]; simp only [h1, h2, hisd, hok, ↓reduceIte, hr]; rw [collectDict.eq_def]; simp
  | @step q lim hqlt hqnx hqce hqnxl hrest ih =>
    intro dict hcd
    have hql : q < lim := by have := hrest.le; omega
    have h1l : ¬ (q ≥ lim ∨ q ≥ s.length) := by omega
    have h1n : ¬ (q ≥ lineNext s lim ∨ q ≥ s.length) := by have := hrest.le; omega
    have h2 : ¬ (lineNext s q ≤ q ∨ lineNext s q > s.length ∨ lineCend s q < q ∨ lineCend s q > s.length) := by omega
    rw [collectDict.eq_def] at hcd; simp only [h1l, h2, ↓reduceIte] at hcd
    by_cases hqd : skipSp s q (lineCend s q) ≥ q ∧ skipSp s q (lineCend s q) < lineCend s q ∧
        byteAt s (skipSp s q (lineCend s q)) = 100 ∧
        skipSp s q (lineCend s q) + 1 < lineCend s q ∧
        byteAt s (skipSp s q (lineCend s q) + 1) = 32
    · simp only [hqd, and_self, ↓reduceIte] at hcd
      by_cases hqok : sparseRowOk s q (lineCend s q) 100 = 1
      · simp only [hqok, ↓reduceIte] at hcd
        cases hqr : parseSparseRow s q (lineCend s q) 100 with
        | none => rw [hqr] at hcd; contradiction
        | some r0 =>
          rw [hqr] at hcd
          cases hrest_d : collectDict s (lineNext s q) lim with
          | none => rw [hrest_d] at hcd; contradiction
          | some ds =>
            rw [hrest_d] at hcd; injection hcd with hdeq; subst hdeq
            have hih := ih hlt hnx hce hnxl ds hrest_d; dsimp only at hih ⊢
            constructor
            · intro hnotd; have ⟨hc', hcd'⟩ := hih.1 hnotd
              refine ⟨.step hqlt hqnx hqce hqnxl hc', ?_⟩
              rw [collectDict.eq_def]; simp only [h1n, h2, hqd, hqok, ↓reduceIte]; rw [hqr, hcd']
              rfl
            · intro r hisd hok hr; have ⟨hc', hcd'⟩ := hih.2 r hisd hok hr
              refine ⟨.step hqlt hqnx hqce hqnxl hc', ?_⟩
              rw [collectDict.eq_def]; simp only [h1n, h2, hqd, hqok, ↓reduceIte]; rw [hqr, hcd']; simp [List.cons_append]
      · simp only [hqok, ↓reduceIte] at hcd; contradiction
    · simp only [hqd, ↓reduceIte] at hcd
      have hih := ih hlt hnx hce hnxl dict hcd; dsimp only at hih ⊢
      constructor
      · intro hnotd; have ⟨hc', hcd'⟩ := hih.1 hnotd
        refine ⟨.step hqlt hqnx hqce hqnxl hc', ?_⟩
        rw [collectDict.eq_def]; simp only [h1n, h2, hqd, ↓reduceIte, hcd']
      · intro r hisd hok hr; have ⟨hc', hcd'⟩ := hih.2 r hisd hok hr
        refine ⟨.step hqlt hqnx hqce hqnxl hc', ?_⟩
        rw [collectDict.eq_def]; simp only [h1n, h2, hqd, ↓reduceIte, hcd']

theorem dictValid_snoc_other {s : List Nat} {p lim : Nat} {dict : List Row}
    (hd : DictValid s p lim dict) (hlt : lim < s.length) (hnx : lim < lineNext s lim)
    (hce : lim ≤ lineCend s lim ∧ lineCend s lim ≤ s.length) (hnxl : lineNext s lim ≤ s.length)
    (hnotd : ¬ (skipSp s lim (lineCend s lim) ≥ lim ∧ skipSp s lim (lineCend s lim) < lineCend s lim ∧
      byteAt s (skipSp s lim (lineCend s lim)) = 100 ∧
      skipSp s lim (lineCend s lim) + 1 < lineCend s lim ∧
      byteAt s (skipSp s lim (lineCend s lim) + 1) = 32)) :
    DictValid s p (lineNext s lim) dict :=
  (dictValid_snoc_aux hd.1 hlt hnx hce hnxl dict hd.2).1 hnotd

theorem dictValid_snoc_d {s : List Nat} {p lim : Nat} {dict : List Row} {r : Row}
    (hd : DictValid s p lim dict) (hlt : lim < s.length) (hnx : lim < lineNext s lim)
    (hce : lim ≤ lineCend s lim ∧ lineCend s lim ≤ s.length) (hnxl : lineNext s lim ≤ s.length)
    (hisd : skipSp s lim (lineCend s lim) ≥ lim ∧ skipSp s lim (lineCend s lim) < lineCend s lim ∧
      byteAt s (skipSp s lim (lineCend s lim)) = 100 ∧
      skipSp s lim (lineCend s lim) + 1 < lineCend s lim ∧
      byteAt s (skipSp s lim (lineCend s lim) + 1) = 32)
    (hok : sparseRowOk s lim (lineCend s lim) 100 = 1)
    (hr : parseSparseRow s lim (lineCend s lim) 100 = some r) :
    DictValid s p (lineNext s lim) (dict ++ [r]) :=
  (dictValid_snoc_aux hd.1 hlt hnx hce hnxl dict hd.2).2 r hisd hok hr

/-- Predicate: `[p, lim)` is a line chain whose `g ` lines parse to `given`. -/
def GivenValid (s : List Nat) (p lim : Nat) (given : List Row) : Prop :=
  LineChain s p lim ∧ collectGiven s p lim = some given

theorem givenValid_empty (s : List Nat) (p : Nat) : GivenValid s p p [] :=
  ⟨.refl p, by rw [collectGiven.eq_def]; simp⟩

theorem rowInGiven_sound (s : List Nat) (p lim rp rce : Nat) {given : List Row} {r : Row}
    (hcg : collectGiven s p lim = some given) (hrce : rce ≤ s.length)
    (hr : parseSparseRow s rp rce 100 = some r) (hmem : rowInGiven s p lim rp rce = 1) :
    r ∈ given := by
  rw [collectGiven.eq_def] at hcg
  rw [rowInGiven.eq_def] at hmem
  by_cases h1 : p ≥ lim ∨ p ≥ s.length
  · simp only [h1, ↓reduceIte] at hmem; contradiction
  · simp only [h1, ↓reduceIte] at hcg hmem
    by_cases h2 : lineNext s p ≤ p ∨ lineNext s p > s.length ∨ lineCend s p < p ∨ lineCend s p > s.length
    · simp only [h2, ↓reduceIte] at hmem; contradiction
    · simp only [h2, ↓reduceIte] at hcg hmem
      let a := skipSp s p (lineCend s p)
      by_cases h3 : a ≥ p ∧ a < lineCend s p ∧ byteAt s a = 103 ∧ a + 1 < lineCend s p ∧ byteAt s (a + 1) = 32
      · dsimp only [a] at h3; simp only [h3, and_self, ↓reduceIte] at hcg hmem
        cases hr0 : parseSparseRow s p (lineCend s p) 103 with
        | none => rw [hr0] at hcg; contradiction
        | some r0 =>
          rw [hr0] at hcg
          cases hgs : collectGiven s (lineNext s p) lim with
          | none => rw [hgs] at hcg; contradiction
          | some gs =>
            rw [hgs] at hcg; injection hcg with hgeq; subst hgeq
            by_cases heq : sparseRowsEq s p (lineCend s p) rp rce = 1
            · have hrr := sparseRowsEq_sound (by omega) hrce hr0 hr heq
              rw [← hrr]; exact List.mem_cons_self ..
            · simp only [heq, ↓reduceIte] at hmem
              exact List.mem_cons_of_mem r0 (rowInGiven_sound s (lineNext s p) lim rp rce hgs hrce hr hmem)
      · dsimp only [a] at h3; simp only [h3, ↓reduceIte] at hcg hmem
        exact rowInGiven_sound s (lineNext s p) lim rp rce hcg hrce hr hmem
termination_by lim - p
decreasing_by all_goals omega

private theorem givenValid_snoc_aux {s : List Nat} {p lim : Nat} (hc : LineChain s p lim)
    (hlt : lim < s.length) (hnx : lim < lineNext s lim)
    (hce : lim ≤ lineCend s lim ∧ lineCend s lim ≤ s.length) (hnxl : lineNext s lim ≤ s.length) :
    ∀ (given : List Row), collectGiven s p lim = some given →
      let a := skipSp s lim (lineCend s lim)
      let isG := a ≥ lim ∧ a < lineCend s lim ∧ byteAt s a = 103 ∧ a + 1 < lineCend s lim ∧ byteAt s (a + 1) = 32
      (¬ isG → GivenValid s p (lineNext s lim) given) ∧
      (∀ r, isG → parseSparseRow s lim (lineCend s lim) 103 = some r →
        GivenValid s p (lineNext s lim) (given ++ [r])) := by
  induction hc with
  | refl q =>
    intro given hcg
    rw [collectGiven.eq_def] at hcg; simp only [Nat.le_refl, true_or, ↓reduceIte] at hcg
    injection hcg with hgeq; subst hgeq
    have h1 : ¬ (q ≥ lineNext s q ∨ q ≥ s.length) := by omega
    have h2 : ¬ (lineNext s q ≤ q ∨ lineNext s q > s.length ∨ lineCend s q < q ∨ lineCend s q > s.length) := by omega
    dsimp only; constructor
    · intro hnotg
      refine ⟨.step hlt hnx hce hnxl (.refl _), ?_⟩
      rw [collectGiven.eq_def]; simp only [h1, h2, hnotg, ↓reduceIte]; rw [collectGiven.eq_def]; simp
    · intro r hisg hr
      refine ⟨.step hlt hnx hce hnxl (.refl _), ?_⟩
      rw [collectGiven.eq_def]; simp only [h1, h2, hisg, ↓reduceIte, hr]; rw [collectGiven.eq_def]; simp
  | @step q lim hqlt hqnx hqce hqnxl hrest ih =>
    intro given hcg
    have hql : q < lim := by have := hrest.le; omega
    have h1l : ¬ (q ≥ lim ∨ q ≥ s.length) := by omega
    have h1n : ¬ (q ≥ lineNext s lim ∨ q ≥ s.length) := by have := hrest.le; omega
    have h2 : ¬ (lineNext s q ≤ q ∨ lineNext s q > s.length ∨ lineCend s q < q ∨ lineCend s q > s.length) := by omega
    rw [collectGiven.eq_def] at hcg; simp only [h1l, h2, ↓reduceIte] at hcg
    by_cases hqg : skipSp s q (lineCend s q) ≥ q ∧ skipSp s q (lineCend s q) < lineCend s q ∧
        byteAt s (skipSp s q (lineCend s q)) = 103 ∧
        skipSp s q (lineCend s q) + 1 < lineCend s q ∧
        byteAt s (skipSp s q (lineCend s q) + 1) = 32
    · simp only [hqg, and_self, ↓reduceIte] at hcg
      cases hqr : parseSparseRow s q (lineCend s q) 103 with
      | none => rw [hqr] at hcg; contradiction
      | some r0 =>
        rw [hqr] at hcg
        cases hrest_g : collectGiven s (lineNext s q) lim with
        | none => rw [hrest_g] at hcg; contradiction
        | some gs =>
          rw [hrest_g] at hcg; injection hcg with hgeq; subst hgeq
          have hih := ih hlt hnx hce hnxl gs hrest_g; dsimp only at hih ⊢
          constructor
          · intro hnotg; have ⟨hc', hcg'⟩ := hih.1 hnotg
            refine ⟨.step hqlt hqnx hqce hqnxl hc', ?_⟩
            rw [collectGiven.eq_def]; simp only [h1n, h2, hqg, ↓reduceIte]; rw [hqr, hcg']
            rfl
          · intro r hisg hr; have ⟨hc', hcg'⟩ := hih.2 r hisg hr
            refine ⟨.step hqlt hqnx hqce hqnxl hc', ?_⟩
            rw [collectGiven.eq_def]; simp only [h1n, h2, hqg, ↓reduceIte]; rw [hqr, hcg']; simp [List.cons_append]
    · simp only [hqg, ↓reduceIte] at hcg
      have hih := ih hlt hnx hce hnxl given hcg; dsimp only at hih ⊢
      constructor
      · intro hnotg; have ⟨hc', hcg'⟩ := hih.1 hnotg
        refine ⟨.step hqlt hqnx hqce hqnxl hc', ?_⟩
        rw [collectGiven.eq_def]; simp only [h1n, h2, hqg, ↓reduceIte, hcg']
      · intro r hisg hr; have ⟨hc', hcg'⟩ := hih.2 r hisg hr
        refine ⟨.step hqlt hqnx hqce hqnxl hc', ?_⟩
        rw [collectGiven.eq_def]; simp only [h1n, h2, hqg, ↓reduceIte, hcg']

theorem givenValid_snoc_other {s : List Nat} {p lim : Nat} {given : List Row}
    (hg : GivenValid s p lim given) (hlt : lim < s.length) (hnx : lim < lineNext s lim)
    (hce : lim ≤ lineCend s lim ∧ lineCend s lim ≤ s.length) (hnxl : lineNext s lim ≤ s.length)
    (hnotg : ¬ (skipSp s lim (lineCend s lim) ≥ lim ∧ skipSp s lim (lineCend s lim) < lineCend s lim ∧
      byteAt s (skipSp s lim (lineCend s lim)) = 103 ∧
      skipSp s lim (lineCend s lim) + 1 < lineCend s lim ∧
      byteAt s (skipSp s lim (lineCend s lim) + 1) = 32)) :
    GivenValid s p (lineNext s lim) given :=
  (givenValid_snoc_aux hg.1 hlt hnx hce hnxl given hg.2).1 hnotg

theorem givenValid_snoc_g {s : List Nat} {p lim : Nat} {given : List Row} {r : Row}
    (hg : GivenValid s p lim given) (hlt : lim < s.length) (hnx : lim < lineNext s lim)
    (hce : lim ≤ lineCend s lim ∧ lineCend s lim ≤ s.length) (hnxl : lineNext s lim ≤ s.length)
    (hisg : skipSp s lim (lineCend s lim) ≥ lim ∧ skipSp s lim (lineCend s lim) < lineCend s lim ∧
      byteAt s (skipSp s lim (lineCend s lim)) = 103 ∧
      skipSp s lim (lineCend s lim) + 1 < lineCend s lim ∧
      byteAt s (skipSp s lim (lineCend s lim) + 1) = 32)
    (hr : parseSparseRow s lim (lineCend s lim) 103 = some r) :
    GivenValid s p (lineNext s lim) (given ++ [r]) :=
  (givenValid_snoc_aux hg.1 hlt hnx hce hnxl given hg.2).2 r hisg hr

/-! ## `q`-group parser & `evalRowH` -> `Ode.Arithmetic.verify` -/

/-- Parse the `nr` premise rows `starts` referenced by a `q ` line. -/
def parseQStarts (s : List Nat) (idsStart pipe : Nat) (dict : List Row) : Nat → Nat → Option (List Row)
  | 0, _ => some []
  | k + 1, idx =>
    let id := qIdAt s idsStart pipe idx
    match dict[id]?, parseQStarts s idsStart pipe dict k (idx + 1) with
    | some r, some rs => some (r :: rs)
    | _, _ => none

/-- Parse the `ns` steps of a `q ` line into `List Ode.Arithmetic.Step`. -/
def parseQSteps (s : List Nat) (ql qend nr : Nat) : Nat → Nat → Option (List Step)
  | 0, _ => some []
  | k + 1, st =>
    let ri := qStepIdx s ql qend nr st 0
    let rj := qStepIdx s ql qend nr st 1
    let ah := qStepCoefH s ql qend st 1 1; let al := qStepCoefH s ql qend st 1 0
    let bh := qStepCoefH s ql qend st 3 1; let bl := qStepCoefH s ql qend st 3 0
    let dh := qStepCoefH s ql qend st 4 1; let dl := qStepCoefH s ql qend st 4 0
    let a := u254 ah al; let b := u254 bh bl; let d := u254 dh dl
    if a = 0 ∨ b = 0 ∨ d = 0 then none
    else (parseQSteps s ql qend nr k (st + 1)).map (⟨ri, a, rj, b, d⟩ :: ·)

/-- Parse one `q ` line into `(starts, steps)` given the current section `dict`. -/
def parseQLine (s : List Nat) (ql qend : Nat) (dict : List Row) : Option (List Row × List Step) :=
  let a := skipSp s ql qend
  if a < ql ∨ a ≥ qend ∨ byteAt s a ≠ 113 ∨ a + 1 ≥ qend ∨ byteAt s (a + 1) ≠ 32 then none
  else
    let pipe := findQPipe s (a + 1) qend
    if pipe < a + 1 ∨ pipe > qend then none
    else
      let nr := countQIds s (a + 1) pipe dict.length 0
      if nr = 0 then none
      else
        let ns := if pipe ≥ qend then nr - 1 else countQSteps s (pipe + 1) qend nr 0
        if pipe < qend ∧ ns = 0 then none
        else if nr + ns > 256 then none
        else
          match parseQStarts s (a + 1) pipe dict nr 0, parseQSteps s ql qend nr ns 0 with
          | some starts, some steps => some (starts, steps)
          | _, _ => none

private theorem countQIds_lt (s : List Nat) (p ed nDict cnt : Nat)
    (hpos : countQIds s p ed nDict cnt > 0) :
    cnt ≤ countQIds s p ed nDict cnt ∧
    ∀ k, k < countQIds s p ed nDict cnt - cnt → qIdAt s p ed k < nDict := by
  rw [countQIds.eq_def] at hpos ⊢; dsimp only at hpos ⊢
  let a := skipSp s p ed
  by_cases h1 : a ≥ ed ∨ a ≥ s.length
  · dsimp only [a] at h1; simp only [h1, ↓reduceIte]
    exact ⟨Nat.le_refl _, fun k hk => by omega⟩
  · dsimp only [a] at h1; simp only [h1, ↓reduceIte] at hpos ⊢
    by_cases h2 : a < p ∨ cnt ≥ 256
    · dsimp only [a] at h2; simp only [h2, ↓reduceIte] at hpos; omega
    · dsimp only [a] at h2; simp only [h2, ↓reduceIte] at hpos ⊢
      let e := tokEnd s a ed
      by_cases h3 : e ≤ a ∨ e > ed
      · dsimp only [e, a] at h3; simp only [h3, ↓reduceIte] at hpos; omega
      · dsimp only [e, a] at h3; simp only [h3, ↓reduceIte] at hpos ⊢
        let id := parseSmallNat s a e 1024
        by_cases h4 : id ≥ nDict
        · dsimp only [id, e, a] at h4; rw [ite_eq_left_iff.mpr fun h => absurd h4 h] at hpos; omega
        · dsimp only [id, e, a] at h4; rw [ite_eq_right_iff.mpr fun h => absurd h h4] at hpos ⊢
          have ih := countQIds_lt s e ed nDict (cnt + 1) hpos
          dsimp only [e, a] at ih
          refine ⟨by have := ih.1; omega, fun k hk => ?_⟩
          rw [qIdAt.eq_def]
          have ha : ¬ (skipSp s p ed < p ∨ skipSp s p ed ≥ ed ∨ skipSp s p ed ≥ s.length) := by omega
          simp only [ha, h3, ↓reduceIte]
          cases k with
          | zero =>
            simp only [↓reduceIte]; omega
          | succ k' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            exact ih.2 k' (by have := ih.1; omega)
termination_by ed - p
decreasing_by dsimp only [e, a] at *; omega

private theorem parseQStarts_of_lt (s : List Nat) (idsStart pipe : Nat) (dict : List Row) :
    ∀ (k idx : Nat)
      (hall : ∀ j, j < k → qIdAt s idsStart pipe (idx + j) < dict.length),
      ∃ starts, parseQStarts s idsStart pipe dict k idx = some starts ∧
        ∃ hlen : starts.length = k,
          ∀ j (hj : j < k), starts[j]'(by omega) = dict[qIdAt s idsStart pipe (idx + j)]'(hall j hj)
  | 0, _, _ => ⟨[], rfl, rfl, fun j hj => by omega⟩
  | k + 1, idx, hall => by
    have h0 : qIdAt s idsStart pipe idx < dict.length := by simpa using hall 0 (by omega)
    have ⟨rest, hrest, hlen, hget⟩ := parseQStarts_of_lt s idsStart pipe dict k (idx + 1)
      (fun j hj => by have := hall (j + 1) (by omega); simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
    refine ⟨dict[qIdAt s idsStart pipe idx]'h0 :: rest, ?_, by simp [hlen], ?_⟩
    · unfold parseQStarts; simp [List.getElem?_eq_getElem h0, hrest]
    · intro j hj
      cases j with
      | zero => simp
      | succ j' =>
        simp only [List.getElem_cons_succ]
        have := hget j' (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this

private theorem checkQPremises_sound (s : List Nat) (dictStart gStart ql idsStart pipe nr : Nat)
    {dict given : List Row} (hcd : collectDict s dictStart ql = some dict)
    (hcg : collectGiven s gStart ql = some given)
    (hids : ∀ j, j < nr → qIdAt s idsStart pipe j < dict.length)
    (k : Nat) (hok : checkQPremises s dictStart gStart ql idsStart pipe nr k = 1) :
    ∀ j (hj : j < nr), k ≤ j → dict[qIdAt s idsStart pipe j]'(hids j hj) ∈ given := by
  rw [checkQPremises.eq_def] at hok
  by_cases hk : k ≥ nr
  · intro j hj hkj; omega
  · simp only [hk, ↓reduceIte] at hok
    have hid : qIdAt s idsStart pipe k < dict.length := hids k (by omega)
    have hdl := nthDLine_sound s dictStart ql (qIdAt s idsStart pipe k) hcd hid
    dsimp only at hdl
    have h1 : ¬ nthDLine s dictStart ql (qIdAt s idsStart pipe k) ≥ ql := by omega
    have h2 : ¬ (lineCend s (nthDLine s dictStart ql (qIdAt s idsStart pipe k)) <
        nthDLine s dictStart ql (qIdAt s idsStart pipe k) ∨
        lineCend s (nthDLine s dictStart ql (qIdAt s idsStart pipe k)) > s.length) := by omega
    simp only [h1, h2, ↓reduceIte] at hok
    by_cases hrg : rowInGiven s gStart ql (nthDLine s dictStart ql (qIdAt s idsStart pipe k))
        (lineCend s (nthDLine s dictStart ql (qIdAt s idsStart pipe k))) = 0
    · simp only [hrg, ↓reduceIte] at hok; contradiction
    · simp only [hrg, ↓reduceIte] at hok
      have hrg1 : rowInGiven s gStart ql (nthDLine s dictStart ql (qIdAt s idsStart pipe k))
          (lineCend s (nthDLine s dictStart ql (qIdAt s idsStart pipe k))) = 1 := by
        rcases rowInGiven_bin s gStart ql _ _ with h0 | h1'
        · exact absurd h0 hrg
        · exact h1'
      have hmemk := rowInGiven_sound s gStart ql _ _ hcg hdl.2.2.1 hdl.2.2.2.2 hrg1
      have ih := checkQPremises_sound s dictStart gStart ql idsStart pipe nr hcd hcg hids (k + 1) hok
      intro j hj hkj
      by_cases hjk : j = k
      · subst hjk; exact hmemk
      · exact ih j hj (by omega)
termination_by nr - k

private theorem rowUsedAfter_sound (s : List Nat) (ql qend nr target fromIdx total : Nat)
    (h : rowUsedAfter s ql qend nr target fromIdx total = 1) :
    ∃ k, fromIdx ≤ k ∧ k < total ∧
      (qStepIdx s ql qend nr (k - nr) 0 = target ∨ qStepIdx s ql qend nr (k - nr) 1 = target) := by
  rw [rowUsedAfter.eq_def] at h
  by_cases hg : fromIdx ≥ total
  · simp only [hg, ↓reduceIte] at h; contradiction
  · simp only [hg, ↓reduceIte] at h
    by_cases h0 : qStepIdx s ql qend nr (fromIdx - nr) 0 = target
    · exact ⟨fromIdx, Nat.le_refl _, by omega, Or.inl h0⟩
    · simp only [h0, ↓reduceIte] at h
      by_cases h1 : qStepIdx s ql qend nr (fromIdx - nr) 1 = target
      · exact ⟨fromIdx, Nat.le_refl _, by omega, Or.inr h1⟩
      · simp only [h1, ↓reduceIte] at h
        obtain ⟨k, hkf, hkt, hor⟩ := rowUsedAfter_sound s ql qend nr target (fromIdx + 1) total h
        exact ⟨k, by omega, hkt, hor⟩
termination_by total - fromIdx

private theorem evalRowH_step_inputs {s : List Nat} {dictStart ql qend nr isConst col k : Nat}
    (hk : nr ≤ k)
    (hnz : ¬ (evalRowH s dictStart ql qend nr isConst col k 1 = 0 ∧
              evalRowH s dictStart ql qend nr isConst col k 0 = 0)) :
    let st := k - nr
    let ri := qStepIdx s ql qend nr st 0
    let rj := qStepIdx s ql qend nr st 1
    ri < k ∧ rj < k ∧
    ¬ (evalRowH s dictStart ql qend nr isConst col ri 1 = 0 ∧
       evalRowH s dictStart ql qend nr isConst col ri 0 = 0) ∧
    ¬ (evalRowH s dictStart ql qend nr isConst col rj 1 = 0 ∧
       evalRowH s dictStart ql qend nr isConst col rj 0 = 0) := by
  rw [evalRowH.eq_def, evalRowH.eq_def] at hnz
  by_cases h1 : skipSp s ql qend < ql ∨ skipSp s ql qend ≥ qend ∨ skipSp s ql qend ≥ s.length
  · simp only [h1, ↓reduceIte] at hnz; simp at hnz
  · simp only [h1, ↓reduceIte] at hnz
    by_cases h2 : findQPipe s (skipSp s ql qend + 1) qend < skipSp s ql qend + 1 ∨
        findQPipe s (skipSp s ql qend + 1) qend > qend
    · simp only [h2, ↓reduceIte] at hnz; simp at hnz
    · simp only [h2, ↓reduceIte] at hnz
      have hkn : ¬ k < nr := by omega
      simp only [hkn, ↓reduceIte] at hnz
      by_cases h3 : qStepIdx s ql qend nr (k - nr) 0 ≥ k ∨ qStepIdx s ql qend nr (k - nr) 1 ≥ k
      · simp only [h3, ↓reduceIte] at hnz; simp at hnz
      · simp only [h3, ↓reduceIte] at hnz
        refine ⟨by omega, by omega, ?_, ?_⟩
        · intro hri0
          have hm0 : ∀ h, s254MulH (qStepCoefH s ql qend (k - nr) 1 1) (qStepCoefH s ql qend (k - nr) 1 0)
              (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (k - nr) 0) 1)
              (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (k - nr) 0) 0) h = 0 := by
            intro h; unfold s254MulH; simp [hri0.1, hri0.2]
          have ha0 : ∀ h, s254AddH 0 0
              (s254MulH (qStepCoefH s ql qend (k - nr) 3 1) (qStepCoefH s ql qend (k - nr) 3 0)
                (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (k - nr) 1) 1)
                (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (k - nr) 1) 0) 1)
              (s254MulH (qStepCoefH s ql qend (k - nr) 3 1) (qStepCoefH s ql qend (k - nr) 3 0)
                (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (k - nr) 1) 1)
                (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (k - nr) 1) 0) 0) h = 0 := by
            intro h; unfold s254AddH isZero256; simp
          have hd0 : ∀ h, s254DivH 0 0 (qStepCoefH s ql qend (k - nr) 4 1) (qStepCoefH s ql qend (k - nr) 4 0) isConst h = 0 := by
            intro h; unfold s254DivH isZero256; simp
          rw [hm0 1, hm0 0, ha0 1, ha0 0, hd0 1, hd0 0] at hnz; simp at hnz
        · intro hrj0
          have hm0 : ∀ h, s254MulH (qStepCoefH s ql qend (k - nr) 3 1) (qStepCoefH s ql qend (k - nr) 3 0)
              (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (k - nr) 1) 1)
              (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (k - nr) 1) 0) h = 0 := by
            intro h; unfold s254MulH; simp [hrj0.1, hrj0.2]
          have ha0 : ∀ h, s254AddH
              (s254MulH (qStepCoefH s ql qend (k - nr) 1 1) (qStepCoefH s ql qend (k - nr) 1 0)
                (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (k - nr) 0) 1)
                (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (k - nr) 0) 0) 1)
              (s254MulH (qStepCoefH s ql qend (k - nr) 1 1) (qStepCoefH s ql qend (k - nr) 1 0)
                (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (k - nr) 0) 1)
                (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr (k - nr) 0) 0) 0) 0 0 h = 0 := by
            intro h; unfold s254AddH isZero256; simp
          have hd0 : ∀ h, s254DivH 0 0 (qStepCoefH s ql qend (k - nr) 4 1) (qStepCoefH s ql qend (k - nr) 4 0) isConst h = 0 := by
            intro h; unfold s254DivH isZero256; simp
          rw [hm0 1, hm0 0, ha0 1, ha0 0, hd0 1, hd0 0] at hnz; simp at hnz

private theorem checkQColRows_step_nz (s : List Nat) (dictStart ql qend nr isConst col total : Nat) :
    ∀ idx, idx < total →
      checkQColRows s dictStart ql qend nr isConst col idx total = 1 →
      (idx + 1 = total ∧
        let vh := evalRowH s dictStart ql qend nr isConst col idx 1
        let vl := evalRowH s dictStart ql qend nr isConst col idx 0
        (isConst = 1 → (vh > 0 ∨ vl > 0) ∧ vh < B126) ∧
        (isConst ≠ 1 → vh = B126 ∧ vl = 0)) ∨
      (idx + 1 < total ∧
        checkQColRows s dictStart ql qend nr isConst col (idx + 1) total = 1 ∧
        (rowUsedAfter s ql qend nr idx (idx + 1) total = 1 ∨
          ¬ (evalRowH s dictStart ql qend nr isConst col idx 1 = 0 ∧
             evalRowH s dictStart ql qend nr isConst col idx 0 = 0))) := by
  intro idx hlt hok
  rw [checkQColRows.eq_def] at hok
  have h1 : ¬ idx ≥ total := by omega
  simp only [h1, ↓reduceIte] at hok
  by_cases hlast : idx + 1 = total
  · simp only [hlast, ↓reduceIte] at hok
    left; refine ⟨hlast, ?_, ?_⟩
    · intro hic; simp only [hic, ↓reduceIte] at hok
      split at hok
      · next h => subst hic; exact h
      · contradiction
    · intro hic; simp only [hic, ↓reduceIte] at hok
      split at hok
      · next h => exact h
      · contradiction
  · simp only [hlast, ↓reduceIte] at hok
    right
    by_cases hused : rowUsedAfter s ql qend nr idx (idx + 1) total = 1
    · simp only [hused, ↓reduceIte] at hok
      exact ⟨by omega, hok, Or.inl hused⟩
    · simp only [hused, ↓reduceIte] at hok
      by_cases hz : evalRowH s dictStart ql qend nr isConst col idx 1 = 0 ∧
          evalRowH s dictStart ql qend nr isConst col idx 0 = 0
      · simp only [hz, and_self, ↓reduceIte] at hok; contradiction
      · simp only [hz, ↓reduceIte] at hok
        exact ⟨by omega, hok, Or.inr hz⟩

private theorem checkQColRows_all_nz (s : List Nat) (dictStart ql qend nr isConst col firstRow total : Nat)
    (hfr : firstRow ≤ total) (hfr_lt : total > 0 → firstRow < total) (hfr_nr : firstRow = 0 ∨ firstRow = nr)
    (hcheck : checkQColRows s dictStart ql qend nr isConst col firstRow total = 1)
    (hprem : ∀ j, j < nr → ¬ (evalRowH s dictStart ql qend nr isConst col j 1 = 0 ∧
                               evalRowH s dictStart ql qend nr isConst col j 0 = 0)) :
    (∀ j, j < total → ¬ (evalRowH s dictStart ql qend nr isConst col j 1 = 0 ∧
                         evalRowH s dictStart ql qend nr isConst col j 0 = 0)) ∧
    (total > 0 →
      let vh := evalRowH s dictStart ql qend nr isConst col (total - 1) 1
      let vl := evalRowH s dictStart ql qend nr isConst col (total - 1) 0
      (isConst = 1 → (vh > 0 ∨ vl > 0) ∧ vh < B126) ∧
      (isConst ≠ 1 → vh = B126 ∧ vl = 0)) := by
  have hall_from : ∀ idx, firstRow ≤ idx → idx < total →
      checkQColRows s dictStart ql qend nr isConst col idx total = 1 := by
    intro idx hge
    induction hdiff : idx - firstRow generalizing idx with
    | zero =>
      have : idx = firstRow := by omega
      subst this; intro _; exact hcheck
    | succ d ih =>
      intro hlt
      have hprev := ih (idx - 1) (by omega) (by omega) (by omega)
      rcases checkQColRows_step_nz s dictStart ql qend nr isConst col total (idx - 1) (by omega) hprev with
        ⟨heq, _⟩ | ⟨_, hnext, _⟩
      · omega
      · simpa [show idx - 1 + 1 = idx by omega] using hnext
  have hlast_prop : total > 0 →
      let vh := evalRowH s dictStart ql qend nr isConst col (total - 1) 1
      let vl := evalRowH s dictStart ql qend nr isConst col (total - 1) 0
      (isConst = 1 → (vh > 0 ∨ vl > 0) ∧ vh < B126) ∧
      (isConst ≠ 1 → vh = B126 ∧ vl = 0) := by
    intro htpos
    have hflt := hfr_lt htpos
    have hprev := hall_from (total - 1) (by omega) (by omega)
    rcases checkQColRows_step_nz s dictStart ql qend nr isConst col total (total - 1) (by omega) hprev with
      ⟨_, hp⟩ | ⟨hlt, _, _⟩
    · exact hp
    · omega
  refine ⟨?_, hlast_prop⟩
  have hdown : ∀ d j, j < total → total - 1 - j = d →
      ¬ (evalRowH s dictStart ql qend nr isConst col j 1 = 0 ∧
         evalRowH s dictStart ql qend nr isConst col j 0 = 0) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro j hj hdj
      by_cases hjnr : j < nr
      · exact hprem j hjnr
      · have hjge : firstRow ≤ j := by rcases hfr_nr with rfl | rfl <;> omega
        have hcj := hall_from j hjge hj
        rcases checkQColRows_step_nz s dictStart ql qend nr isConst col total j hj hcj with
          ⟨heq, hp⟩ | ⟨_, _, hused | hnz⟩
        · by_cases hic : isConst = 1
          · have ⟨hpos, _⟩ := hp.1 hic; omega
          · have ⟨hh, _⟩ := hp.2 hic; have := hB126_pos; omega
        · obtain ⟨k, hkj, hkt, hor⟩ := rowUsedAfter_sound s ql qend nr j (j + 1) total hused
          have hknz := ih (total - 1 - k) (by omega) k hkt rfl
          have ⟨_, _, hri_nz, hrj_nz⟩ := evalRowH_step_inputs (by omega : nr ≤ k) hknz
          rcases hor with h0 | h1
          · rwa [h0] at hri_nz
          · rwa [h1] at hrj_nz
        · exact hnz
  intro j hj
  exact hdown (total - 1 - j) j hj rfl

private theorem checkQDictRowCols_covers (s : List Nat) (dictStart ql qend nr firstRow total p dce : Nat)
    {ps : List (Nat × Int)} (hps : parseSparsePairs s p dce = some ps)
    (hok : checkQDictRowCols s dictStart ql qend nr firstRow total p dce = 1) :
    ∀ col v, (col, v) ∈ ps → checkQColRows s dictStart ql qend nr 0 col firstRow total = 1 := by
  rw [parseSparsePairs.eq_def] at hps; dsimp only at hps
  rw [checkQDictRowCols.eq_def] at hok; dsimp only at hok
  let a := skipSp s p dce
  by_cases h1 : a ≥ dce ∨ a ≥ s.length
  · dsimp only [a] at h1; simp only [h1, ↓reduceIte] at hps
    injection hps with hp; subst hp; intro _ _ hm; contradiction
  · dsimp only [a] at h1; simp only [h1, ↓reduceIte] at hps hok
    by_cases h2 : a < p
    · dsimp only [a] at h2; simp only [h2, ↓reduceIte] at hok; contradiction
    · dsimp only [a] at h2; simp only [h2, ↓reduceIte] at hps hok
      let e := tokEnd s a dce
      by_cases h3 : e ≤ a ∨ e > dce
      · dsimp only [e, a] at h3; simp only [h3, ↓reduceIte] at hok; contradiction
      · dsimp only [e, a] at h3; simp only [h3, ↓reduceIte] at hps hok
        let cp := findColon s a e
        by_cases h4 : cp < a ∨ cp + 1 ≥ e
        · dsimp only [cp, e, a] at h4; simp only [h4, ↓reduceIte] at hps; contradiction
        · dsimp only [cp, e, a] at h4; simp only [h4, ↓reduceIte] at hps
          have h4' : ¬ (cp < a ∨ cp ≥ e) := by dsimp only [cp, e, a] at h4 ⊢; omega
          dsimp only [cp, e, a] at h4'; simp only [h4', ↓reduceIte] at hok
          let c := parseSmallNat s a cp 65536
          by_cases h5 : c ≥ 65536
          · dsimp only [c, cp, a] at h5; rw [ite_eq_left_iff.mpr fun h => absurd h5 h] at hok; contradiction
          · dsimp only [c, cp, a] at h5; rw [ite_eq_right_iff.mpr fun h => absurd h h5] at hps hok
            cases hd : decode254 (parseS254H s (cp + 1) e 1) (parseS254H s (cp + 1) e 0) with
            | none => dsimp only [cp, e, a] at hd; rw [hd] at hps; contradiction
            | some v0 =>
              dsimp only [cp, e, a] at hd; rw [hd] at hps; dsimp only at hps
              split at hps
              · contradiction
              · cases hrest : parseSparsePairs s e dce with
                | none => dsimp only [e, a] at hrest; rw [hrest] at hps; simp at hps
                | some ps' =>
                  dsimp only [e, a] at hrest; rw [hrest] at hps
                  dsimp only [Option.map] at hps
                  injection hps with hps'
                  by_cases hcol0 : checkQColRows s dictStart ql qend nr 0 c firstRow total = 0
                  · dsimp only [c, cp, a] at hcol0; rw [ite_eq_left_iff.mpr fun h => absurd hcol0 h] at hok; contradiction
                  · dsimp only [c, cp, a] at hcol0; rw [ite_eq_right_iff.mpr fun h => absurd h hcol0] at hok
                    have hcol1 : checkQColRows s dictStart ql qend nr 0 c firstRow total = 1 := by
                      rcases checkQColRows_bin s dictStart ql qend nr 0 c firstRow total with h0 | h1'
                      · exact absurd h0 hcol0
                      · exact h1'
                    have ih := checkQDictRowCols_covers s dictStart ql qend nr firstRow total e dce hrest hok
                    intro col v hmem
                    rw [← hps'] at hmem
                    cases hmem with
                    | head => exact hcol1
                    | tail _ hm => exact ih col v hm
termination_by dce - p
decreasing_by dsimp only [e, a] at *; omega

private theorem checkQAllCols_covers (s : List Nat) (dictStart ql qend idsStart pipe nr firstRow total : Nat)
    {dict : List Row} (hcd : collectDict s dictStart ql = some dict)
    (hids : ∀ j, j < nr → qIdAt s idsStart pipe j < dict.length)
    (k : Nat) (hok : checkQAllCols s dictStart ql qend idsStart pipe nr firstRow total k = 1) :
    ∀ j (hj : j < nr), k ≤ j → ∀ col,
      (dict[qIdAt s idsStart pipe j]'(hids j hj)).coeff.getD col 0 ≠ 0 →
      checkQColRows s dictStart ql qend nr 0 col firstRow total = 1 := by
  rw [checkQAllCols.eq_def] at hok
  by_cases hk : k ≥ nr
  · intro j hj hkj; omega
  · simp only [hk, ↓reduceIte] at hok
    have hid : qIdAt s idsStart pipe k < dict.length := hids k (by omega)
    have hdl := nthDLine_sound s dictStart ql (qIdAt s idsStart pipe k) hcd hid
    dsimp only at hdl
    let dl := nthDLine s dictStart ql (qIdAt s idsStart pipe k)
    let dce := lineCend s dl
    have h1 : ¬ dl ≥ ql := by dsimp only [dl]; omega
    have h2 : ¬ (dce < dl ∨ dce > s.length) := by dsimp only [dce, dl]; omega
    dsimp only [dl, dce] at h1 h2
    simp only [h1, h2, ↓reduceIte] at hok
    have hr_ok := hdl.2.2.2.1
    unfold sparseRowOk at hr_ok
    let a := skipSp s dl dce
    by_cases ha : a < dl ∨ a ≥ dce ∨ a ≥ s.length
    · dsimp only [a, dl, dce] at ha; simp only [ha, ↓reduceIte] at hr_ok; contradiction
    · dsimp only [a, dl, dce] at ha; simp only [ha, ↓reduceIte] at hr_ok
      have ha' : ¬ (a < dl ∨ a ≥ dce) := by dsimp only [a, dl, dce]; omega
      dsimp only [a, dl, dce] at ha'; simp only [ha', ↓reduceIte] at hok
      split at hr_ok
      · contradiction
      · split at hr_ok
        · contradiction
        · let c0 := skipSp s (a + 1) dce
          by_cases hc0 : c0 < a + 1 ∨ c0 ≥ dce
          · dsimp only [c0, a, dl, dce] at hc0; simp only [hc0, ↓reduceIte] at hr_ok; contradiction
          · dsimp only [c0, a, dl, dce] at hc0; simp only [hc0, ↓reduceIte] at hr_ok
            have hc0' : ¬ (c0 < a + 1 ∨ c0 > dce) := by dsimp only [c0, a, dl, dce]; omega
            dsimp only [c0, a, dl, dce] at hc0'; simp only [hc0', ↓reduceIte] at hok
            let c1 := tokEnd s c0 dce
            by_cases hc1 : c1 < c0 ∨ c1 > dce
            · dsimp only [c1, c0, a, dl, dce] at hc1; simp only [hc1, ↓reduceIte] at hr_ok; contradiction
            · dsimp only [c1, c0, a, dl, dce] at hc1; simp only [hc1, ↓reduceIte] at hr_ok hok
              split at hr_ok
              · contradiction
              · obtain ⟨ps0, hps0, hps0_sort, _⟩ := sparsePairsOk_parse s c1 dce 0 0 hr_ok
                by_cases hdc0 : checkQDictRowCols s dictStart ql qend nr firstRow total c1 dce = 0
                · dsimp only [c1, c0, a, dl, dce] at hdc0; simp only [hdc0, ↓reduceIte] at hok; contradiction
                · dsimp only [c1, c0, a, dl, dce] at hdc0; simp only [hdc0, ↓reduceIte] at hok
                  have hdc1 : checkQDictRowCols s dictStart ql qend nr firstRow total c1 dce = 1 := by
                    rcases checkQDictRowCols_bin s dictStart ql qend nr firstRow total c1 dce with h0 | h1'
                    · exact absurd h0 hdc0
                    · exact h1'
                  have hcovk := checkQDictRowCols_covers s dictStart ql qend nr firstRow total c1 dce hps0 hdc1
                  have ih := checkQAllCols_covers s dictStart ql qend idsStart pipe nr firstRow total hcd hids (k + 1) hok
                  intro j hj hkj col hnz
                  by_cases hjk : j = k
                  · subst hjk
                    have hc_eq : (dict[qIdAt s idsStart pipe j]'hid).coeff = buildCoeff 0 ps0 :=
                      parseSparseRow_pairs hdl.2.2.2.2 hps0
                    have hsort0 : PairsSorted 0 ps0 := by simpa using hps0_sort
                    rw [hc_eq, getD_buildCoeff_zero hsort0 col] at hnz
                    cases hlu : ps0.lookup col with
                    | none => rw [hlu] at hnz; exact absurd rfl hnz
                    | some v =>
                      have hmem : (col, v) ∈ ps0 := mem_of_lookup_eq_some hlu
                      exact hcovk col v hmem
                  · exact ih j hj (by omega) col hnz
termination_by nr - k

/-- Core verification theorem: `evalRowH` matching all present columns & constant implies
    `parseQSteps` succeeds and `Ode.Arithmetic.verify starts.toArray steps = true`. -/
private theorem verify_from_evalRowH (s : List Nat) (dictStart ql qend nr ns : Nat)
    (hql : skipSp s ql qend ≥ ql ∧ skipSp s ql qend < qend ∧ skipSp s ql qend < s.length)
    (hpipe : findQPipe s (skipSp s ql qend + 1) qend ≥ skipSp s ql qend + 1 ∧
             findQPipe s (skipSp s ql qend + 1) qend ≤ qend)
    (hnr : nr > 0)
    (starts : List Row) (hlen_s : starts.length = nr)
    (hstarts_eval : ∀ j (hj : j < nr),
      decode254 (evalRowH s dictStart ql qend nr 1 0 j 1) (evalRowH s dictStart ql qend nr 1 0 j 0) =
        some (starts[j]'(by omega)).constant ∧
      ∀ col, decode254 (evalRowH s dictStart ql qend nr 0 col j 1) (evalRowH s dictStart ql qend nr 0 col j 0) =
        some ((starts[j]'(by omega)).coeff.getD col 0))
    (hconst_nz : ∀ j, j < nr + ns → ¬ (evalRowH s dictStart ql qend nr 1 0 j 1 = 0 ∧
                                        evalRowH s dictStart ql qend nr 1 0 j 0 = 0))
    (hconst_last : evalRowH s dictStart ql qend nr 1 0 (nr + ns - 1) 1 < B126)
    (hcol_nz : ∀ col, (∃ (j : Nat) (hj : j < nr), (starts[j]'(by omega)).coeff.getD col 0 ≠ 0) →
      (∀ j, j < nr + ns → ¬ (evalRowH s dictStart ql qend nr 0 col j 1 = 0 ∧
                             evalRowH s dictStart ql qend nr 0 col j 0 = 0)) ∧
      evalRowH s dictStart ql qend nr 0 col (nr + ns - 1) 1 = B126 ∧
      evalRowH s dictStart ql qend nr 0 col (nr + ns - 1) 0 = 0) :
    ∃ steps, parseQSteps s ql qend nr ns 0 = some steps ∧ verify starts.toArray steps = true := by
  have hdec_const : ∀ j, j < nr + ns → ∃ cv,
      decode254 (evalRowH s dictStart ql qend nr 1 0 j 1) (evalRowH s dictStart ql qend nr 1 0 j 0) = some cv := by
    intro j hj
    have ⟨h1, h0⟩ := evalRowH_bounds s dictStart ql qend nr 1 0 j
    have hnz := hconst_nz j hj
    unfold decode254
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnz), ite_eq_left_iff.mpr (fun h => absurd ⟨h1, h0⟩ h)]
    exact ⟨_, rfl⟩
  have hdec_col : ∀ col, (∃ (j : Nat) (hj : j < nr), (starts[j]'(by omega)).coeff.getD col 0 ≠ 0) →
      ∀ j, j < nr + ns → ∃ v,
        decode254 (evalRowH s dictStart ql qend nr 0 col j 1) (evalRowH s dictStart ql qend nr 0 col j 0) = some v := by
    intro col hpres j hj
    have ⟨h1, h0⟩ := evalRowH_bounds s dictStart ql qend nr 0 col j
    have hnz := (hcol_nz col hpres).1 j hj
    unfold decode254
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnz), ite_eq_left_iff.mpr (fun h => absurd ⟨h1, h0⟩ h)]
    exact ⟨_, rfl⟩
  have hha : ¬ (skipSp s ql qend < ql ∨ skipSp s ql qend ≥ qend ∨ skipSp s ql qend ≥ s.length) := by omega
  have hhp : ¬ (findQPipe s (skipSp s ql qend + 1) qend < skipSp s ql qend + 1 ∨
                findQPipe s (skipSp s ql qend + 1) qend > qend) := by omega
  have hstep_ok : ∀ (st : Nat) (rows : Array Row),
      st < ns → rows.size = nr + st →
      (∀ j (hj : j < rows.size),
        decode254 (evalRowH s dictStart ql qend nr 1 0 j 1) (evalRowH s dictStart ql qend nr 1 0 j 0) =
          some (rows[j]'hj).constant ∧
        (∀ col, (∃ (k : Nat) (hk : k < nr), (starts[k]'(by omega)).coeff.getD col 0 ≠ 0) →
          decode254 (evalRowH s dictStart ql qend nr 0 col j 1) (evalRowH s dictStart ql qend nr 0 col j 0) =
            some ((rows[j]'hj).coeff.getD col 0)) ∧
        (∀ col, (∀ k (hk : k < nr), (starts[k]'(by omega)).coeff.getD col 0 = 0) →
          (rows[j]'hj).coeff.getD col 0 = 0)) →
      let ri := qStepIdx s ql qend nr st 0
      let rj := qStepIdx s ql qend nr st 1
      let a := u254 (qStepCoefH s ql qend st 1 1) (qStepCoefH s ql qend st 1 0)
      let b := u254 (qStepCoefH s ql qend st 3 1) (qStepCoefH s ql qend st 3 0)
      let d := u254 (qStepCoefH s ql qend st 4 1) (qStepCoefH s ql qend st 4 0)
      a > 0 ∧ b > 0 ∧ d > 0 ∧
      ∃ newRow, derive rows ⟨ri, a, rj, b, d⟩ = some newRow ∧
        decode254 (evalRowH s dictStart ql qend nr 1 0 (nr + st) 1) (evalRowH s dictStart ql qend nr 1 0 (nr + st) 0) =
          some newRow.constant ∧
        (∀ col, (∃ (k : Nat) (hk : k < nr), (starts[k]'(by omega)).coeff.getD col 0 ≠ 0) →
          decode254 (evalRowH s dictStart ql qend nr 0 col (nr + st) 1) (evalRowH s dictStart ql qend nr 0 col (nr + st) 0) =
            some (newRow.coeff.getD col 0)) ∧
        (∀ col, (∀ k (hk : k < nr), (starts[k]'(by omega)).coeff.getD col 0 = 0) →
          newRow.coeff.getD col 0 = 0) := by
    intro st rows hst hsz hinv
    have hknz := hconst_nz (nr + st) (by omega)
    have ⟨hri_lt, hrj_lt, _, _⟩ := evalRowH_step_inputs (k := nr + st) (by omega) hknz
    simp only [Nat.add_sub_cancel_left] at hri_lt hrj_lt
    have hri_sz : qStepIdx s ql qend nr st 0 < rows.size := by omega
    have hrj_sz : qStepIdx s ql qend nr st 1 < rows.size := by omega
    have hunfold : ∀ (isConst col : Nat) (z : Int),
        decode254 (evalRowH s dictStart ql qend nr isConst col (nr + st) 1)
          (evalRowH s dictStart ql qend nr isConst col (nr + st) 0) = some z →
        ∀ (xi xj : Int),
          decode254 (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr st 0) 1)
            (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr st 0) 0) = some xi →
          decode254 (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr st 1) 1)
            (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr st 1) 0) = some xj →
          let a := u254 (qStepCoefH s ql qend st 1 1) (qStepCoefH s ql qend st 1 0)
          let b := u254 (qStepCoefH s ql qend st 3 1) (qStepCoefH s ql qend st 3 0)
          let d := u254 (qStepCoefH s ql qend st 4 1) (qStepCoefH s ql qend st 4 0)
          a > 0 ∧ b > 0 ∧ d > 0 ∧
          (isConst = 0 → z * (d : Int) = (a : Int) * xi + (b : Int) * xj) ∧
          (isConst = 1 → z = ((a : Int) * xi + (b : Int) * xj) / (d : Int)) := by
      intro isConst col z hz xi xj hxi hxj
      rw [evalRowH.eq_def, evalRowH.eq_def] at hz
      have hge_nr : ¬ (nr + st < nr) := by omega
      have hlt_ij : ¬ (qStepIdx s ql qend nr st 0 ≥ nr + st ∨ qStepIdx s ql qend nr st 1 ≥ nr + st) := by omega
      simp only [hha, hhp, hge_nr, Nat.add_sub_cancel_left, hlt_ij, ↓reduceIte] at hz
      let ph := s254MulH (qStepCoefH s ql qend st 1 1) (qStepCoefH s ql qend st 1 0)
        (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr st 0) 1)
        (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr st 0) 0) 1
      let pl := s254MulH (qStepCoefH s ql qend st 1 1) (qStepCoefH s ql qend st 1 0)
        (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr st 0) 1)
        (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr st 0) 0) 0
      let qh := s254MulH (qStepCoefH s ql qend st 3 1) (qStepCoefH s ql qend st 3 0)
        (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr st 1) 1)
        (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr st 1) 0) 1
      let qlv := s254MulH (qStepCoefH s ql qend st 3 1) (qStepCoefH s ql qend st 3 0)
        (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr st 1) 1)
        (evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr st 1) 0) 0
      have hadd_nz : ¬ (s254AddH ph pl qh qlv 1 = 0 ∧ s254AddH ph pl qh qlv 0 = 0) := by
        intro h0
        have : s254DivH 0 0 (qStepCoefH s ql qend st 4 1) (qStepCoefH s ql qend st 4 0) isConst 1 = 0 ∧
               s254DivH 0 0 (qStepCoefH s ql qend st 4 1) (qStepCoefH s ql qend st 4 0) isConst 0 = 0 := by
          unfold s254DivH isZero256; simp
        change decode254 (s254DivH (s254AddH ph pl qh qlv 1) (s254AddH ph pl qh qlv 0)
            (qStepCoefH s ql qend st 4 1) (qStepCoefH s ql qend st 4 0) isConst 1)
          (s254DivH (s254AddH ph pl qh qlv 1) (s254AddH ph pl qh qlv 0)
            (qStepCoefH s ql qend st 4 1) (qStepCoefH s ql qend st 4 0) isConst 0) = some z at hz
        rw [h0.1, h0.2, this.1, this.2] at hz; simp [decode254] at hz
      have hadd_dec : ∃ sv, decode254 (s254AddH ph pl qh qlv 1) (s254AddH ph pl qh qlv 0) = some sv := by
        unfold decode254
        rw [ite_eq_right_iff.mpr (fun h => absurd h hadd_nz),
            ite_eq_left_iff.mpr (fun h => absurd ⟨s254Add_hi_lt .., s254Add_lo_lt ..⟩ h)]
        exact ⟨_, rfl⟩
      obtain ⟨sv, hsv⟩ := hadd_dec
      have ⟨_, hdpos, hdiv0, hdiv1⟩ := s254Div_sound (qStepCoefH_lo_lt s ql qend st 4) hsv hz
      have hp_nz : ¬ (ph = 0 ∧ pl = 0) := by
        intro h0
        have : s254AddH 0 0 qh qlv 1 = 0 ∧ s254AddH 0 0 qh qlv 0 = 0 := by unfold s254AddH isZero256; simp
        rw [h0.1, h0.2, this.1, this.2] at hsv; simp [decode254] at hsv
      have hq_nz : ¬ (qh = 0 ∧ qlv = 0) := by
        intro h0
        have : s254AddH ph pl 0 0 1 = 0 ∧ s254AddH ph pl 0 0 0 = 0 := by unfold s254AddH isZero256; simp
        rw [h0.1, h0.2, this.1, this.2] at hsv; simp [decode254] at hsv
      have hpm_bd := s254Mul_bounds
        (ah := qStepCoefH s ql qend st 1 1)
        (xh := evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr st 0) 1)
        (qStepCoefH_lo_lt s ql qend st 1)
        (evalRowH_bounds s dictStart ql qend nr isConst col (qStepIdx s ql qend nr st 0)).2
      have hqm_bd := s254Mul_bounds
        (ah := qStepCoefH s ql qend st 3 1)
        (xh := evalRowH s dictStart ql qend nr isConst col (qStepIdx s ql qend nr st 1) 1)
        (qStepCoefH_lo_lt s ql qend st 3)
        (evalRowH_bounds s dictStart ql qend nr isConst col (qStepIdx s ql qend nr st 1)).2
      have hp_dec : ∃ pv, decode254 ph pl = some pv := by
        unfold decode254
        rw [ite_eq_right_iff.mpr (fun h => absurd h hp_nz),
            ite_eq_left_iff.mpr (fun h => absurd ⟨hpm_bd.1, hpm_bd.2⟩ h)]
        exact ⟨_, rfl⟩
      have hq_dec : ∃ qv, decode254 qh qlv = some qv := by
        unfold decode254
        rw [ite_eq_right_iff.mpr (fun h => absurd h hq_nz),
            ite_eq_left_iff.mpr (fun h => absurd ⟨hqm_bd.1, hqm_bd.2⟩ h)]
        exact ⟨_, rfl⟩
      obtain ⟨pv, hpv⟩ := hp_dec
      obtain ⟨qv, hqv⟩ := hq_dec
      have ⟨_, hapos, hpeq⟩ := s254Mul_sound (qStepCoefH_lo_lt s ql qend st 1) hxi hpv
      have ⟨_, hbpos, hqeq⟩ := s254Mul_sound (qStepCoefH_lo_lt s ql qend st 3) hxj hqv
      have hsveq := s254Add_sound hpv hqv hsv
      rw [hpeq, hqeq] at hsveq
      exact ⟨hapos, hbpos, hdpos, fun h0 => (hdiv0 h0).trans hsveq, fun h1 => (hdiv1 h1).trans (by rw [hsveq])⟩
    obtain ⟨zc, hzc⟩ := hdec_const (nr + st) (by omega)
    have ⟨hapos, hbpos, hdpos, _, hzc_eq⟩ :=
      hunfold 1 0 zc hzc _ _ (hinv _ hri_sz).1 (hinv _ hrj_sz).1
    let a := u254 (qStepCoefH s ql qend st 1 1) (qStepCoefH s ql qend st 1 0)
    let b := u254 (qStepCoefH s ql qend st 3 1) (qStepCoefH s ql qend st 3 0)
    let d := u254 (qStepCoefH s ql qend st 4 1) (qStepCoefH s ql qend st 4 0)
    let comb := combine a (rows[qStepIdx s ql qend nr st 0]'hri_sz) b (rows[qStepIdx s ql qend nr st 1]'hrj_sz)
    have hexact : ∀ col, (d : Int) * (comb.coeff.getD col 0 / (d : Int)) = comb.coeff.getD col 0 := by
      intro col
      rw [getD_combine]
      by_cases hpres : ∃ (k : Nat) (hk : k < nr), (starts[k]'(by omega)).coeff.getD col 0 ≠ 0
      · obtain ⟨zv, hzv⟩ := hdec_col col hpres (nr + st) (by omega)
        have ⟨_, _, _, hzv_eq, _⟩ :=
          hunfold 0 col zv hzv _ _ ((hinv _ hri_sz).2.1 col hpres) ((hinv _ hrj_sz).2.1 col hpres)
        have hmul := hzv_eq rfl
        have hdiv : ((a : Int) * (rows[qStepIdx s ql qend nr st 0]'hri_sz).coeff.getD col 0 +
            (b : Int) * (rows[qStepIdx s ql qend nr st 1]'hrj_sz).coeff.getD col 0) / (d : Int) = zv := by
          rw [← hmul, Int.mul_ediv_cancel _ (by omega)]
        rw [hdiv, Int.mul_comm]; exact hmul
      · have habs : ∀ k (hk : k < nr), (starts[k]'(by omega)).coeff.getD col 0 = 0 := by
          intro k hk; by_cases h0 : (starts[k]'(by omega)).coeff.getD col 0 = 0
          · exact h0
          · exact absurd ⟨k, hk, h0⟩ hpres
        rw [(hinv _ hri_sz).2.2 col habs, (hinv _ hrj_sz).2.2 col habs]
        simp
    have hdiv_eq := divide_of_exact d comb hexact
    refine ⟨hapos, hbpos, hdpos, ⟨quotient d comb.coeff, comb.constant / d⟩, ?_, ?_, ?_, ?_⟩
    · unfold derive
      rw [Array.getElem?_eq_getElem hri_sz, Array.getElem?_eq_getElem hrj_sz]
      dsimp only
      have hnz_abd : ¬ (a = 0 ∨ b = 0 ∨ d = 0) := by omega
      dsimp only [a, b, d] at hnz_abd
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnz_abd)]
      exact hdiv_eq
    · rw [hzc]; congr 1; exact hzc_eq rfl
    · intro col hpres
      obtain ⟨zv, hzv⟩ := hdec_col col hpres (nr + st) (by omega)
      have ⟨_, _, _, hzv_eq, _⟩ :=
        hunfold 0 col zv hzv _ _ ((hinv _ hri_sz).2.1 col hpres) ((hinv _ hrj_sz).2.1 col hpres)
      rw [hzv]; congr 1; dsimp only
      rw [getD_quotient, getD_combine, ← hzv_eq rfl, Int.mul_ediv_cancel _ (by omega)]
    · intro col habs
      dsimp only
      rw [getD_quotient, getD_combine, (hinv _ hri_sz).2.2 col habs, (hinv _ hrj_sz).2.2 col habs]
      simp
  have hloop : ∀ (rem st : Nat) (rows : Array Row),
      st + rem = ns → rows.size = nr + st →
      (∀ j (hj : j < rows.size),
        decode254 (evalRowH s dictStart ql qend nr 1 0 j 1) (evalRowH s dictStart ql qend nr 1 0 j 0) =
          some (rows[j]'hj).constant ∧
        (∀ col, (∃ (k : Nat) (hk : k < nr), (starts[k]'(by omega)).coeff.getD col 0 ≠ 0) →
          decode254 (evalRowH s dictStart ql qend nr 0 col j 1) (evalRowH s dictStart ql qend nr 0 col j 0) =
            some ((rows[j]'hj).coeff.getD col 0)) ∧
        (∀ col, (∀ k (hk : k < nr), (starts[k]'(by omega)).coeff.getD col 0 = 0) →
          (rows[j]'hj).coeff.getD col 0 = 0)) →
      ∃ steps, parseQSteps s ql qend nr rem st = some steps ∧ verify rows steps = true := by
    intro rem
    induction rem with
    | zero =>
      intro st rows hsr hsz hinv
      refine ⟨[], rfl, ?_⟩
      unfold verify
      have hlast_lt : rows.size - 1 < rows.size := by omega
      rw [Array.getElem?_eq_getElem hlast_lt]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      have hidx : rows.size - 1 = nr + ns - 1 := by omega
      constructor
      · apply allZero_of_getD
        intro col
        by_cases hpres : ∃ (k : Nat) (hk : k < nr), (starts[k]'(by omega)).coeff.getD col 0 ≠ 0
        · have hde := (hinv (rows.size - 1) hlast_lt).2.1 col hpres
          have ⟨h1, h0⟩ := (hcol_nz col hpres).2
          rw [← hidx] at h1 h0
          rw [decode254_eq_zero_of h1 h0] at hde
          exact (Option.some.inj hde).symm
        · have habs : ∀ k (hk : k < nr), (starts[k]'(by omega)).coeff.getD col 0 = 0 := by
            intro k hk; by_cases h0 : (starts[k]'(by omega)).coeff.getD col 0 = 0
            · exact h0
            · exact absurd ⟨k, hk, h0⟩ hpres
          exact (hinv (rows.size - 1) hlast_lt).2.2 col habs
      · have hde := (hinv (rows.size - 1) hlast_lt).1
        have hcl : evalRowH s dictStart ql qend nr 1 0 (rows.size - 1) 1 < B126 := by rwa [hidx]
        exact decode254_neg_of_lt hde hcl
    | succ rem' ih =>
      intro st rows hsr hsz hinv
      have ⟨hapos, hbpos, hdpos, newRow, hder, hnc, hnp, hna⟩ := hstep_ok st rows (by omega) hsz hinv
      have hinv' : ∀ j (hj : j < (rows.push newRow).size),
          decode254 (evalRowH s dictStart ql qend nr 1 0 j 1) (evalRowH s dictStart ql qend nr 1 0 j 0) =
            some ((rows.push newRow)[j]'hj).constant ∧
          (∀ col, (∃ (k : Nat) (hk : k < nr), (starts[k]'(by omega)).coeff.getD col 0 ≠ 0) →
            decode254 (evalRowH s dictStart ql qend nr 0 col j 1) (evalRowH s dictStart ql qend nr 0 col j 0) =
              some (((rows.push newRow)[j]'hj).coeff.getD col 0)) ∧
          (∀ col, (∀ k (hk : k < nr), (starts[k]'(by omega)).coeff.getD col 0 = 0) →
            ((rows.push newRow)[j]'hj).coeff.getD col 0 = 0) := by
        intro j hj
        rw [Array.size_push] at hj
        by_cases hlt : j < rows.size
        · simp only [Array.getElem_push_lt hlt]; exact hinv j hlt
        · have hjeq : j = rows.size := by omega
          subst hjeq
          simp only [Array.getElem_push_eq]
          rw [hsz]; exact ⟨hnc, hnp, hna⟩
      obtain ⟨rest, hrest, hver⟩ := ih (st + 1) (rows.push newRow) (by omega) (by rw [Array.size_push]; omega) hinv'
      let step : Step := ⟨qStepIdx s ql qend nr st 0,
        u254 (qStepCoefH s ql qend st 1 1) (qStepCoefH s ql qend st 1 0),
        qStepIdx s ql qend nr st 1,
        u254 (qStepCoefH s ql qend st 3 1) (qStepCoefH s ql qend st 3 0),
        u254 (qStepCoefH s ql qend st 4 1) (qStepCoefH s ql qend st 4 0)⟩
      refine ⟨step :: rest, ?_, ?_⟩
      · unfold parseQSteps
        have hnz : ¬ (step.a = 0 ∨ step.b = 0 ∨ step.d = 0) := by dsimp only [step]; omega
        dsimp only [step] at hnz
        change (if u254 (qStepCoefH s ql qend st 1 1) (qStepCoefH s ql qend st 1 0) = 0 ∨
                  u254 (qStepCoefH s ql qend st 3 1) (qStepCoefH s ql qend st 3 0) = 0 ∨
                  u254 (qStepCoefH s ql qend st 4 1) (qStepCoefH s ql qend st 4 0) = 0 then none
                else (parseQSteps s ql qend nr rem' (st + 1)).map (step :: ·)) = some (step :: rest)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnz), hrest]; rfl
      · unfold verify; rw [hder]; exact hver
  apply hloop ns 0 starts.toArray (by omega) (by simp [hlen_s])
  intro j hj
  have hj_nr : j < nr := by simp [hlen_s] at hj; exact hj
  simp only [List.getElem_toArray]
  exact ⟨(hstarts_eval j hj_nr).1, fun col _ => (hstarts_eval j hj_nr).2 col,
         fun col habs => habs j hj_nr⟩

theorem checkQLine_sound {s : List Nat} {dictStart gStart ql qend : Nat} {dict given : List Row}
    (hqend : qend ≤ s.length)
    (hcd : collectDict s dictStart ql = some dict)
    (hcg : collectGiven s gStart ql = some given)
    (hok : checkQLine s dictStart gStart ql qend dict.length = 1) :
    ∃ starts steps, parseQLine s ql qend dict = some (starts, steps) ∧
      Ode.Arithmetic.refutes given starts steps = true := by
  unfold checkQLine at hok
  unfold parseQLine
  let a := skipSp s ql qend
  by_cases h1 : a < ql ∨ a ≥ qend ∨ byteAt s a ≠ 113 ∨ a + 1 ≥ qend ∨ byteAt s (a + 1) ≠ 32
  · dsimp only [a] at h1; simp only [h1, ↓reduceIte] at hok; contradiction
  · dsimp only [a] at h1; simp only [h1, ↓reduceIte] at hok ⊢
    let pipe := findQPipe s (a + 1) qend
    by_cases h2 : pipe < a + 1 ∨ pipe > qend
    · dsimp only [pipe, a] at h2; simp only [h2, ↓reduceIte] at hok; contradiction
    · dsimp only [pipe, a] at h2; simp only [h2, ↓reduceIte] at hok ⊢
      let nr := countQIds s (a + 1) pipe dict.length 0
      by_cases h3 : nr = 0
      · dsimp only [nr, pipe, a] at h3; simp only [h3, ↓reduceIte] at hok; contradiction
      · dsimp only [nr, pipe, a] at h3; simp only [h3, ↓reduceIte] at hok ⊢
        have hnr_pos : nr > 0 := by dsimp only [nr, pipe, a]; omega
        let ns := if pipe ≥ qend then nr - 1 else countQSteps s (pipe + 1) qend nr 0
        let firstRow := if ns = 0 then 0 else nr
        by_cases h4 : pipe < qend ∧ ns = 0
        · dsimp only [ns, nr, pipe, a] at h4; simp only [h4, and_self, ↓reduceIte] at hok; contradiction
        · dsimp only [ns, nr, pipe, a] at h4; simp only [h4, ↓reduceIte] at hok ⊢
          by_cases h5 : nr + ns > 256
          · dsimp only [ns, nr, pipe, a] at h5; simp only [h5, ↓reduceIte] at hok; contradiction
          · dsimp only [ns, nr, pipe, a] at h5; simp only [h5, ↓reduceIte] at hok ⊢
            by_cases h6 : checkQPremises s dictStart gStart ql (a + 1) pipe nr 0 = 0
            · dsimp only [nr, pipe, a] at h6; simp only [h6, ↓reduceIte] at hok; contradiction
            · dsimp only [nr, pipe, a] at h6; simp only [h6, ↓reduceIte] at hok
              by_cases h7 : checkQColRows s dictStart ql qend nr 1 0 firstRow (nr + ns) = 0
              · dsimp only [firstRow, ns, nr, pipe, a] at h7; simp only [h7, ↓reduceIte] at hok; contradiction
              · dsimp only [firstRow, ns, nr, pipe, a] at h7; simp only [h7, ↓reduceIte] at hok
                have hids := (countQIds_lt s (a + 1) pipe dict.length 0 hnr_pos).2
                simp only [Nat.sub_zero] at hids
                obtain ⟨starts, hstarts, hlen_s, hget_s⟩ := parseQStarts_of_lt s (a + 1) pipe dict nr 0 (by simpa using hids)
                have hprem1 : checkQPremises s dictStart gStart ql (a + 1) pipe nr 0 = 1 := by
                  rcases checkQPremises_bin s dictStart gStart ql (a + 1) pipe nr 0 with h0 | h1'
                  · exact absurd h0 h6
                  · exact h1'
                have hall_given : allAmong given starts = true := by
                  apply allAmong_of_subset
                  intro r hr
                  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
                  have hj_nr : j < nr := by omega
                  rw [hget_s j hj_nr]
                  simpa using checkQPremises_sound s dictStart gStart ql (a + 1) pipe nr hcd hcg hids 0 hprem1 j hj_nr (Nat.zero_le _)
                have hconst1 : checkQColRows s dictStart ql qend nr 1 0 firstRow (nr + ns) = 1 := by
                  rcases checkQColRows_bin s dictStart ql qend nr 1 0 firstRow (nr + ns) with h0 | h1'
                  · exact absurd h0 h7
                  · exact h1'
                have hql_ok : a ≥ ql ∧ a < qend ∧ a < s.length := by dsimp only [a] at h1 ⊢; omega
                have hpipe_ok : pipe ≥ a + 1 ∧ pipe ≤ qend := by dsimp only [pipe, a] at h2 ⊢; omega
                have hstarts_eval : ∀ j (hj : j < nr),
                    decode254 (evalRowH s dictStart ql qend nr 1 0 j 1) (evalRowH s dictStart ql qend nr 1 0 j 0) =
                      some (starts[j]'(by omega)).constant ∧
                    ∀ col, decode254 (evalRowH s dictStart ql qend nr 0 col j 1) (evalRowH s dictStart ql qend nr 0 col j 0) =
                      some ((starts[j]'(by omega)).coeff.getD col 0) := by
                  intro j hj
                  have hid : qIdAt s (a + 1) pipe j < dict.length := hids j hj
                  have hdl := nthDLine_sound s dictStart ql (qIdAt s (a + 1) pipe j) hcd hid
                  dsimp only at hdl
                  obtain ⟨r', _, hr', _, _, hrc, hrcol⟩ := sparseRowOk_parse hdl.2.2.2.1
                  rw [hdl.2.2.2.2] at hr'; injection hr' with hrr; subst hrr
                  have hgetj := hget_s j hj
                  simp only [Nat.zero_add] at hgetj
                  have ha_n : ¬ (skipSp s ql qend < ql ∨ skipSp s ql qend ≥ qend ∨ skipSp s ql qend ≥ s.length) := by omega
                  have hp_n : ¬ (findQPipe s (skipSp s ql qend + 1) qend < skipSp s ql qend + 1 ∨
                                 findQPipe s (skipSp s ql qend + 1) qend > qend) := by omega
                  have hdl_lt : ¬ nthDLine s dictStart ql (qIdAt s (skipSp s ql qend + 1) (findQPipe s (skipSp s ql qend + 1) qend) j) ≥ ql := by
                    dsimp only [a, pipe] at hdl; omega
                  have hdce_ok : ¬ (lineCend s (nthDLine s dictStart ql (qIdAt s (skipSp s ql qend + 1) (findQPipe s (skipSp s ql qend + 1) qend) j)) <
                      nthDLine s dictStart ql (qIdAt s (skipSp s ql qend + 1) (findQPipe s (skipSp s ql qend + 1) qend) j) ∨
                      lineCend s (nthDLine s dictStart ql (qIdAt s (skipSp s ql qend + 1) (findQPipe s (skipSp s ql qend + 1) qend) j)) > s.length) := by
                    dsimp only [a, pipe] at hdl; omega
                  constructor
                  · rw [evalRowH.eq_def, evalRowH.eq_def]
                    simp only [ha_n, hp_n, hj, hdl_lt, hdce_ok, ↓reduceIte, hgetj]; exact hrc
                  · intro col
                    rw [evalRowH.eq_def, evalRowH.eq_def]
                    simp only [ha_n, hp_n, hj, hdl_lt, hdce_ok, ↓reduceIte, hgetj]; exact hrcol col
                have hfr_le : firstRow ≤ nr + ns := by dsimp only [firstRow]; split <;> omega
                have hfr_lt : nr + ns > 0 → firstRow < nr + ns := by
                  intro hpos; dsimp only [firstRow]; split <;> omega
                have hfr_nr : firstRow = 0 ∨ firstRow = nr := by dsimp only [firstRow]; split; exact Or.inl rfl; exact Or.inr rfl
                have hconst_all := checkQColRows_all_nz s dictStart ql qend nr 1 0 firstRow (nr + ns)
                  hfr_le hfr_lt hfr_nr hconst1 (fun j hj => (decode254_elim (hstarts_eval j hj).1).1)
                have hcol_all : ∀ col, (∃ (j : Nat) (hj : j < nr), (starts[j]'(by omega)).coeff.getD col 0 ≠ 0) →
                    (∀ j, j < nr + ns → ¬ (evalRowH s dictStart ql qend nr 0 col j 1 = 0 ∧
                                           evalRowH s dictStart ql qend nr 0 col j 0 = 0)) ∧
                    evalRowH s dictStart ql qend nr 0 col (nr + ns - 1) 1 = B126 ∧
                    evalRowH s dictStart ql qend nr 0 col (nr + ns - 1) 0 = 0 := by
                  intro col ⟨j, hj, hnz⟩
                  have hgetj := hget_s j hj; simp only [Nat.zero_add] at hgetj
                  rw [hgetj] at hnz
                  have hcc := checkQAllCols_covers s dictStart ql qend (a + 1) pipe nr firstRow (nr + ns)
                    hcd hids 0 hok j hj (Nat.zero_le _) col hnz
                  have hall := checkQColRows_all_nz s dictStart ql qend nr 0 col firstRow (nr + ns)
                    hfr_le hfr_lt hfr_nr hcc (fun j' hj' => (decode254_elim ((hstarts_eval j' hj').2 col)).1)
                  exact ⟨hall.1, (hall.2 (by omega)).2 (by decide)⟩
                obtain ⟨steps, hsteps, hver⟩ := verify_from_evalRowH s dictStart ql qend nr ns
                  hql_ok hpipe_ok (by omega) starts hlen_s hstarts_eval
                  hconst_all.1 ((hconst_all.2 (by omega)).1 rfl).2 hcol_all
                refine ⟨starts, steps, ?_, ?_⟩
                · rw [hstarts, hsteps]
                · simp [Ode.Arithmetic.refutes, hall_given, hver]

/-! ## Independent multi-section stream decoder & top-level soundness theorem -/

def parseStreamLoop (s : List Nat) (p : Nat) (dict given : List Row)
    (acc : List (List Row × List Row × List Step)) :
    Option (List (List Row × List Row × List Step)) :=
  if p ≥ s.length then if acc.isEmpty then none else some acc.reverse
  else
    let ce := lineCend s p
    let nx := lineNext s p
    if nx ≤ p ∨ nx > s.length ∨ ce < p ∨ ce > s.length then none
    else if lineAsciiOk s p ce = 0 then none
    else
      let a := skipSp s p ce
      if a ≥ ce then parseStreamLoop s nx dict given acc
      else if a < p then none
      else if isSepLine s p ce = 1 then parseStreamLoop s nx [] [] acc
      else if a + 1 ≥ ce ∨ byteAt s (a + 1) ≠ 32 then none
      else if byteAt s a = 100 then
        if dict.length ≥ 1024 then none
        else match parseSparseRow s p ce 100 with
          | none => none
          | some r => parseStreamLoop s nx (dict ++ [r]) given acc
      else if byteAt s a = 103 then
        match parseSparseRow s p ce 103 with
        | none => none
        | some r => parseStreamLoop s nx dict (given ++ [r]) acc
      else if byteAt s a = 113 then
        match parseQLine s p ce dict with
        | none => none
        | some (starts, steps) => parseStreamLoop s nx dict [] ((given, starts, steps) :: acc)
      else none
termination_by s.length - p

/-- Independent sparse Report-269 stream parser producing `(given, starts, steps)` groups. -/
def parseArith256Stream (s : List Nat) : Option (List (List Row × List Row × List Step)) :=
  parseStreamLoop s 0 [] [] []

private theorem streamLoop_sound (s : List Nat) (p dictStart gStart seenQ : Nat)
    (dict given : List Row) (acc : List (List Row × List Row × List Step))
    (hd : DictValid s dictStart p dict)
    (hg : GivenValid s gStart p given)
    (hseen : seenQ = 1 ↔ acc ≠ [])
    (hacc : ∀ grp ∈ acc, Ode.Arithmetic.refutes grp.1 grp.2.1 grp.2.2 = true)
    (hok : streamLoop s p dictStart gStart dict.length seenQ = 1) :
    ∃ groups, parseStreamLoop s p dict given acc = some groups ∧ groups ≠ [] ∧
      ∀ grp ∈ groups, Ode.Arithmetic.refutes grp.1 grp.2.1 grp.2.2 = true := by
  rw [streamLoop.eq_def] at hok
  rw [parseStreamLoop.eq_def]
  by_cases hp : p ≥ s.length
  · simp only [hp, ↓reduceIte] at hok ⊢
    by_cases hs1 : seenQ = 1
    · have hne : acc ≠ [] := hseen.mp hs1
      have hne_b : acc.isEmpty = false := by cases acc with | nil => exact absurd rfl hne | cons _ _ => rfl
      simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
      refine ⟨acc.reverse, rfl, by intro h; exact hne (List.reverse_eq_nil_iff.mp h), ?_⟩
      intro grp hmem; exact hacc grp (List.mem_reverse.mp hmem)
    · simp only [hs1, ↓reduceIte] at hok; contradiction
  · simp only [hp, ↓reduceIte] at hok ⊢
    let ce := lineCend s p; let nx := lineNext s p
    by_cases hln : nx ≤ p ∨ nx > s.length ∨ ce < p ∨ ce > s.length
    · dsimp only [ce, nx] at hln; simp only [hln, ↓reduceIte] at hok; contradiction
    · dsimp only [ce, nx] at hln; simp only [hln, ↓reduceIte] at hok ⊢
      by_cases hasc : lineAsciiOk s p ce = 0
      · dsimp only [ce] at hasc; simp only [hasc, ↓reduceIte] at hok; contradiction
      · dsimp only [ce] at hasc; simp only [hasc, ↓reduceIte] at hok ⊢
        let a := skipSp s p ce
        have hlt_p : p < s.length := by omega
        have hnx_gt : p < lineNext s p := by omega
        have hce_ok : p ≤ lineCend s p ∧ lineCend s p ≤ s.length := by omega
        have hnxl : lineNext s p ≤ s.length := by omega
        by_cases hblank : a ≥ ce
        · dsimp only [a, ce] at hblank; simp only [hblank, ↓reduceIte] at hok ⊢
          exact streamLoop_sound s nx dictStart gStart seenQ dict given acc
            (dictValid_snoc_other hd hlt_p hnx_gt hce_ok hnxl (by omega))
            (givenValid_snoc_other hg hlt_p hnx_gt hce_ok hnxl (by omega))
            hseen hacc hok
        · dsimp only [a, ce] at hblank; simp only [hblank, ↓reduceIte] at hok ⊢
          by_cases halt : a < p
          · dsimp only [a, ce] at halt; simp only [halt, ↓reduceIte] at hok; contradiction
          · dsimp only [a, ce] at halt; simp only [halt, ↓reduceIte] at hok ⊢
            by_cases hsep : isSepLine s p ce = 1
            · dsimp only [ce] at hsep; simp only [hsep, ↓reduceIte] at hok ⊢
              exact streamLoop_sound s nx nx nx seenQ [] [] acc
                (dictValid_empty s nx) (givenValid_empty s nx) hseen hacc hok
            · dsimp only [ce] at hsep; simp only [hsep, ↓reduceIte] at hok ⊢
              by_cases hsp : a + 1 ≥ ce ∨ byteAt s (a + 1) ≠ 32
              · dsimp only [a, ce] at hsp; simp only [hsp, ↓reduceIte] at hok; contradiction
              · dsimp only [a, ce] at hsp; simp only [hsp, ↓reduceIte] at hok ⊢
                by_cases hisd : byteAt s a = 100
                · dsimp only [a, ce] at hisd; simp only [hisd, ↓reduceIte] at hok ⊢
                  by_cases hmax : dict.length ≥ 1024
                  · simp only [hmax, ↓reduceIte] at hok; contradiction
                  · simp only [hmax, ↓reduceIte] at hok ⊢
                    by_cases hro : sparseRowOk s p ce 100 = 0
                    · dsimp only [ce] at hro; simp only [hro, ↓reduceIte] at hok; contradiction
                    · dsimp only [ce] at hro; simp only [hro, ↓reduceIte] at hok
                      have hro1 : sparseRowOk s p ce 100 = 1 := by
                        rcases sparseRowOk_bin s p ce 100 with h0 | h1'
                        · exact absurd h0 hro
                        · exact h1'
                      obtain ⟨r, _, hr, _, _, _, _⟩ := sparseRowOk_parse hro1
                      rw [hr]
                      have hd' := dictValid_snoc_d hd hlt_p hnx_gt hce_ok hnxl
                        ⟨by omega, by omega, hisd, by omega, by omega⟩ hro1 hr
                      have hg' := givenValid_snoc_other hg hlt_p hnx_gt hce_ok hnxl (by omega)
                      have hlen' : (dict ++ [r]).length = dict.length + 1 := by simp
                      rw [← hlen'] at hok
                      exact streamLoop_sound s nx dictStart gStart seenQ (dict ++ [r]) given acc hd' hg' hseen hacc hok
                · dsimp only [a, ce] at hisd; simp only [hisd, ↓reduceIte] at hok ⊢
                  by_cases hisg : byteAt s a = 103
                  · dsimp only [a, ce] at hisg; simp only [hisg, ↓reduceIte] at hok ⊢
                    by_cases hro : sparseRowOk s p ce 103 = 0
                    · dsimp only [ce] at hro; simp only [hro, ↓reduceIte] at hok; contradiction
                    · dsimp only [ce] at hro; simp only [hro, ↓reduceIte] at hok
                      have hro1 : sparseRowOk s p ce 103 = 1 := by
                        rcases sparseRowOk_bin s p ce 103 with h0 | h1'
                        · exact absurd h0 hro
                        · exact h1'
                      obtain ⟨r, _, hr, _, _, _, _⟩ := sparseRowOk_parse hro1
                      rw [hr]
                      have hd' := dictValid_snoc_other hd hlt_p hnx_gt hce_ok hnxl (by omega)
                      have hg' := givenValid_snoc_g hg hlt_p hnx_gt hce_ok hnxl
                        ⟨by omega, by omega, hisg, by omega, by omega⟩ hr
                      exact streamLoop_sound s nx dictStart gStart seenQ dict (given ++ [r]) acc hd' hg' hseen hacc hok
                  · dsimp only [a, ce] at hisg; simp only [hisg, ↓reduceIte] at hok ⊢
                    by_cases hisq : byteAt s a = 113
                    · dsimp only [a, ce] at hisq; simp only [hisq, ↓reduceIte] at hok ⊢
                      by_cases hq0 : checkQLine s dictStart gStart p ce dict.length = 0
                      · dsimp only [ce] at hq0; simp only [hq0, ↓reduceIte] at hok; contradiction
                      · dsimp only [ce] at hq0; simp only [hq0, ↓reduceIte] at hok
                        have hq1 : checkQLine s dictStart gStart p ce dict.length = 1 := by
                          rcases checkQLine_bin s dictStart gStart p ce dict.length with h0 | h1'
                          · exact absurd h0 hq0
                          · exact h1'
                        obtain ⟨starts, steps, hql_p, href⟩ := checkQLine_sound hce_ok.2 hd.2 hg.2 hq1
                        rw [hql_p]
                        have hd' := dictValid_snoc_other hd hlt_p hnx_gt hce_ok hnxl (by omega)
                        have hg' := givenValid_empty s nx
                        have hacc' : ∀ grp ∈ ((given, starts, steps) :: acc),
                            Ode.Arithmetic.refutes grp.1 grp.2.1 grp.2.2 = true := by
                          intro grp hmem
                          cases hmem with
                          | head => exact href
                          | tail _ hm => exact hacc grp hm
                        exact streamLoop_sound s nx dictStart nx 1 dict [] ((given, starts, steps) :: acc)
                          hd' hg' (by simp) hacc' hok
                    · dsimp only [a, ce] at hisq; simp only [hisq, ↓reduceIte] at hok; contradiction
termination_by s.length - p
decreasing_by all_goals (dsimp only [nx] at *; omega)

/-- Top-level mathematical soundness theorem for the 254-bit sparse stream verifier:
    if `streamOk s = 1`, then `s` decodes under `parseArith256Stream` to a non-empty list
    of `(given, starts, steps)` groups every one of which passes `Ode.Arithmetic.refutes`
    and therefore has no satisfying integer assignment (`Ode.Arithmetic.refutes_sound`). -/
theorem streamOk_sound (s : List Nat) (h : streamOk s = 1) :
    ∃ groups, parseArith256Stream s = some groups ∧ groups ≠ [] ∧
      ∀ grp ∈ groups,
        Ode.Arithmetic.refutes grp.1 grp.2.1 grp.2.2 = true ∧
        ∀ v : Nat → Int, ¬ ∀ r ∈ grp.1, r.holds v := by
  obtain ⟨groups, hp, hne, hall⟩ :=
    streamLoop_sound s 0 0 0 0 [] [] []
      (dictValid_empty s 0) (givenValid_empty s 0) (by simp) (fun _ hm => nomatch hm) h
  exact ⟨groups, hp, hne, fun grp hm => ⟨hall grp hm, Ode.Arithmetic.refutes_sound _ _ _ (hall grp hm)⟩⟩

end Arith256Model
