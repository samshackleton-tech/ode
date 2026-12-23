import Arithmetic
import Arith256Math

/-!
# Soundness of Verifier-Synthesized Dead-Branch Linear Encoding (`PathFarkasModel`)

Proves the mathematical soundness of the pure-Ode `path_farkas` dead-branch
refutation engine (`examples/verifier/core/path_farkas_spec.ode`), directly
anchored to `Arith256Math.decode254` and `Ode.Arithmetic.refutes_sound` on
Lean's standard axioms only (`[propext, Classical.choice, Quot.sound]`):

1. `decode254_diff`: proves the 4-limb biased `s254` encoding in `push_diff_row`
   decodes exactly to `(pos : Int) - neg` for all `pos, neg < 2^33`.
2. `rowOfGe_holds`: proves every `Ode.Arithmetic.Row` synthesized by `push_ge_row`
   (`L - R - strict ≥ 0`, across all six concrete/symbolic/sorted-column cases)
   satisfies `Row.holds v` whenever the concrete valuation `v : Nat → Int`
   satisfies `valOf v ta va - valOf v tb vb - strict ≥ 0`.
3. `rowsOfCmp_holds`: proves every row synthesized by `push_cmp_rows` (`kind ∈
   {1, 3, 4, 5, 6}`, plus empty conjunction for `kind = 2`) holds under `v`
   whenever `cmpHolds kind (valOf v ta va) (valOf v tb vb)` holds.
4. `deadBranch_unsat_of_refutes`: proves that whenever `facts` and `dead` are
   refuted via `Ode.Arithmetic.refutes` (one refutation for `dk ≠ 2`, or two
   independent refutations `L < R` and `L > R` for disjunctive `dk = 2`), no
   integer valuation `v : Nat → Int` satisfies both `facts` and `dead`.
-/

namespace PathFarkasModel
open Ode.Arithmetic Arith256Spec Arith256Math

abbrev M62 : Nat := 4611686018427387904
abbrev M62m1 : Nat := 4611686018427387903
abbrev MAX64 : Nat := 18446744073709551615
abbrev P64 : Nat := 18446744073709551616

theorem hM62_P64 : M62 * P64 = B126 := by decide
theorem hP64_sq : P64 * P64 = P128 := by decide

/-- Combine 4 64-bit limbs `(w3, w2, w1, w0)` into the `(hi, lo)` 128-bit pair used by `decode254`. -/
def limbsHi (w3 w2 : Nat) : Nat := w3 * P64 + w2
def limbsLo (w1 w0 : Nat) : Nat := w1 * P64 + w0

/-- Exact 4-limb biased `s254` decoding of `push_diff_row`: `pos - neg` for `pos, neg < 2^33`. -/
theorem decode254_diff {pos neg : Nat} (hp : pos < 8589934592) (hn : neg < 8589934592) :
    (if pos ≥ neg then
      decode254 (limbsHi M62 0) (limbsLo 0 (pos - neg))
     else
      decode254 (limbsHi M62m1 MAX64) (limbsLo MAX64 ((MAX64 - (neg - pos)) + 1)))
    = some ((pos : Int) - (neg : Int)) := by
  by_cases hge : pos ≥ neg
  · simp only [hge, ↓reduceIte, limbsHi, limbsLo, decode254, u254, P254]
    have hhi : M62 * P64 + 0 = B126 := by decide
    have hlo : 0 * P64 + (pos - neg) < P128 := by
      have : P128 = 340282366920938463463374607431768211456 := rfl
      omega
    have hhi_nz : B126 ≠ 0 := by decide
    have hhi_lt : B126 < P127 := by decide
    simp only [hhi, hhi_nz, false_and, ↓reduceIte, hhi_lt, hlo, and_self, Option.some.injEq]
    omega
  · simp only [hge, ↓reduceIte, limbsHi, limbsLo, decode254, u254, P254]
    have hm_pos : 1 ≤ neg - pos := by omega
    have hm_lt : neg - pos < P64 := by
      have : P64 = 18446744073709551616 := rfl
      omega
    have hhi_lt : M62m1 * P64 + MAX64 < P127 := by decide
    have hhi_nz : M62m1 * P64 + MAX64 ≠ 0 := by decide
    have hlo_lt : MAX64 * P64 + (MAX64 - (neg - pos) + 1) < P128 := by
      have h2 : MAX64 * P64 + MAX64 + 1 = P128 := by decide
      have hm1 : MAX64 - (neg - pos) + 1 ≤ MAX64 := by
        have : MAX64 = 18446744073709551615 := rfl
        omega
      omega
    have hne : ¬ (M62m1 * P64 + MAX64 = 0 ∧ MAX64 * P64 + (MAX64 - (neg - pos) + 1) = 0) := by
      intro h; exact hhi_nz h.1
    simp only [hne, ↓reduceIte, hhi_lt, hlo_lt, and_self, Option.some.injEq]
    have hsum : (M62m1 * P64 + MAX64) * P128 + (MAX64 * P64 + (MAX64 - (neg - pos) + 1)) + (neg - pos)
        = B126 * P128 := by
      have h1 : (M62m1 * P64 + MAX64) + 1 = B126 := by decide
      have h2 : MAX64 * P64 + MAX64 + 1 = P128 := by decide
      have h3 : (MAX64 - (neg - pos) + 1) + (neg - pos) = MAX64 + 1 := by
        have : MAX64 = 18446744073709551615 := rfl
        omega
      calc
        (M62m1 * P64 + MAX64) * P128 + (MAX64 * P64 + (MAX64 - (neg - pos) + 1)) + (neg - pos)
            = (M62m1 * P64 + MAX64) * P128 + (MAX64 * P64 + ((MAX64 - (neg - pos) + 1) + (neg - pos))) := by omega
        _ = (M62m1 * P64 + MAX64) * P128 + (MAX64 * P64 + (MAX64 + 1)) := by rw [h3]
        _ = (M62m1 * P64 + MAX64) * P128 + 1 * P128 := by omega
        _ = ((M62m1 * P64 + MAX64) + 1) * P128 := (Nat.add_mul (M62m1 * P64 + MAX64) 1 P128).symm
        _ = B126 * P128 := by rw [h1]
    omega

theorem decode254_pos1 : decode254 (limbsHi M62 0) (limbsLo 0 1) = some 1 := by
  simpa using decode254_diff (pos := 1) (neg := 0) (by decide) (by decide)

theorem decode254_neg1 : decode254 (limbsHi M62m1 MAX64) (limbsLo MAX64 MAX64) = some (-1) := by
  have h := decode254_diff (pos := 0) (neg := 1) (by decide) (by decide)
  simpa [MAX64] using h

/-! ## Concrete semantics of linear constraints & `Ode.Arithmetic.Row` synthesis -/

/-- Valuation of an operand `(t, x)`: concrete constant (`t = 0`) or variable `v x` (`t = 1`). -/
def valOf (v : Nat → Int) (t x : Nat) : Int :=
  if t = 0 then (x : Int) else v x

/-- Concrete integer semantics of the 6 comparison kinds (`1=eq, 2=ne, 3=lt, 4=le, 5=gt, 6=ge`). -/
def cmpHolds (kind : Nat) (a b : Int) : Prop :=
  match kind with
  | 1 => a = b
  | 2 => a ≠ b
  | 3 => a < b
  | 4 => a ≤ b
  | 5 => a > b
  | 6 => a ≥ b
  | _ => False

/-- Dense coefficient vector with `c` at column `k` and `0` elsewhere. -/
def unitCoeff (k : Nat) (c : Int) : List Int :=
  List.replicate k 0 ++ [c]

theorem dot_replicate_zero (n : Nat) (cs : List Int) (v : Nat → Int) :
    dot (List.replicate n 0 ++ cs) v = dot cs (fun j => v (j + n)) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, dot, Int.zero_mul, Int.zero_add]
    exact ih (fun j => v (j + 1))

theorem dot_unitCoeff (k : Nat) (c : Int) (v : Nat → Int) :
    dot (unitCoeff k c) v = c * v k := by
  unfold unitCoeff
  rw [dot_replicate_zero]
  simp [dot]

theorem dot_sum (xs ys : List Int) (v : Nat → Int) :
    dot (Ode.Arithmetic.sum xs ys) v = dot xs v + dot ys v := by
  induction xs generalizing ys v with
  | nil => simp [Ode.Arithmetic.sum, dot]
  | cons x xs ih =>
    cases ys with
    | nil => simp [Ode.Arithmetic.sum, dot]
    | cons y ys =>
      simp only [Ode.Arithmetic.sum, dot]
      rw [ih ys]
      have : (x + y) * v 0 = x * v 0 + y * v 0 := Int.add_mul x y (v 0)
      omega

/-- Single `Ode.Arithmetic.Row` synthesized by `push_ge_row(ta, va, tb, vb, strict)` (`L - R - strict ≥ 0`). -/
def rowOfGe (ta va tb vb strict : Nat) : Row :=
  if ta = 0 ∧ tb = 0 then
    ⟨[], (va : Int) - (vb : Int) - (strict : Int)⟩
  else if ta = 1 ∧ tb = 0 then
    ⟨unitCoeff va 1, -((vb : Int) + (strict : Int))⟩
  else if ta = 0 ∧ tb = 1 then
    ⟨unitCoeff vb (-1), (va : Int) - (strict : Int)⟩
  else if va = vb then
    ⟨[], -(strict : Int)⟩
  else
    ⟨Ode.Arithmetic.sum (unitCoeff va 1) (unitCoeff vb (-1)), -(strict : Int)⟩

theorem rowOfGe_holds {v : Nat → Int} {ta va tb vb strict : Nat}
    (hta : ta ≤ 1) (htb : tb ≤ 1)
    (hge : valOf v ta va - valOf v tb vb - (strict : Int) ≥ 0) :
    (rowOfGe ta va tb vb strict).holds v := by
  unfold Row.holds rowOfGe
  by_cases h00 : ta = 0 ∧ tb = 0
  · simp only [h00, and_self, ↓reduceIte, dot, Int.zero_add]
    simp only [valOf, h00.1, h00.2, ↓reduceIte] at hge; omega
  · simp only [h00, ↓reduceIte]
    by_cases h10 : ta = 1 ∧ tb = 0
    · simp only [h10, and_self, ↓reduceIte, dot_unitCoeff, Int.one_mul]
      simp only [valOf, h10.1, h10.2, ↓reduceIte] at hge; omega
    · simp only [h10, ↓reduceIte]
      by_cases h01 : ta = 0 ∧ tb = 1
      · simp only [h01, and_self, ↓reduceIte, dot_unitCoeff]
        simp only [valOf, h01.1, h01.2, ↓reduceIte] at hge
        have : (-1 : Int) * v vb = -(v vb) := by omega
        omega
      · simp only [h01, ↓reduceIte]
        have ht11 : ta = 1 ∧ tb = 1 := by omega
        simp only [valOf, ht11.1, ht11.2] at hge
        by_cases heq : va = vb
        · subst heq
          simp only [↓reduceIte, dot, Int.zero_add]; omega
        · simp only [heq, ↓reduceIte, dot_sum, dot_unitCoeff, Int.one_mul]
          have : (-1 : Int) * v vb = -(v vb) := by omega
          omega

/-- List of `Ode.Arithmetic.Row`s synthesized by `push_cmp_rows` (`kind = 2` emits `[]`). -/
def rowsOfCmp (kind ta va tb vb : Nat) : List Row :=
  match kind with
  | 1 => [rowOfGe ta va tb vb 0, rowOfGe tb vb ta va 0]
  | 3 => [rowOfGe tb vb ta va 1]
  | 4 => [rowOfGe tb vb ta va 0]
  | 5 => [rowOfGe ta va tb vb 1]
  | 6 => [rowOfGe ta va tb vb 0]
  | 2 => []
  | _ => []

theorem rowsOfCmp_holds {v : Nat → Int} {kind ta va tb vb : Nat}
    (hta : ta ≤ 1) (htb : tb ≤ 1)
    (hc : cmpHolds kind (valOf v ta va) (valOf v tb vb)) :
    ∀ r ∈ rowsOfCmp kind ta va tb vb, r.holds v := by
  intro r hr
  match kind with
  | 1 =>
    simp only [cmpHolds] at hc
    simp only [rowsOfCmp, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact rowOfGe_holds hta htb (by omega)
    · exact rowOfGe_holds htb hta (by omega)
  | 2 => simp [rowsOfCmp] at hr
  | 3 =>
    simp only [cmpHolds] at hc
    simp only [rowsOfCmp, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; exact rowOfGe_holds htb hta (by omega)
  | 4 =>
    simp only [cmpHolds] at hc
    simp only [rowsOfCmp, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; exact rowOfGe_holds htb hta (by omega)
  | 5 =>
    simp only [cmpHolds] at hc
    simp only [rowsOfCmp, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; exact rowOfGe_holds hta htb (by omega)
  | 6 =>
    simp only [cmpHolds] at hc
    simp only [rowsOfCmp, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; exact rowOfGe_holds hta htb (by omega)
  | 0 => exact False.elim hc
  | n + 7 => exact False.elim hc

/-- A single 5-tuple linear constraint `(kind, ta, va, tb, vb)` with `ta, tb ≤ 1`. -/
structure CmpFact where
  kind : Nat
  ta : Nat
  va : Nat
  tb : Nat
  vb : Nat
  hta : ta ≤ 1
  htb : tb ≤ 1

def CmpFact.holds (v : Nat → Int) (f : CmpFact) : Prop :=
  cmpHolds f.kind (valOf v f.ta f.va) (valOf v f.tb f.vb)

def rowsOfFacts (facts : List CmpFact) : List Row :=
  facts.flatMap fun f => rowsOfCmp f.kind f.ta f.va f.tb f.vb

theorem rowsOfFacts_holds {v : Nat → Int} {facts : List CmpFact}
    (hall : ∀ f ∈ facts, f.holds v) :
    ∀ r ∈ rowsOfFacts facts, r.holds v := by
  intro r hr
  unfold rowsOfFacts at hr
  obtain ⟨f, hf, hrf⟩ := List.mem_flatMap.mp hr
  exact rowsOfCmp_holds f.hta f.htb (hall f hf) r hrf

/-- Top-level mathematical soundness theorem for verifier-synthesized dead-branch refutations
    (`path_farkas`):
    - If `dead.kind ≠ 2` and `Ode.Arithmetic.refutes` succeeds on `rowsOfFacts facts ++ rowsOfCmp dead`,
      no integer valuation `v` can satisfy both `facts` and `dead`.
    - If `dead.kind = 2` (`L ≠ R`) and `Ode.Arithmetic.refutes` succeeds on BOTH the `L < R` branch
      (`kind = 3`) and the `L > R` branch (`kind = 5`), no integer valuation `v` can satisfy both
      `facts` and `dead`. -/
theorem deadBranch_unsat_of_refutes
    (facts : List CmpFact) (dead : CmpFact)
    (href :
      if dead.kind ≠ 2 then
        ∃ starts steps,
          Ode.Arithmetic.refutes
            (rowsOfFacts facts ++ rowsOfCmp dead.kind dead.ta dead.va dead.tb dead.vb)
            starts steps = true
      else
        (∃ s1 t1, Ode.Arithmetic.refutes
            (rowsOfFacts facts ++ rowsOfCmp 3 dead.ta dead.va dead.tb dead.vb) s1 t1 = true) ∧
        (∃ s2 t2, Ode.Arithmetic.refutes
            (rowsOfFacts facts ++ rowsOfCmp 5 dead.ta dead.va dead.tb dead.vb) s2 t2 = true)) :
    ∀ v : Nat → Int, (∀ f ∈ facts, f.holds v) → ¬ dead.holds v := by
  intro v hfacts hdead
  have hbase := rowsOfFacts_holds hfacts
  split at href
  · obtain ⟨starts, steps, hok⟩ := href
    have hunsat := Ode.Arithmetic.refutes_sound _ starts steps hok v
    apply hunsat
    intro r hr
    rcases List.mem_append.mp hr with hf | hd
    · exact hbase r hf
    · exact rowsOfCmp_holds dead.hta dead.htb hdead r hd
  · next hne =>
    have hk2 : dead.kind = 2 := Classical.byContradiction hne
    have hval_ne : valOf v dead.ta dead.va ≠ valOf v dead.tb dead.vb := by
      unfold CmpFact.holds at hdead
      rw [hk2] at hdead
      exact hdead
    rcases Int.lt_or_gt_of_ne hval_ne with hlt | hgt
    · obtain ⟨s1, t1, hok1⟩ := href.1
      apply Ode.Arithmetic.refutes_sound _ s1 t1 hok1 v
      intro r hr
      rcases List.mem_append.mp hr with hf | hd
      · exact hbase r hf
      · exact rowsOfCmp_holds dead.hta dead.htb (kind := 3) hlt r hd
    · obtain ⟨s2, t2, hok2⟩ := href.2
      apply Ode.Arithmetic.refutes_sound _ s2 t2 hok2 v
      intro r hr
      rcases List.mem_append.mp hr with hf | hd
      · exact hbase r hf
      · exact rowsOfCmp_holds dead.hta dead.htb (kind := 5) hgt r hd

/-- Soundness of verified `d`-subset replay (`path_farkas.ode::check_dead_cfg_raw`):
    when every `d`-row in `sub` matches one of the verifier's own synthesized rows
    (`rowsOfFacts facts ++ rowsOfCmp dead`) — as enforced by `row_in_pool` — and
    `Ode.Arithmetic.refutes` succeeds on `sub`, no integer valuation `v` can satisfy
    both `facts` and `dead`. Any author-smuggled `d` row outside the pool is rejected. -/
theorem verifiedDSubset_sound
    (facts : List CmpFact) (dead : CmpFact) (sub : List Row)
    (hmem : ∀ r ∈ sub, r ∈ rowsOfFacts facts ++ rowsOfCmp dead.kind dead.ta dead.va dead.tb dead.vb)
    (starts : List Row) (steps : List Step)
    (href : Ode.Arithmetic.refutes sub starts steps = true) :
    ∀ v : Nat → Int, (∀ f ∈ facts, f.holds v) → ¬ dead.holds v := by
  intro v hfacts hdead
  have hbase := rowsOfFacts_holds hfacts
  apply Ode.Arithmetic.refutes_sound sub starts steps href v
  intro r hr
  rcases List.mem_append.mp (hmem r hr) with hf | hd
  · exact hbase r hf
  · exact rowsOfCmp_holds dead.hta dead.htb hdead r hd

/-- Linear row with up to 3 sparse `(col, coeff)` terms and constant `pos - neg`
    (abstracting `path_farkas_spec.ode::push_lin3_row`). -/
def rowOfLin3 (pos neg : Int) (c0 : Nat) (k0 : Int) (c1 : Nat) (k1 : Int) (c2 : Nat) (k2 : Int) : Row :=
  ⟨Ode.Arithmetic.sum (unitCoeff c0 k0) (Ode.Arithmetic.sum (unitCoeff c1 k1) (unitCoeff c2 k2)), pos - neg⟩

theorem rowOfLin3_holds {v : Nat → Int} {pos neg : Int}
    {c0 c1 c2 : Nat} {k0 k1 k2 : Int}
    (h : k0 * v c0 + k1 * v c1 + k2 * v c2 + (pos - neg) ≥ 0) :
    (rowOfLin3 pos neg c0 k0 c1 k1 c2 k2).holds v := by
  unfold Row.holds rowOfLin3
  dsimp only
  rw [dot_sum, dot_sum, dot_unitCoeff, dot_unitCoeff, dot_unitCoeff]
  omega

/-- Both inequality rows synthesized by `push_aff3_rows` (`kind = 7`: `x_vd == A + B`;
    `kind = 8`: `x_vd == A - B`). -/
def rowsOfAff3 (kind vd ta va tb vb : Nat) : List Row :=
  let ca : Int := if ta = 0 then (va : Int) else 0
  let cb : Int := if tb = 0 then (vb : Int) else 0
  let ka1 : Int := if ta = 1 then -1 else 0
  let ka2 : Int := if ta = 1 then 1 else 0
  if kind = 7 then
    let kb1 : Int := if tb = 1 then -1 else 0
    let kb2 : Int := if tb = 1 then 1 else 0
    [rowOfLin3 0 (ca + cb) vd 1 va ka1 vb kb1,
     rowOfLin3 (ca + cb) 0 vd (-1) va ka2 vb kb2]
  else if kind = 8 then
    let kb1 : Int := if tb = 1 then 1 else 0
    let kb2 : Int := if tb = 1 then -1 else 0
    [rowOfLin3 cb ca vd 1 va ka1 vb kb1,
     rowOfLin3 ca cb vd (-1) va ka2 vb kb2]
  else []

/-- Soundness of 3-term affine SSA equalities (`path_farkas_spec.ode::push_aff3_rows`):
    every row synthesized for `kind = 7` (`x_vd == A + B`) or `kind = 8` (`x_vd == A - B`)
    holds under `v` whenever `v vd` equals `valOf v ta va ± valOf v tb vb`, including when
    columns coincide (`va = vb`, `vd = va`, or `vd = vb`). -/
theorem rowsOfAff3_holds {v : Nat → Int} {kind vd ta va tb vb : Nat}
    (hta : ta ≤ 1) (htb : tb ≤ 1)
    (heq : (kind = 7 ∧ v vd = valOf v ta va + valOf v tb vb) ∨
           (kind = 8 ∧ v vd = valOf v ta va - valOf v tb vb)) :
    ∀ r ∈ rowsOfAff3 kind vd ta va tb vb, r.holds v := by
  intro r hr
  have hvalA : (if ta = 0 then (va : Int) else 0) + (if ta = 1 then 1 else 0) * v va = valOf v ta va := by
    unfold valOf
    cases ta with
    | zero => simp
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; simp
  have hvalB : (if tb = 0 then (vb : Int) else 0) + (if tb = 1 then 1 else 0) * v vb = valOf v tb vb := by
    unfold valOf
    cases tb with
    | zero => simp
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; simp
  have hnegA : (if ta = 1 then (-1 : Int) else 0) * v va = -((if ta = 1 then (1 : Int) else 0) * v va) := by
    split <;> simp
  have hnegB : (if tb = 1 then (-1 : Int) else 0) * v vb = -((if tb = 1 then (1 : Int) else 0) * v vb) := by
    split <;> simp
  rcases heq with ⟨rfl, h7⟩ | ⟨rfl, h8⟩
  · simp only [rowsOfAff3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · apply rowOfLin3_holds; rw [hnegA, hnegB]; omega
    · apply rowOfLin3_holds; omega
  · simp only [rowsOfAff3, show (8 : Nat) ≠ 7 by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · apply rowOfLin3_holds; rw [hnegA]; omega
    · apply rowOfLin3_holds; rw [hnegB]; omega

/-- Vacuous row `0 ≥ 0` written by `path_farkas_spec.ode::zero_row_desc` to neutralize
    out-of-pool `d`-lines in persistent `Core.lean` proof pools while keeping 0-based
    row indices aligned. -/
def vacuousRow : Row := ⟨[], 0⟩

theorem vacuousRow_holds (v : Nat → Int) : vacuousRow.holds v := by
  unfold Row.holds vacuousRow dot
  dsimp only
  omega

/-- Soundness of persistent `d`-pool replay with vacuous overwrite
    (`path_farkas.ode::dq_step` + `zero_row_desc`):
    if every row in `sub` is either in the verifier's synthesized pool `pool` or
    neutralized to `vacuousRow` (`0 ≥ 0`), and `Ode.Arithmetic.refutes` succeeds on `sub`,
    then no integer valuation `v` can satisfy `pool`. -/
theorem vacuousOverwrite_sound
    (pool sub : List Row)
    (hmem : ∀ r ∈ sub, r ∈ pool ∨ r = vacuousRow)
    (starts : List Row) (steps : List Step)
    (href : Ode.Arithmetic.refutes sub starts steps = true) :
    ∀ v : Nat → Int, ¬ (∀ r ∈ pool, r.holds v) := by
  intro v hpool
  apply Ode.Arithmetic.refutes_sound sub starts steps href v
  intro r hr
  rcases hmem r hr with hp | rfl
  · exact hpool r hp
  · exact vacuousRow_holds v

/-- Rows synthesized by `path_farkas_spec.ode::push_cmp2_rows` for a 2-variable affine
    comparison `(x_va ± x_col2) <dk> vb` (`sgn2 = 0` for `+`, `sgn2 = 1` for `-`). -/
def rowsOfCmp2 (dk sgn2 va col2 vb : Nat) : List Row :=
  let kp : Int := if sgn2 = 0 then 1 else -1
  let kn : Int := if sgn2 = 0 then -1 else 1
  match dk with
  | 1 => [rowOfLin3 0 vb va 1 col2 kp 0 0, rowOfLin3 vb 0 va (-1) col2 kn 0 0]
  | 3 => [rowOfLin3 vb 1 va (-1) col2 kn 0 0]
  | 4 => [rowOfLin3 vb 0 va (-1) col2 kn 0 0]
  | 5 => [rowOfLin3 0 (vb + 1) va 1 col2 kp 0 0]
  | 6 => [rowOfLin3 0 vb va 1 col2 kp 0 0]
  | 2 => []
  | _ => []

/-- Soundness of 2-variable affine flag comparison (`path_farkas_spec.ode::push_cmp2_rows`):
    every synthesized row holds under `v` whenever `cmpHolds dk (v va ± v col2) vb` holds,
    including when `va = col2`. -/
theorem rowsOfCmp2_holds {v : Nat → Int} {dk sgn2 va col2 vb : Nat}
    (hsgn : sgn2 ≤ 1)
    (hc : cmpHolds dk (if sgn2 = 0 then v va + v col2 else v va - v col2) (vb : Int)) :
    ∀ r ∈ rowsOfCmp2 dk sgn2 va col2 vb, r.holds v := by
  intro r hr
  have h1 : (1 : Int) * v va + (if sgn2 = 0 then (1 : Int) else -1) * v col2 + 0 * v 0 =
      if sgn2 = 0 then v va + v col2 else v va - v col2 := by
    cases sgn2 with
    | zero => simp
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; simp; omega
  have h2 : (-1 : Int) * v va + (if sgn2 = 0 then (-1 : Int) else 1) * v col2 + 0 * v 0 =
      -(if sgn2 = 0 then v va + v col2 else v va - v col2) := by
    cases sgn2 with
    | zero => simp; omega
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; simp; omega
  match dk with
  | 1 =>
    simp only [cmpHolds] at hc
    simp only [rowsOfCmp2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · apply rowOfLin3_holds; omega
    · apply rowOfLin3_holds; omega
  | 2 => simp [rowsOfCmp2] at hr
  | 3 =>
    simp only [cmpHolds] at hc
    simp only [rowsOfCmp2, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; apply rowOfLin3_holds; omega
  | 4 =>
    simp only [cmpHolds] at hc
    simp only [rowsOfCmp2, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; apply rowOfLin3_holds; omega
  | 5 =>
    simp only [cmpHolds] at hc
    simp only [rowsOfCmp2, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; apply rowOfLin3_holds; omega
  | 6 =>
    simp only [cmpHolds] at hc
    simp only [rowsOfCmp2, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; apply rowOfLin3_holds; omega
  | 0 => exact False.elim hc
  | n + 7 => exact False.elim hc

end PathFarkasModel
