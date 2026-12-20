import Arith256Bridge1

/-!
# Canonical Contract-Equation Bridge, Part 2 (`f29 .. f36`)

Proves `call_*` theorems for all 20 canonical 254-bit biased signed arithmetic
definitions (`f29, f32, f31, f30, f28, f34, f35, f33, f40, f39, f42, f41, f44,
f43, f38, f45, f37, f46, f47, f36`) in `carol_arith256_verify.acc`.
-/

namespace Arith256Bridge
open Ode Arith256Eval Arith256Defs Arith256Spec Arith256Math

private theorem ext_8n {F : Oracle} (hF : OracleOk expectedDefs F) (nm : String)
    (g : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (P : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop)
    [∀ a b c d e f x y, Decidable (P a b c d e f x y)]
    (hc : ∀ (a b c d e f x y : Nat), P a b c d e f x y → ∀ env args,
      Values expectedDefs env args [.int a, .int b, .int c, .int d, .int e, .int f, .int x, .int y] →
      Value expectedDefs env (.call nm args) (.int (g a b c d e f x y))) :
    OracleOk expectedDefs (ext F nm fun
      | [v0, v1, v2, v3, v4, v5, v6, v7] =>
        onNat v0 fun a => onNat v1 fun b => onNat v2 fun c => onNat v3 fun d =>
        onNat v4 fun e => onNat v5 fun f => onNat v6 fun x => onNat v7 fun y =>
          if P a b c d e f x y then some (.int (g a b c d e f x y)) else none
      | _ => none) := by
  refine ext_ok hF ?_
  intro vs val h env args hargs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7] =>
    obtain ⟨a, rfl, h1⟩ := onNat_elim h; obtain ⟨b, rfl, h2⟩ := onNat_elim h1
    obtain ⟨c, rfl, h3⟩ := onNat_elim h2; obtain ⟨d, rfl, h4⟩ := onNat_elim h3
    obtain ⟨e, rfl, h5⟩ := onNat_elim h4; obtain ⟨f, rfl, h6⟩ := onNat_elim h5
    obtain ⟨x, rfl, h7⟩ := onNat_elim h6; obtain ⟨y, rfl, h8⟩ := onNat_elim h7
    split at h8
    · rename_i hp; injection h8 with hv; subst hv; exact hc a b c d e f x y hp env args hargs
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    contradiction

private theorem ext_10n {F : Oracle} (hF : OracleOk expectedDefs F) (nm : String)
    (g : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (P : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop)
    [∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, Decidable (P a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)]
    (hc : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat), P a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 → ∀ env args,
      Values expectedDefs env args [.int a0, .int a1, .int a2, .int a3, .int a4, .int a5, .int a6, .int a7, .int a8, .int a9] →
      Value expectedDefs env (.call nm args) (.int (g a0 a1 a2 a3 a4 a5 a6 a7 a8 a9))) :
    OracleOk expectedDefs (ext F nm fun
      | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] =>
        onNat v0 fun a0 => onNat v1 fun a1 => onNat v2 fun a2 => onNat v3 fun a3 =>
        onNat v4 fun a4 => onNat v5 fun a5 => onNat v6 fun a6 => onNat v7 fun a7 =>
        onNat v8 fun a8 => onNat v9 fun a9 =>
          if P a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 then some (.int (g a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else none
      | _ => none) := by
  refine ext_ok hF ?_
  intro vs val h env args hargs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] =>
    obtain ⟨a0, rfl, h1⟩ := onNat_elim h; obtain ⟨a1, rfl, h2⟩ := onNat_elim h1
    obtain ⟨a2, rfl, h3⟩ := onNat_elim h2; obtain ⟨a3, rfl, h4⟩ := onNat_elim h3
    obtain ⟨a4, rfl, h5⟩ := onNat_elim h4; obtain ⟨a5, rfl, h6⟩ := onNat_elim h5
    obtain ⟨a6, rfl, h7⟩ := onNat_elim h6; obtain ⟨a7, rfl, h8⟩ := onNat_elim h7
    obtain ⟨a8, rfl, h9⟩ := onNat_elim h8; obtain ⟨a9, rfl, h10⟩ := onNat_elim h9
    split at h10
    · rename_i hp; injection h10 with hv; subst hv; exact hc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hp env args hargs
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    contradiction

/-! ## Low-limb `< P128` invariants for `mul254Half` and `div254Half` -/

theorem mul254Half_lo_lt (rem : Nat) :
    ∀ (ah al bh bl acch accl : Nat), al < P128 → accl < P128 →
      mul254Half ah al bh bl acch accl rem 0 < P128 := by
  induction rem with
  | zero => intro _ _ _ _ _ accl _ haccl; rw [mul254Half.eq_def]; simpa using haccl
  | succ k ih =>
    intro ah al bh bl acch accl hal haccl
    rw [mul254Half.eq_def]; dsimp only
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h4 : accl % P127 * 2 < P128 := by
      have hmod := Nat.mod_lt accl hP127_pos
      rw [hP128_eq]; omega
    split
    · exact hP128_pos
    · split
      · by_cases h5 : accl % P127 * 2 + al ≥ P128
        · simp only [h5, ↓reduceIte]
          split
          · exact hP128_pos
          · exact ih _ _ _ _ _ _ hal (by omega)
        · simp only [h5, ↓reduceIte]
          split
          · exact hP128_pos
          · exact ih _ _ _ _ _ _ hal (by omega)
      · exact ih _ _ _ _ _ _ hal h4

theorem mul254H_lo_lt {ah al bh bl : Nat} (hal : al < P128) (hbl : bl < P128) :
    mul254H ah al bh bl 0 < P128 := by
  unfold mul254H
  split
  · exact hP128_pos
  · split
    · simpa using hbl
    · split
      · exact hP128_pos
      · exact mul254Half_lo_lt 254 ah al bh bl 0 0 hal hP128_pos

theorem div254Half_ql_lt (rem : Nat) :
    ∀ (xh xl dh dl qh ql rh rl : Nat), ql < P128 →
      div254Half xh xl dh dl qh ql rh rl rem 2 < P128 := by
  induction rem with
  | zero => intro _ _ _ _ _ ql _ _ hql; rw [div254Half.eq_def]; simpa using hql
  | succ k ih =>
    intro xh xl dh dl qh ql rh rl hql
    rw [div254Half.eq_def]; dsimp only
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    apply ih
    have hqb : divStepQb rh rl (xh / B125) dh dl ≤ 1 := by
      unfold divStepQb dstepQb; split <;> omega
    have hmod := Nat.mod_lt ql hP127_pos
    rw [hP128_eq]; omega

/-! ## Biased encoding & multiplication (`f29, f32, f31, f30, f28`) -/

theorem call_f29 (neg mh ml h : Nat) (hml : ml ≤ P128) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [.int neg, .int mh, .int ml, .int h]) :
    Value expectedDefs env (.call "f29" args) (.int (biasS254H neg mh ml h)) := by
  refine stepCall d_f29 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f29, List.zip, argsOf]; unfold biasS254H
  have hbm : B126m1 + 1 = B126 := hB126m1_eq
  eb

theorem call_f32 (ah al bh bl acch accl rem h : Nat) :
    ∀ env args,
      Values expectedDefs env args [.int ah, .int al, .int bh, .int bl, .int acch, .int accl, .int rem, .int h] →
      Value expectedDefs env (.call "f32" args) (.int (mul254Half ah al bh bl acch accl rem h)) := by
  induction rem generalizing bh bl acch accl with
  | zero =>
    intro env args hargs
    refine stepCall d_f32 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f32, List.zip, argsOf]; rw [mul254Half.eq_def]
    apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro h0; exfalso; exact h0 rfl
  | succ k ih =>
    intro env args hargs
    let F := ext_8n (emptyOracle_ok expectedDefs) "f32" mul254Half
      (fun a0 a1 _ _ _ _ r' h' => a0 = ah ∧ a1 = al ∧ r' = k ∧ h' = h)
      (fun a0 a1 b0 b1 c0 c1 r' h' hp => by
        rcases hp with ⟨rfl, rfl, rfl, rfl⟩; exact ih b0 b1 c0 c1)
    refine stepCall d_f32 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f32, List.zip, argsOf]; rw [mul254Half.eq_def]; dsimp only
    apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro _
    apply eb_let; (focus eb)
    apply eb_let; (focus eb)
    apply eb_let; (focus eb)
    apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro _
    apply eb_let; (focus eb)
    apply eb_let; (focus eb)
    apply eb_ite_nat'; (focus eb)
    · intro _
      apply eb_let (v := .int ((if accl % P127 * 2 + al ≥ P128 then 1 else 0 : Nat) : Int)); (focus eb)
      apply eb_let (v := .int ((if accl % P127 * 2 + al ≥ P128 then accl % P127 * 2 + al - P128 else accl % P127 * 2 + al : Nat) : Int)); (focus eb)
      eb
    · intro _; eb

theorem call_f31 (ah al bh bl h : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [.int ah, .int al, .int bh, .int bl, .int h]) :
    Value expectedDefs env (.call "f31" args) (.int (mul254H ah al bh bl h)) := by
  let F := ext_8n (emptyOracle_ok expectedDefs) "f32" mul254Half (fun _ _ _ _ _ _ _ _ => True)
    (fun a0 a1 b0 b1 c0 c1 r' h' _ => call_f32 a0 a1 b0 b1 c0 c1 r' h')
  refine stepCall d_f31 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f31, List.zip, argsOf]; unfold mul254H; eb

theorem call_f30 (ah al mh ml h : Nat) (hal : al < P128) (hml : ml < P128)
    (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [.int ah, .int al, .int mh, .int ml, .int h]) :
    Value expectedDefs env (.call "f30" args) (.int (s254MulNegH ah al mh ml h)) := by
  let F1 := ext_5n (emptyOracle_ok expectedDefs) "f31" mul254H (fun _ _ _ _ _ => True)
    (fun a0 a1 b0 b1 h' _ => call_f31 a0 a1 b0 b1 h')
  let F := ext_4n F1 "f29" biasS254H (fun _ _ l' _ => l' ≤ P128)
    (fun n' mh' ml' h' hl => call_f29 n' mh' ml' h' hl)
  refine stepCall d_f30 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f30, List.zip, argsOf]; unfold s254MulNegH; dsimp only
  have hlo : mul254H ah al mh ml 0 ≤ P128 := Nat.le_of_lt (mul254H_lo_lt hal hml)
  eb

theorem call_f28 (ah al xh xl h : Nat) (hal : al < P128) (hxl : xl < P128)
    (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [.int ah, .int al, .int xh, .int xl, .int h]) :
    Value expectedDefs env (.call "f28" args) (.int (s254MulH ah al xh xl h)) := by
  let F1 := ext_5n (emptyOracle_ok expectedDefs) "f31" mul254H (fun _ _ _ _ _ => True)
    (fun a0 a1 b0 b1 h' _ => call_f31 a0 a1 b0 b1 h')
  let F2 := ext_4n F1 "f29" biasS254H (fun _ _ l' _ => l' ≤ P128)
    (fun n' mh' ml' h' hl => call_f29 n' mh' ml' h' hl)
  let F := ext_5n F2 "f30" s254MulNegH (fun _ a1 _ m1 _ => a1 < P128 ∧ m1 < P128)
    (fun a0 a1 m0 m1 h' hp => call_f30 a0 a1 m0 m1 h' hp.1 hp.2)
  refine stepCall d_f28 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f28, List.zip, argsOf]; unfold s254MulH; dsimp only
  have hlo_pos : mul254H ah al (xh - B126) xl 0 ≤ P128 := Nat.le_of_lt (mul254H_lo_lt hal hxl)
  apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro hok
  apply eb_ite_nat'; (focus eb)
  · intro hge
    apply eb_let
    · dsimp only [c, argsOf]; apply eb_call (by decide)
      · exact eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_sub (eb_name rfl) eb_num_B126 hge) (eb_cons (eb_name rfl) (eb_cons eb_num_1 eb_nil))))
      · simp only [ext, onNat_eq, eq_self, String.reduceEq, ↓reduceIte]; rfl
    apply eb_let
    · dsimp only [c, argsOf]; apply eb_call (by decide)
      · exact eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_sub (eb_name rfl) eb_num_B126 hge) (eb_cons (eb_name rfl) (eb_cons eb_num_0 eb_nil))))
      · simp only [ext, onNat_eq, eq_self, String.reduceEq, ↓reduceIte]; rfl
    dsimp only [c, argsOf]; apply eb_call (by decide)
    · exact eb_cons eb_num_0 (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) eb_nil)))
    · simp only [ext, onNat_eq, eq_self, String.reduceEq, ↓reduceIte]
      rw [ite_eq_left_iff.mpr fun h => absurd hlo_pos h]
  · intro hlt
    have hxh_lt : xh < B126 := Nat.lt_of_not_ge hlt
    have hbl_lt : biasS254H 1 xh xl 0 < P128 := (biasS254_bounds hxh_lt hxl).2
    have hxl_le : xl ≤ P128 := Nat.le_of_lt hxl
    apply eb_let
    · dsimp only [c, argsOf]; apply eb_call (by decide)
      · exact eb_cons eb_num_1 (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons eb_num_1 eb_nil)))
      · simp only [ext, onNat_eq, eq_self, String.reduceEq, ↓reduceIte]
        rw [ite_eq_left_iff.mpr fun h => absurd hxl_le h]
    apply eb_let
    · dsimp only [c, argsOf]; apply eb_call (by decide)
      · exact eb_cons eb_num_1 (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons eb_num_0 eb_nil)))
      · simp only [ext, onNat_eq, eq_self, String.reduceEq, ↓reduceIte]
        rw [ite_eq_left_iff.mpr fun h => absurd hxl_le h]
    dsimp only [c, argsOf]; apply eb_call (by decide)
    · exact eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) (eb_cons (eb_name rfl) eb_nil))))
    · simp only [ext, onNat_eq, eq_self, ↓reduceIte]
      rw [ite_eq_left_iff.mpr fun h => absurd ⟨hal, hbl_lt⟩ h]

/-! ## Addition (`f34, f35, f33`) -/

theorem call_f34 (sh sl h : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [.int sh, .int sl, .int h]) :
    Value expectedDefs env (.call "f34" args) (.int (s254AddChkH sh sl h)) := by
  refine stepCall d_f34 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f34, List.zip, argsOf]; unfold s254AddChkH
  apply eb_ite_nat'; (focus (apply eb_lt; (focus (apply eb_name; rfl)); exact eb_num_B126))
  · intro _; exact eb_num_0
  intro hge
  have hle : B126 ≤ sh := Nat.le_of_not_lt hge
  apply eb_ite_nat'
  · apply eb_and; (focus (apply eb_eq; (focus (apply eb_name; rfl)); exact eb_num_B126))
    intro _; apply eb_eq; (focus (apply eb_name; rfl)); exact eb_num_0
  · intro _; exact eb_num_0
  intro _
  apply eb_ite_nat'; (focus (apply eb_ge; (focus (apply eb_name; rfl)); exact eb_num B3x126))
  · intro _; exact eb_num_0
  intro _
  apply eb_ite_nat'; (focus (apply eb_eq; (focus (apply eb_name; rfl)); exact eb_num_1))
  · intro _; exact eb_sub (eb_name rfl) eb_num_B126 hle
  · intro _; exact eb_name rfl

theorem call_f35 (h l : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [.int h, .int l]) :
    Value expectedDefs env (.call "f35" args) (.int (isZero256 h l)) := by
  refine stepCall d_f35 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f35, List.zip, argsOf]; unfold isZero256; eb

theorem call_f33 (xh xl yh yl h : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [.int xh, .int xl, .int yh, .int yl, .int h]) :
    Value expectedDefs env (.call "f33" args) (.int (s254AddH xh xl yh yl h)) := by
  let F1 := ext_2n (emptyOracle_ok expectedDefs) "f35" isZero256 (fun a b => call_f35 a b)
  let F := ext_3n F1 "f34" s254AddChkH (fun _ _ _ => True) (fun a b c _ => call_f34 a b c)
  refine stepCall d_f33 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f33, List.zip, argsOf]; unfold s254AddH; dsimp only; eb

/-! ## Restoring division (`f40, f39, f42, f41, f44, f43, f38, f45, f37, f46, f47, f36`) -/

theorem call_f40 (nrh nrl dh dl : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [.int nrh, .int nrl, .int dh, .int dl]) :
    Value expectedDefs env (.call "f40" args) (.int (dstepQb nrh nrl dh dl)) := by
  refine stepCall d_f40 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f40, List.zip, argsOf]; unfold dstepQb; eb

theorem call_f39 (rh rl bit dh dl : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [.int rh, .int rl, .int bit, .int dh, .int dl]) :
    Value expectedDefs env (.call "f39" args) (.int (divStepQb rh rl bit dh dl)) := by
  let F := ext_4n (emptyOracle_ok expectedDefs) "f40" dstepQb (fun _ _ _ _ => True)
    (fun a b c d _ => call_f40 a b c d)
  refine stepCall d_f39 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f39, List.zip, argsOf]; unfold divStepQb; eb

theorem call_f42 (nrh nrl dh dl : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [.int nrh, .int nrl, .int dh, .int dl]) :
    Value expectedDefs env (.call "f42" args) (.int (dstepRh nrh nrl dh dl)) := by
  refine stepCall d_f42 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f42, List.zip, argsOf]; unfold dstepRh; dsimp only
  apply eb_ite_nat'; (focus eb)
  · intro hge
    apply eb_let (v := .int ((if nrl ≥ dl then 0 else 1 : Nat) : Int)); (focus eb)
    have hbp := hB126_pos
    apply eb_mod
    · apply eb_sub
      · apply eb_sub; (focus eb); (focus eb); omega
      · eb
      · split <;> omega
    · eb
    · omega
  · intro _; eb

theorem call_f41 (rh rl bit dh dl : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [.int rh, .int rl, .int bit, .int dh, .int dl]) :
    Value expectedDefs env (.call "f41" args) (.int (divStepRh rh rl bit dh dl)) := by
  let F := ext_4n (emptyOracle_ok expectedDefs) "f42" dstepRh (fun _ _ _ _ => True)
    (fun a b c d _ => call_f42 a b c d)
  refine stepCall d_f41 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f41, List.zip, argsOf]; unfold divStepRh; eb

theorem call_f44 (nrh nrl dh dl : Nat) (hdl : dl ≤ P128) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [.int nrh, .int nrl, .int dh, .int dl]) :
    Value expectedDefs env (.call "f44" args) (.int (dstepRl nrh nrl dh dl)) := by
  refine stepCall d_f44 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f44, List.zip, argsOf]; unfold dstepRl; eb

theorem call_f43 (rh rl bit dh dl : Nat) (hdl : dl ≤ P128) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [.int rh, .int rl, .int bit, .int dh, .int dl]) :
    Value expectedDefs env (.call "f43" args) (.int (divStepRl rh rl bit dh dl)) := by
  let F := ext_4n (emptyOracle_ok expectedDefs) "f44" dstepRl (fun _ _ _ l' => l' ≤ P128)
    (fun a b c d hl => call_f44 a b c d hl)
  refine stepCall d_f43 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f43, List.zip, argsOf]; unfold divStepRl; eb

theorem call_f38 (xh xl dh dl qh ql rh rl rem want : Nat) (hdl : dl ≤ P128) :
    ∀ env args,
      Values expectedDefs env args [.int xh, .int xl, .int dh, .int dl, .int qh, .int ql, .int rh, .int rl, .int rem, .int want] →
      Value expectedDefs env (.call "f38" args) (.int (div254Half xh xl dh dl qh ql rh rl rem want)) := by
  induction rem generalizing xh xl qh ql rh rl with
  | zero =>
    intro env args hargs
    refine stepCall d_f38 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f38, List.zip, argsOf]; rw [div254Half.eq_def]
    apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro h0; exfalso; exact h0 rfl
  | succ k ih =>
    intro env args hargs
    let F1 := ext_5n (emptyOracle_ok expectedDefs) "f39" divStepQb (fun _ _ _ _ _ => True)
      (fun a b c d e _ => call_f39 a b c d e)
    let F2 := ext_5n F1 "f41" divStepRh (fun _ _ _ _ _ => True)
      (fun a b c d e _ => call_f41 a b c d e)
    let F3 := ext_5n F2 "f43" divStepRl (fun _ _ _ _ l' => l' ≤ P128)
      (fun a b c d e hl => call_f43 a b c d e hl)
    let F := ext_10n F3 "f38" div254Half
      (fun _ _ d0 d1 _ _ _ _ r' w' => d0 = dh ∧ d1 = dl ∧ r' = k ∧ w' = want)
      (fun x0 x1 d0 d1 q0 q1 r0 r1 r' w' hp => by
        rcases hp with ⟨rfl, rfl, rfl, rfl⟩; exact ih x0 x1 q0 q1 r0 r1)
    refine stepCall d_f38 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f38, List.zip, argsOf]; rw [div254Half.eq_def]; dsimp only
    eb_body

theorem call_f45 (qh ql h : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [.int qh, .int ql, .int h]) :
    Value expectedDefs env (.call "f45" args) (.int (biasNegIncH qh ql h)) := by
  let F := ext_4n (emptyOracle_ok expectedDefs) "f29" biasS254H (fun _ _ l' _ => l' ≤ P128)
    (fun n' mh' ml' h' hl => call_f29 n' mh' ml' h' hl)
  refine stepCall d_f45 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f45, List.zip, argsOf]; unfold biasNegIncH; dsimp only
  have hmod : (ql + 1) % P128 ≤ P128 := Nat.le_of_lt (Nat.mod_lt _ hP128_pos)
  eb_body

theorem call_f37 (mh ml dh dl floorMode h : Nat) (hdl : dl ≤ P128) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [.int mh, .int ml, .int dh, .int dl, .int floorMode, .int h]) :
    Value expectedDefs env (.call "f37" args) (.int (s254DivNegH mh ml dh dl floorMode h)) := by
  let F1 := ext_2n (emptyOracle_ok expectedDefs) "f35" isZero256 (fun a b => call_f35 a b)
  let F2 := ext_10n F1 "f38" div254Half (fun _ _ _ l' _ _ _ _ _ _ => l' ≤ P128)
    (fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hl => call_f38 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hl)
  let F3 := ext_4n F2 "f29" biasS254H (fun _ _ l' _ => l' ≤ P128)
    (fun n' mh' ml' h' hl => call_f29 n' mh' ml' h' hl)
  let F := ext_3n F3 "f45" biasNegIncH (fun _ _ _ => True) (fun a b c _ => call_f45 a b c)
  refine stepCall d_f37 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f37, List.zip, argsOf]; unfold s254DivNegH; dsimp only
  have hql : div254Half mh ml dh dl 0 0 0 0 254 2 ≤ P128 :=
    Nat.le_of_lt (div254Half_ql_lt 254 mh ml dh dl 0 0 0 0 hP128_pos)
  eb_body

theorem call_f46 (mh ml dh dl floorMode h : Nat) (hdl : dl ≤ P128) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [.int mh, .int ml, .int dh, .int dl, .int floorMode, .int h]) :
    Value expectedDefs env (.call "f46" args) (.int (s254DivPosH mh ml dh dl floorMode h)) := by
  let F1 := ext_2n (emptyOracle_ok expectedDefs) "f35" isZero256 (fun a b => call_f35 a b)
  let F := ext_10n F1 "f38" div254Half (fun _ _ _ l' _ _ _ _ _ _ => l' ≤ P128)
    (fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hl => call_f38 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hl)
  refine stepCall d_f46 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f46, List.zip, argsOf]; unfold s254DivPosH; dsimp only; eb_body

theorem call_f47 (h l : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [.int h, .int l]) :
    Value expectedDefs env (.call "f47" args) (.int (isOne256 h l)) := by
  refine stepCall d_f47 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f47, List.zip, argsOf]; unfold isOne256; eb

theorem call_f36 (xh xl dh dl floorMode h : Nat) (hxl : xl < P128) (hdl : dl ≤ P128)
    (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [.int xh, .int xl, .int dh, .int dl, .int floorMode, .int h]) :
    Value expectedDefs env (.call "f36" args) (.int (s254DivH xh xl dh dl floorMode h)) := by
  let F1 := ext_2n (emptyOracle_ok expectedDefs) "f35" isZero256 (fun a b => call_f35 a b)
  let F2 := ext_2n F1 "f47" isOne256 (fun a b => call_f47 a b)
  let F3 := ext_6n F2 "f46" s254DivPosH (fun _ _ _ l' _ _ => l' ≤ P128)
    (fun a b c d e f hl => call_f46 a b c d e f hl)
  let F4 := ext_4n F3 "f29" biasS254H (fun _ _ l' _ => l' ≤ P128)
    (fun a b c d hl => call_f29 a b c d hl)
  let F := ext_6n F4 "f37" s254DivNegH (fun _ _ _ l' _ _ => l' ≤ P128)
    (fun a b c d e f hl => call_f37 a b c d e f hl)
  refine stepCall d_f36 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f36, List.zip, argsOf]; unfold s254DivH; dsimp only; eb_body

end Arith256Bridge
