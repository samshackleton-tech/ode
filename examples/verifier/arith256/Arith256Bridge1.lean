import Arith256Defs
import Arith256Spec
import Arith256Math

/-!
# Canonical Contract-Equation Bridge, Part 1 (`f4 .. f27`)

Defines `Shape` / `checkShape` matching all 64 canonical equations of
`carol_arith256_verify.acc` (`expectedDefs`), the structural `eb` tactic over
`Arith256Eval.evalBody`, and `call_*` theorems for `f4 .. f27`.
-/

namespace Arith256Bridge
open Ode Arith256Eval Arith256Defs Arith256Spec Arith256Math

def Shape (ds : List Def) : Prop := ds = expectedDefs

def checkShape (ds : List Def) : Bool := ds == expectedDefs

theorem checkShape_sound {ds : List Def} (h : checkShape ds = true) : Shape ds :=
  beq_iff_eq.mp h

/-! ## Generic `Value.call` and `Oracle` helpers -/

theorem stepCall (d : Def) {f : String} {vs : List Val} {v : Val} {F : Oracle}
    (hF : OracleOk expectedDefs F)
    (hfd : findDef expectedDefs f = some d)
    (hlen : (f == "len") = false)
    (hown : own.contains f = false)
    (hpl : (d.params.length == vs.length) = true)
    (hb : evalBody F (d.params.zip vs) d.body = some v)
    {env args} (hargs : Values expectedDefs env args vs) :
    Value expectedDefs env (.call f args) v :=
  (Value.call hlen hown hfd hpl hargs v).mpr (evalBody_sound hF hb)

theorem ext_1n {F : Oracle} (hF : OracleOk expectedDefs F) (nm : String)
    (g : Nat → Nat)
    (hc : ∀ (a : Nat) env args, Values expectedDefs env args [.int a] →
      Value expectedDefs env (.call nm args) (.int (g a))) :
    OracleOk expectedDefs (ext F nm fun
      | [v0] => onNat v0 fun a => some (.int (g a))
      | _ => none) := by
  refine ext_ok hF ?_
  intro vs val h env args hargs
  match vs with
  | [v0] => obtain ⟨a, rfl, h1⟩ := onNat_elim h; injection h1 with hv; subst hv; exact hc a env args hargs
  | [] | _ :: _ :: _ => contradiction

theorem ext_2n {F : Oracle} (hF : OracleOk expectedDefs F) (nm : String)
    (g : Nat → Nat → Nat)
    (hc : ∀ (a b : Nat) env args, Values expectedDefs env args [.int a, .int b] →
      Value expectedDefs env (.call nm args) (.int (g a b))) :
    OracleOk expectedDefs (ext F nm fun
      | [v0, v1] => onNat v0 fun a => onNat v1 fun b => some (.int (g a b))
      | _ => none) := by
  refine ext_ok hF ?_
  intro vs val h env args hargs
  match vs with
  | [v0, v1] =>
    obtain ⟨a, rfl, h1⟩ := onNat_elim h; obtain ⟨b, rfl, h2⟩ := onNat_elim h1
    injection h2 with hv; subst hv; exact hc a b env args hargs
  | [] | [_] | _ :: _ :: _ :: _ => contradiction

theorem ext_3n {F : Oracle} (hF : OracleOk expectedDefs F) (nm : String)
    (g : Nat → Nat → Nat → Nat) (P : Nat → Nat → Nat → Prop) [∀ a b c, Decidable (P a b c)]
    (hc : ∀ (a b c : Nat), P a b c → ∀ env args, Values expectedDefs env args [.int a, .int b, .int c] →
      Value expectedDefs env (.call nm args) (.int (g a b c))) :
    OracleOk expectedDefs (ext F nm fun
      | [v0, v1, v2] => onNat v0 fun a => onNat v1 fun b => onNat v2 fun c =>
          if P a b c then some (.int (g a b c)) else none
      | _ => none) := by
  refine ext_ok hF ?_
  intro vs val h env args hargs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨a, rfl, h1⟩ := onNat_elim h; obtain ⟨b, rfl, h2⟩ := onNat_elim h1; obtain ⟨c, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hp; injection h3 with hv; subst hv; exact hc a b c hp env args hargs
    · contradiction
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => contradiction

theorem ext_4n {F : Oracle} (hF : OracleOk expectedDefs F) (nm : String)
    (g : Nat → Nat → Nat → Nat → Nat) (P : Nat → Nat → Nat → Nat → Prop) [∀ a b c d, Decidable (P a b c d)]
    (hc : ∀ (a b c d : Nat), P a b c d → ∀ env args,
      Values expectedDefs env args [.int a, .int b, .int c, .int d] →
      Value expectedDefs env (.call nm args) (.int (g a b c d))) :
    OracleOk expectedDefs (ext F nm fun
      | [v0, v1, v2, v3] => onNat v0 fun a => onNat v1 fun b => onNat v2 fun c => onNat v3 fun d =>
          if P a b c d then some (.int (g a b c d)) else none
      | _ => none) := by
  refine ext_ok hF ?_
  intro vs val h env args hargs
  match vs with
  | [v0, v1, v2, v3] =>
    obtain ⟨a, rfl, h1⟩ := onNat_elim h; obtain ⟨b, rfl, h2⟩ := onNat_elim h1
    obtain ⟨c, rfl, h3⟩ := onNat_elim h2; obtain ⟨d, rfl, h4⟩ := onNat_elim h3
    split at h4
    · rename_i hp; injection h4 with hv; subst hv; exact hc a b c d hp env args hargs
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => contradiction

theorem ext_5n {F : Oracle} (hF : OracleOk expectedDefs F) (nm : String)
    (g : Nat → Nat → Nat → Nat → Nat → Nat) (P : Nat → Nat → Nat → Nat → Nat → Prop)
    [∀ a b c d e, Decidable (P a b c d e)]
    (hc : ∀ (a b c d e : Nat), P a b c d e → ∀ env args,
      Values expectedDefs env args [.int a, .int b, .int c, .int d, .int e] →
      Value expectedDefs env (.call nm args) (.int (g a b c d e))) :
    OracleOk expectedDefs (ext F nm fun
      | [v0, v1, v2, v3, v4] => onNat v0 fun a => onNat v1 fun b => onNat v2 fun c =>
          onNat v3 fun d => onNat v4 fun e => if P a b c d e then some (.int (g a b c d e)) else none
      | _ => none) := by
  refine ext_ok hF ?_
  intro vs val h env args hargs
  match vs with
  | [v0, v1, v2, v3, v4] =>
    obtain ⟨a, rfl, h1⟩ := onNat_elim h; obtain ⟨b, rfl, h2⟩ := onNat_elim h1
    obtain ⟨c, rfl, h3⟩ := onNat_elim h2; obtain ⟨d, rfl, h4⟩ := onNat_elim h3; obtain ⟨e, rfl, h5⟩ := onNat_elim h4
    split at h5
    · rename_i hp; injection h5 with hv; subst hv; exact hc a b c d e hp env args hargs
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => contradiction

theorem ext_6n {F : Oracle} (hF : OracleOk expectedDefs F) (nm : String)
    (g : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (P : Nat → Nat → Nat → Nat → Nat → Nat → Prop)
    [∀ a b c d e f, Decidable (P a b c d e f)]
    (hc : ∀ (a b c d e f : Nat), P a b c d e f → ∀ env args,
      Values expectedDefs env args [.int a, .int b, .int c, .int d, .int e, .int f] →
      Value expectedDefs env (.call nm args) (.int (g a b c d e f))) :
    OracleOk expectedDefs (ext F nm fun
      | [v0, v1, v2, v3, v4, v5] => onNat v0 fun a => onNat v1 fun b => onNat v2 fun c =>
          onNat v3 fun d => onNat v4 fun e => onNat v5 fun f =>
          if P a b c d e f then some (.int (g a b c d e f)) else none
      | _ => none) := by
  refine ext_ok hF ?_
  intro vs val h env args hargs
  match vs with
  | [v0, v1, v2, v3, v4, v5] =>
    obtain ⟨a, rfl, h1⟩ := onNat_elim h; obtain ⟨b, rfl, h2⟩ := onNat_elim h1
    obtain ⟨c, rfl, h3⟩ := onNat_elim h2; obtain ⟨d, rfl, h4⟩ := onNat_elim h3
    obtain ⟨e, rfl, h5⟩ := onNat_elim h4; obtain ⟨f, rfl, h6⟩ := onNat_elim h5
    split at h6
    · rename_i hp; injection h6 with hv; subst hv; exact hc a b c d e f hp env args hargs
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => contradiction

theorem ext_bn {F : Oracle} (hF : OracleOk expectedDefs F) (nm : String)
    (g : List Nat → Nat → Nat) (P : List Nat → Nat → Prop) [∀ s a, Decidable (P s a)]
    (hc : ∀ s a, P s a → ∀ env args, Values expectedDefs env args [Val.bytes s, .int a] →
      Value expectedDefs env (.call nm args) (.int (g s a))) :
    OracleOk expectedDefs (ext F nm fun
      | [v0, v1] => onBytes v0 fun s => onNat v1 fun a => if P s a then some (.int (g s a)) else none
      | _ => none) := by
  refine ext_ok hF ?_
  intro vs val h env args hargs
  match vs with
  | [v0, v1] =>
    obtain ⟨s, rfl, h1⟩ := onBytes_elim h; obtain ⟨a, rfl, h2⟩ := onNat_elim h1
    split at h2
    · rename_i hp; injection h2 with hv; subst hv; exact hc s a hp env args hargs
    · contradiction
  | [] | [_] | _ :: _ :: _ :: _ => contradiction

theorem ext_bnn {F : Oracle} (hF : OracleOk expectedDefs F) (nm : String)
    (g : List Nat → Nat → Nat → Nat) (P : List Nat → Nat → Nat → Prop) [∀ s a b, Decidable (P s a b)]
    (hc : ∀ s a b, P s a b → ∀ env args, Values expectedDefs env args [Val.bytes s, .int a, .int b] →
      Value expectedDefs env (.call nm args) (.int (g s a b))) :
    OracleOk expectedDefs (ext F nm fun
      | [v0, v1, v2] => onBytes v0 fun s => onNat v1 fun a => onNat v2 fun b =>
          if P s a b then some (.int (g s a b)) else none
      | _ => none) := by
  refine ext_ok hF ?_
  intro vs val h env args hargs
  match vs with
  | [v0, v1, v2] =>
    obtain ⟨s, rfl, h1⟩ := onBytes_elim h; obtain ⟨a, rfl, h2⟩ := onNat_elim h1; obtain ⟨b, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hp; injection h3 with hv; subst hv; exact hc s a b hp env args hargs
    · contradiction
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => contradiction

theorem ext_b3n {F : Oracle} (hF : OracleOk expectedDefs F) (nm : String)
    (g : List Nat → Nat → Nat → Nat → Nat) (P : List Nat → Nat → Nat → Nat → Prop)
    [∀ s a b c, Decidable (P s a b c)]
    (hc : ∀ s a b c, P s a b c → ∀ env args,
      Values expectedDefs env args [Val.bytes s, .int a, .int b, .int c] →
      Value expectedDefs env (.call nm args) (.int (g s a b c))) :
    OracleOk expectedDefs (ext F nm fun
      | [v0, v1, v2, v3] => onBytes v0 fun s => onNat v1 fun a => onNat v2 fun b => onNat v3 fun c =>
          if P s a b c then some (.int (g s a b c)) else none
      | _ => none) := by
  refine ext_ok hF ?_
  intro vs val h env args hargs
  match vs with
  | [v0, v1, v2, v3] =>
    obtain ⟨s, rfl, h1⟩ := onBytes_elim h; obtain ⟨a, rfl, h2⟩ := onNat_elim h1
    obtain ⟨b, rfl, h3⟩ := onNat_elim h2; obtain ⟨c, rfl, h4⟩ := onNat_elim h3
    split at h4
    · rename_i hp; injection h4 with hv; subst hv; exact hc s a b c hp env args hargs
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => contradiction

theorem ext_b4n {F : Oracle} (hF : OracleOk expectedDefs F) (nm : String)
    (g : List Nat → Nat → Nat → Nat → Nat → Nat) (P : List Nat → Nat → Nat → Nat → Nat → Prop)
    [∀ s a b c d, Decidable (P s a b c d)]
    (hc : ∀ s a b c d, P s a b c d → ∀ env args,
      Values expectedDefs env args [Val.bytes s, .int a, .int b, .int c, .int d] →
      Value expectedDefs env (.call nm args) (.int (g s a b c d))) :
    OracleOk expectedDefs (ext F nm fun
      | [v0, v1, v2, v3, v4] => onBytes v0 fun s => onNat v1 fun a => onNat v2 fun b =>
          onNat v3 fun c => onNat v4 fun d => if P s a b c d then some (.int (g s a b c d)) else none
      | _ => none) := by
  refine ext_ok hF ?_
  intro vs val h env args hargs
  match vs with
  | [v0, v1, v2, v3, v4] =>
    obtain ⟨s, rfl, h1⟩ := onBytes_elim h; obtain ⟨a, rfl, h2⟩ := onNat_elim h1
    obtain ⟨b, rfl, h3⟩ := onNat_elim h2; obtain ⟨c, rfl, h4⟩ := onNat_elim h3; obtain ⟨d, rfl, h5⟩ := onNat_elim h4
    split at h5
    · rename_i hp; injection h5 with hv; subst hv; exact hc s a b c d hp env args hargs
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => contradiction

theorem ext_b5n {F : Oracle} (hF : OracleOk expectedDefs F) (nm : String)
    (g : List Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (P : List Nat → Nat → Nat → Nat → Nat → Nat → Prop)
    [∀ s a b c d e, Decidable (P s a b c d e)]
    (hc : ∀ s a b c d e, P s a b c d e → ∀ env args,
      Values expectedDefs env args [Val.bytes s, .int a, .int b, .int c, .int d, .int e] →
      Value expectedDefs env (.call nm args) (.int (g s a b c d e))) :
    OracleOk expectedDefs (ext F nm fun
      | [v0, v1, v2, v3, v4, v5] => onBytes v0 fun s => onNat v1 fun a => onNat v2 fun b =>
          onNat v3 fun c => onNat v4 fun d => onNat v5 fun e =>
          if P s a b c d e then some (.int (g s a b c d e)) else none
      | _ => none) := by
  refine ext_ok hF ?_
  intro vs val h env args hargs
  match vs with
  | [v0, v1, v2, v3, v4, v5] =>
    obtain ⟨s, rfl, h1⟩ := onBytes_elim h; obtain ⟨a, rfl, h2⟩ := onNat_elim h1
    obtain ⟨b, rfl, h3⟩ := onNat_elim h2; obtain ⟨c, rfl, h4⟩ := onNat_elim h3
    obtain ⟨d, rfl, h5⟩ := onNat_elim h4; obtain ⟨e, rfl, h6⟩ := onNat_elim h5
    split at h6
    · rename_i hp; injection h6 with hv; subst hv; exact hc s a b c d e hp env args hargs
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => contradiction

theorem eb_idx_byteAt {F env a i} {s : List Nat} {k : Nat}
    (ha : evalBody F env a = some (Val.bytes s))
    (hi : evalBody F env i = some (.int k)) (hk : k < s.length) :
    evalBody F env (.index a i) = some (.int (byteAt s k)) := by
  rw [Arith256Spec.byteAt_eq_getElem s k hk]; exact eb_idx ha hi hk

theorem eb_name {F env x v} (h : env.lookup x = some v) :
    evalBody F env (.name x) = some v := h

theorem eb_num_0 {F env} : evalBody F env (.num (0 : Int)) = some (.int (0 : Nat)) := eb_num 0
theorem eb_num_1 {F env} : evalBody F env (.num (1 : Int)) = some (.int (1 : Nat)) := eb_num 1
theorem eb_num_2 {F env} : evalBody F env (.num (2 : Int)) = some (.int (2 : Nat)) := eb_num 2
theorem eb_num_10 {F env} : evalBody F env (.num (10 : Int)) = some (.int (10 : Nat)) := eb_num 10
theorem eb_num_16 {F env} : evalBody F env (.num (16 : Int)) = some (.int (16 : Nat)) := eb_num 16
theorem eb_num_B125 {F env} : evalBody F env (.num (42535295865117307932921825928971026432 : Int)) = some (.int B125) := eb_num B125
theorem eb_num_B126 {F env} : evalBody F env (.num (85070591730234615865843651857942052864 : Int)) = some (.int B126) := eb_num B126
theorem eb_num_P127 {F env} : evalBody F env (.num (170141183460469231731687303715884105728 : Int)) = some (.int P127) := eb_num P127
theorem eb_num_P128 {F env} : evalBody F env (.num (340282366920938463463374607431768211456 : Int)) = some (.int P128) := eb_num P128

theorem eb_or_assoc {F env e} {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (h : evalBody F env e = some (.bool (decide ((p ∨ q) ∨ r)))) :
    evalBody F env e = some (.bool (decide (p ∨ q ∨ r))) := by
  have hdec : decide ((p ∨ q) ∨ r) = decide (p ∨ q ∨ r) := by
    by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]
  rwa [← hdec]

theorem eb_and_assoc {F env e} {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (h : evalBody F env e = some (.bool (decide ((p ∧ q) ∧ r)))) :
    evalBody F env e = some (.bool (decide (p ∧ q ∧ r))) := by
  have hdec : decide ((p ∧ q) ∧ r) = decide (p ∧ q ∧ r) := by
    by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]
  rwa [← hdec]

theorem eb_ite_nat' {F env c t e} {p : Prop} [Decidable p] {nt ne : Nat}
    (hc : evalBody F env c = some (.bool (decide p)))
    (ht : p → evalBody F env t = some (.int nt))
    (he : ¬ p → evalBody F env e = some (.int ne)) :
    evalBody F env (.ifx c t e) = some (.int ((if p then nt else ne : Nat) : Int)) := by
  by_cases hp : p
  · simp [evalBody, hc, hp, ht hp]
  · simp [evalBody, hc, hp, he hp]

/-! ## Structural `evalBody` proof tactic `eb` -/

macro "eb_nz" : tactic =>
  `(tactic| (have := hP128_pos; have := hP127_pos; have := hB126_pos; have := hB125_pos; omega))

syntax "eb" : tactic
macro_rules
  | `(tactic| eb) => `(tactic|
    solve
    | (apply eb_name; exact rfl)
    | exact eb_num_0
    | exact eb_num_1
    | exact eb_num_2
    | exact eb_num_10
    | exact eb_num_16
    | exact eb_num_B125
    | exact eb_num_B126
    | exact eb_num_P127
    | exact eb_num_P128
    | exact eb_num _
    | (exfalso; omega)
    | ((try dsimp only [c, argsOf]); apply eb_len; eb)
    | (apply eb_idx_byteAt; (focus eb); (focus eb); omega)
    | (apply eb_add; (focus eb); (focus eb))
    | (apply eb_sub; (focus eb); (focus eb); omega)
    | (apply eb_mul; (focus eb); (focus eb))
    | (apply eb_div; (focus eb); (focus eb); eb_nz)
    | (apply eb_mod; (focus eb); (focus eb); eb_nz)
    | ((repeat (apply eb_or_assoc)); apply eb_or; (focus eb); (focus (intro _; eb)))
    | ((repeat (apply eb_and_assoc)); apply eb_and; (focus eb); (focus (intro _; eb)))
    | (apply eb_eq; (focus eb); (focus eb))
    | (apply eb_ne; (focus eb); (focus eb))
    | (apply eb_lt; (focus eb); (focus eb))
    | (apply eb_le; (focus eb); (focus eb))
    | (apply eb_gt; (focus eb); (focus eb))
    | (apply eb_ge; (focus eb); (focus eb))
    | (apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); (focus (intro _; eb)))
    | (apply eb_let; (focus eb); (focus eb))
    | ((try dsimp only [c, argsOf]); apply eb_call (by decide);
       (focus (repeat (first | exact eb_nil | (apply eb_cons; (focus eb)))));
       simp only [ext, onBytes_eq, onNat_eq, eq_self, String.reduceEq, ↓reduceIte,
         true_and, and_true, true_implies];
       (try (first
        | exact rfl
        | (rw [ite_eq_left_iff.mpr (by intro _; exfalso; omega)]; try exact rfl)
        | (rw [ite_eq_left_iff.mpr (by intro h; exact absurd trivial h)]; try exact rfl)))))

macro "eb_body" : tactic =>
  `(tactic| repeat (first
    | (apply eb_let; (focus eb))
    | (apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro _)
    | eb))

/-! ## Line & token scanners (`f4, f3, f5, f6, f9, f8`) -/

theorem call_f4 (s : List Nat) (p : Nat) :
    ∀ env args, Values expectedDefs env args [Val.bytes s, .int p] →
      Value expectedDefs env (.call "f4" args) (.int (findLf s p)) := by
  induction hd : s.length - p generalizing p with
  | zero =>
    intro env args hargs
    refine stepCall d_f4 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f4, List.zip, List.zipWith, argsOf]; rw [findLf.eq_def]
    apply eb_ite_nat'; eb; intro _; eb; intro h; omega
  | succ d ih =>
    intro env args hargs
    let F := ext_bn (emptyOracle_ok expectedDefs) "f4" findLf (fun s' p' => s' = s ∧ p' = p + 1)
      (fun s' p' hp => by rcases hp with ⟨rfl, rfl⟩; exact ih (p + 1) (by omega))
    refine stepCall d_f4 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f4, List.zip, List.zipWith, argsOf]; rw [findLf.eq_def]; eb

theorem call_f3 (s : List Nat) (p : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [Val.bytes s, .int p]) :
    Value expectedDefs env (.call "f3" args) (.int (lineCend s p)) := by
  let F := ext_bn (emptyOracle_ok expectedDefs) "f4" findLf (fun _ _ => True) (fun s' p' _ => call_f4 s' p')
  refine stepCall d_f3 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f3, List.zip, argsOf]; unfold lineCend; dsimp only; eb

theorem call_f5 (s : List Nat) (p : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [Val.bytes s, .int p]) :
    Value expectedDefs env (.call "f5" args) (.int (lineNext s p)) := by
  let F := ext_bn (emptyOracle_ok expectedDefs) "f4" findLf (fun _ _ => True) (fun s' p' _ => call_f4 s' p')
  refine stepCall d_f5 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f5, List.zip, argsOf]; unfold lineNext; dsimp only; eb

theorem call_f6 (s : List Nat) (p ed : Nat) :
    ∀ env args, Values expectedDefs env args [Val.bytes s, .int p, .int ed] →
      Value expectedDefs env (.call "f6" args) (.int (skipSp s p ed)) := by
  induction hd : ed - p generalizing p with
  | zero =>
    intro env args hargs
    refine stepCall d_f6 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f6, List.zip, List.zipWith, argsOf]; rw [skipSp.eq_def]
    apply eb_ite_nat'; eb; intro _; eb; intro h; omega
  | succ d ih =>
    intro env args hargs
    let F := ext_bnn (emptyOracle_ok expectedDefs) "f6" skipSp (fun s' p' e' => s' = s ∧ p' = p + 1 ∧ e' = ed)
      (fun s' p' e' hp => by rcases hp with ⟨rfl, rfl, rfl⟩; exact ih (p + 1) (by omega))
    refine stepCall d_f6 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f6, List.zip, argsOf]; rw [skipSp.eq_def]; eb

theorem call_f9 (s : List Nat) (p ed : Nat) :
    ∀ env args, Values expectedDefs env args [Val.bytes s, .int p, .int ed] →
      Value expectedDefs env (.call "f9" args) (.int (tokEnd s p ed)) := by
  induction hd : ed - p generalizing p with
  | zero =>
    intro env args hargs
    refine stepCall d_f9 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f9, List.zip, List.zipWith, argsOf]; rw [tokEnd.eq_def]
    apply eb_ite_nat'; eb; intro _; eb; intro h; omega
  | succ d ih =>
    intro env args hargs
    let F := ext_bnn (emptyOracle_ok expectedDefs) "f9" tokEnd (fun s' p' e' => s' = s ∧ p' = p + 1 ∧ e' = ed)
      (fun s' p' e' hp => by rcases hp with ⟨rfl, rfl, rfl⟩; exact ih (p + 1) (by omega))
    refine stepCall d_f9 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f9, List.zip, argsOf]; rw [tokEnd.eq_def]; eb

theorem call_f8 (s : List Nat) (p ed : Nat) :
    ∀ env args, Values expectedDefs env args [Val.bytes s, .int p, .int ed] →
      Value expectedDefs env (.call "f8" args) (.int (findQPipe s p ed)) := by
  induction hd : ed - p using Nat.strongRecOn generalizing p with
  | ind d ih =>
    intro env args hargs
    let F1 := ext_bnn (emptyOracle_ok expectedDefs) "f6" skipSp (fun _ _ _ => True) (fun s' a' b' _ => call_f6 s' a' b')
    let F2 := ext_bnn F1 "f9" tokEnd (fun _ _ _ => True) (fun s' a' b' _ => call_f9 s' a' b')
    let F := ext_bnn F2 "f8" findQPipe (fun s' p' e' => s' = s ∧ e' = ed ∧ e' - p' < d)
      (fun s' p' e' hp => by rcases hp with ⟨rfl, rfl, hlt⟩; exact ih (e' - p') hlt p' rfl)
    refine stepCall d_f8 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f8, List.zip, argsOf]; rw [findQPipe.eq_def]; dsimp only; eb

/-! ## Decimal & small-nat scanners (`f13, f12, f11, f10, f17, f16, f15, f14`) -/

theorem call_f13 (b : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [.int b]) :
    Value expectedDefs env (.call "f13" args) (.int (decDigit b)) := by
  refine stepCall d_f13 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f13, List.zip, argsOf]; unfold decDigit; eb

theorem call_f12 (s : List Nat) (p ed acc lim : Nat) :
    ∀ env args, Values expectedDefs env args [Val.bytes s, .int p, .int ed, .int acc, .int lim] →
      Value expectedDefs env (.call "f12" args) (.int (smallDec s p ed acc lim)) := by
  induction hd : ed - p generalizing p acc with
  | zero =>
    intro env args hargs
    refine stepCall d_f12 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f12, List.zip, List.zipWith, argsOf]; rw [smallDec.eq_def]
    apply eb_ite_nat'; eb; intro _; eb; intro h; omega
  | succ d ih =>
    intro env args hargs
    let F1 := ext_1n (emptyOracle_ok expectedDefs) "f13" decDigit (fun b => call_f13 b)
    let F := ext_b4n F1 "f12" smallDec (fun s' p' e' _ l' => s' = s ∧ p' = p + 1 ∧ e' = ed ∧ l' = lim)
      (fun s' p' e' a' l' hp => by rcases hp with ⟨rfl, rfl, rfl, rfl⟩; exact ih (p + 1) a' (by omega))
    refine stepCall d_f12 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f12, List.zip, argsOf]; rw [smallDec.eq_def]; dsimp only; eb

theorem call_f11 (s : List Nat) (p ed lim : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [Val.bytes s, .int p, .int ed, .int lim]) :
    Value expectedDefs env (.call "f11" args) (.int (parseSmallNat s p ed lim)) := by
  let F := ext_b4n (emptyOracle_ok expectedDefs) "f12" smallDec (fun _ _ _ _ _ => True)
    (fun s' p' e' a' l' _ => call_f12 s' p' e' a' l')
  refine stepCall d_f11 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f11, List.zip, argsOf]; unfold parseSmallNat; eb

theorem call_f10 (s : List Nat) (p ed nDict cnt : Nat) :
    ∀ env args, Values expectedDefs env args [Val.bytes s, .int p, .int ed, .int nDict, .int cnt] →
      Value expectedDefs env (.call "f10" args) (.int (countQIds s p ed nDict cnt)) := by
  induction hd : ed - p using Nat.strongRecOn generalizing p cnt with
  | ind d ih =>
    intro env args hargs
    let F1 := ext_bnn (emptyOracle_ok expectedDefs) "f6" skipSp (fun _ _ _ => True) (fun s' a' b' _ => call_f6 s' a' b')
    let F2 := ext_bnn F1 "f9" tokEnd (fun _ _ _ => True) (fun s' a' b' _ => call_f9 s' a' b')
    let F3 := ext_b3n F2 "f11" parseSmallNat (fun _ _ _ _ => True) (fun s' a' b' l' _ => call_f11 s' a' b' l')
    let F := ext_b4n F3 "f10" countQIds (fun s' p' e' nd' _ => s' = s ∧ e' = ed ∧ nd' = nDict ∧ e' - p' < d)
      (fun s' p' e' nd' c' hp => by rcases hp with ⟨rfl, rfl, rfl, hlt⟩; exact ih (e' - p') hlt p' c' rfl)
    refine stepCall d_f10 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f10, List.zip, argsOf]; rw [countQIds.eq_def]; dsimp only; eb

theorem call_f17 (s : List Nat) (p ed ah al h : Nat) :
    ∀ env args, Values expectedDefs env args [Val.bytes s, .int p, .int ed, .int ah, .int al, .int h] →
      Value expectedDefs env (.call "f17" args) (.int (dec254Half s p ed ah al h)) := by
  induction hd : ed - p generalizing p ah al with
  | zero =>
    intro env args hargs
    refine stepCall d_f17 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f17, List.zip, List.zipWith, argsOf]; rw [dec254Half.eq_def]
    apply eb_ite_nat'; eb; intro _; eb; intro h; omega
  | succ d ih =>
    intro env args hargs
    let F1 := ext_1n (emptyOracle_ok expectedDefs) "f13" decDigit (fun b => call_f13 b)
    let F := ext_b5n F1 "f17" dec254Half (fun s' p' e' _ _ h' => s' = s ∧ p' = p + 1 ∧ e' = ed ∧ h' = h)
      (fun s' p' e' ah' al' h' hp => by rcases hp with ⟨rfl, rfl, rfl, rfl⟩; exact ih (p + 1) ah' al' (by omega))
    refine stepCall d_f17 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f17, List.zip, argsOf]; rw [dec254Half.eq_def]; dsimp only; eb

theorem call_f16 (s : List Nat) (p ed h : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [Val.bytes s, .int p, .int ed, .int h]) :
    Value expectedDefs env (.call "f16" args) (.int (parseU254H s p ed h)) := by
  let F := ext_b5n (emptyOracle_ok expectedDefs) "f17" dec254Half (fun _ _ _ _ _ _ => True)
    (fun s' p' e' ah' al' h' _ => call_f17 s' p' e' ah' al' h')
  refine stepCall d_f16 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f16, List.zip, argsOf]; unfold parseU254H; eb

theorem call_f15 (s : List Nat) (p ed : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [Val.bytes s, .int p, .int ed]) :
    Value expectedDefs env (.call "f15" args) (.int (posU254Ok s p ed)) := by
  let F := ext_b3n (emptyOracle_ok expectedDefs) "f16" parseU254H (fun _ _ _ _ => True)
    (fun s' p' e' h' _ => call_f16 s' p' e' h')
  refine stepCall d_f15 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f15, List.zip, argsOf]; unfold posU254Ok; dsimp only; eb

theorem call_f14 (s : List Nat) (p ed nr cnt : Nat) :
    ∀ env args, Values expectedDefs env args [Val.bytes s, .int p, .int ed, .int nr, .int cnt] →
      Value expectedDefs env (.call "f14" args) (.int (countQSteps s p ed nr cnt)) := by
  induction hd : ed - p using Nat.strongRecOn generalizing p cnt with
  | ind d ih =>
    intro env args hargs
    let F1 := ext_bnn (emptyOracle_ok expectedDefs) "f6" skipSp (fun _ _ _ => True) (fun s' a' b' _ => call_f6 s' a' b')
    let F2 := ext_bnn F1 "f9" tokEnd (fun _ _ _ => True) (fun s' a' b' _ => call_f9 s' a' b')
    let F3 := ext_b3n F2 "f11" parseSmallNat (fun _ _ _ _ => True) (fun s' a' b' l' _ => call_f11 s' a' b' l')
    let F4 := ext_bnn F3 "f15" posU254Ok (fun _ _ _ => True) (fun s' a' b' _ => call_f15 s' a' b')
    let F := ext_b4n F4 "f14" countQSteps (fun s' p' e' nr' _ => s' = s ∧ e' = ed ∧ nr' = nr ∧ e' - p' < d)
      (fun s' p' e' nr' c' hp => by rcases hp with ⟨rfl, rfl, rfl, hlt⟩; exact ih (e' - p') hlt p' c' rfl)
    refine stepCall d_f14 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f14, List.zip, argsOf]; rw [countQSteps.eq_def]; dsimp only; eb_body

/-! ## Random-access indexers (`f19, f20, f22, f26, f25, f27`) -/

theorem call_f19 (s : List Nat) (p ed k : Nat) :
    ∀ env args, Values expectedDefs env args [Val.bytes s, .int p, .int ed, .int k] →
      Value expectedDefs env (.call "f19" args) (.int (qIdAt s p ed k)) := by
  induction hd : ed - p using Nat.strongRecOn generalizing p k with
  | ind d ih =>
    intro env args hargs
    let F1 := ext_bnn (emptyOracle_ok expectedDefs) "f6" skipSp (fun _ _ _ => True) (fun s' a' b' _ => call_f6 s' a' b')
    let F2 := ext_bnn F1 "f9" tokEnd (fun _ _ _ => True) (fun s' a' b' _ => call_f9 s' a' b')
    let F3 := ext_b3n F2 "f11" parseSmallNat (fun _ _ _ _ => True) (fun s' a' b' l' _ => call_f11 s' a' b' l')
    let F := ext_b3n F3 "f19" qIdAt (fun s' p' e' _ => s' = s ∧ e' = ed ∧ e' - p' < d)
      (fun s' p' e' k' hp => by rcases hp with ⟨rfl, rfl, hlt⟩; exact ih (e' - p') hlt p' k' rfl)
    refine stepCall d_f19 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f19, List.zip, argsOf]; rw [qIdAt.eq_def]; dsimp only; eb

theorem call_f20 (s : List Nat) (p lim k : Nat) :
    ∀ env args, Values expectedDefs env args [Val.bytes s, .int p, .int lim, .int k] →
      Value expectedDefs env (.call "f20" args) (.int (nthDLine s p lim k)) := by
  induction hd : lim - p using Nat.strongRecOn generalizing p k with
  | ind d ih =>
    intro env args hargs
    let F1 := ext_bn (emptyOracle_ok expectedDefs) "f3" lineCend (fun _ _ => True) (fun s' a' _ => call_f3 s' a')
    let F2 := ext_bn F1 "f5" lineNext (fun _ _ => True) (fun s' a' _ => call_f5 s' a')
    let F3 := ext_bnn F2 "f6" skipSp (fun _ _ _ => True) (fun s' a' b' _ => call_f6 s' a' b')
    let F := ext_b3n F3 "f20" nthDLine (fun s' p' l' _ => s' = s ∧ l' = lim ∧ l' - p' < d)
      (fun s' p' l' k' hp => by rcases hp with ⟨rfl, rfl, hlt⟩; exact ih (l' - p') hlt p' k' rfl)
    refine stepCall d_f20 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f20, List.zip, argsOf]; rw [nthDLine.eq_def]; dsimp only; eb

theorem call_f22 (s : List Nat) (p ed : Nat) :
    ∀ env args, Values expectedDefs env args [Val.bytes s, .int p, .int ed] →
      Value expectedDefs env (.call "f22" args) (.int (findColon s p ed)) := by
  induction hd : ed - p generalizing p with
  | zero =>
    intro env args hargs
    refine stepCall d_f22 (emptyOracle_ok expectedDefs) (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f22, List.zip, List.zipWith, argsOf]; rw [findColon.eq_def]
    apply eb_ite_nat'; eb; intro _; eb; intro h; omega
  | succ d ih =>
    intro env args hargs
    let F := ext_bnn (emptyOracle_ok expectedDefs) "f22" findColon (fun s' p' e' => s' = s ∧ p' = p + 1 ∧ e' = ed)
      (fun s' p' e' hp => by rcases hp with ⟨rfl, rfl, rfl⟩; exact ih (p + 1) (by omega))
    refine stepCall d_f22 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f22, List.zip, argsOf]; rw [findColon.eq_def]; eb

theorem call_f26 (s : List Nat) (p ed k : Nat) :
    ∀ env args, Values expectedDefs env args [Val.bytes s, .int p, .int ed, .int k] →
      Value expectedDefs env (.call "f26" args) (.int (nthTokPos s p ed k)) := by
  induction hd : ed - p using Nat.strongRecOn generalizing p k with
  | ind d ih =>
    intro env args hargs
    let F1 := ext_bnn (emptyOracle_ok expectedDefs) "f6" skipSp (fun _ _ _ => True) (fun s' a' b' _ => call_f6 s' a' b')
    let F2 := ext_bnn F1 "f9" tokEnd (fun _ _ _ => True) (fun s' a' b' _ => call_f9 s' a' b')
    let F := ext_b3n F2 "f26" nthTokPos (fun s' p' e' _ => s' = s ∧ e' = ed ∧ e' - p' < d)
      (fun s' p' e' k' hp => by rcases hp with ⟨rfl, rfl, hlt⟩; exact ih (e' - p') hlt p' k' rfl)
    refine stepCall d_f26 F (by decide) (by decide) (by decide) rfl ?_ hargs
    dsimp only [d_f26, List.zip, argsOf]; rw [nthTokPos.eq_def]; dsimp only; eb

theorem call_f25 (s : List Nat) (ql qend nr st which : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [Val.bytes s, .int ql, .int qend, .int nr, .int st, .int which]) :
    Value expectedDefs env (.call "f25" args) (.int (qStepIdx s ql qend nr st which)) := by
  let F1 := ext_bnn (emptyOracle_ok expectedDefs) "f6" skipSp (fun _ _ _ => True) (fun s' a' b' _ => call_f6 s' a' b')
  let F2 := ext_bnn F1 "f8" findQPipe (fun _ _ _ => True) (fun s' a' b' _ => call_f8 s' a' b')
  let F3 := ext_b3n F2 "f26" nthTokPos (fun _ _ _ _ => True) (fun s' a' b' k' _ => call_f26 s' a' b' k')
  let F4 := ext_bnn F3 "f9" tokEnd (fun _ _ _ => True) (fun s' a' b' _ => call_f9 s' a' b')
  let F := ext_b3n F4 "f11" parseSmallNat (fun _ _ _ _ => True) (fun s' a' b' l' _ => call_f11 s' a' b' l')
  refine stepCall d_f25 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f25, List.zip, argsOf]; unfold qStepIdx; dsimp only
  apply eb_let; (focus eb)
  apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro _
  apply eb_let; (focus eb)
  apply eb_ite_nat'; (focus eb); (focus (intro _; eb)); intro _
  apply eb_let (v := .int ((st * 5 + if which = 0 then 0 else 2 : Nat) : Int)); (focus eb)
  eb_body

theorem call_f27 (s : List Nat) (ql qend st slot h : Nat) (env : List (String × Val)) (args : SExpr)
    (hargs : Values expectedDefs env args [Val.bytes s, .int ql, .int qend, .int st, .int slot, .int h]) :
    Value expectedDefs env (.call "f27" args) (.int (qStepCoefH s ql qend st slot h)) := by
  let F1 := ext_bnn (emptyOracle_ok expectedDefs) "f6" skipSp (fun _ _ _ => True) (fun s' a' b' _ => call_f6 s' a' b')
  let F2 := ext_bnn F1 "f8" findQPipe (fun _ _ _ => True) (fun s' a' b' _ => call_f8 s' a' b')
  let F3 := ext_b3n F2 "f26" nthTokPos (fun _ _ _ _ => True) (fun s' a' b' k' _ => call_f26 s' a' b' k')
  let F4 := ext_bnn F3 "f9" tokEnd (fun _ _ _ => True) (fun s' a' b' _ => call_f9 s' a' b')
  let F := ext_b3n F4 "f16" parseU254H (fun _ _ _ _ => True) (fun s' a' b' h' _ => call_f16 s' a' b' h')
  refine stepCall d_f27 F (by decide) (by decide) (by decide) rfl ?_ hargs
  dsimp only [d_f27, List.zip, argsOf]; unfold qStepCoefH; dsimp only; eb

end Arith256Bridge
