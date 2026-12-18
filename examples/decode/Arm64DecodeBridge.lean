import Arm64TextModel
import Arm64DecodeDefs

/-!
# Equation bridges for `arm64_decode_word` (`xnm6bewo...`) and `carol_arm64_decode.ocl` (`jghzchug...`)

Proves:
- `Arm64WordBridge.f0_gives`: under `Arm64WordBridge.Shape ds` (14 canonical equations),
  `f0(w)` evaluates in `Ode.Value` to `Val.bytes (Arm64Tab.decWordOut w)`.
- `Arm64ExecBridge.f0_gives`: under `Arm64ExecBridge.Shape ds` (25 canonical equations),
  `f0(inp)` evaluates in `Ode.Value` to `Val.bytes (Arm64TextModel.arm64DecodeVerdict inp)`.
-/

namespace Arm64DecodeShared
open Ode DecodeEval Arm64Tab

/-! ## Fast bottom-up `evalBody` simplifier for pure arithmetic / `if`-tree helpers -/

private theorem ev_num_nat {F : Oracle} {e : List (String × Val)} (k : Nat) :
    evalBody F e (.num (k : Int)) = some (.int (k : Int)) := by simp [evalBody]

private theorem binop_add_n (i j : Nat) : binop "+" (.int i) (.int j) = some (.int ((i + j : Nat) : Int)) := by simp [binop]
private theorem binop_mul_n (i j : Nat) : binop "*" (.int i) (.int j) = some (.int ((i * j : Nat) : Int)) := by simp [binop]
private theorem binop_sub_n {i j : Nat} (h : j ≤ i) : binop "-" (.int i) (.int j) = some (.int ((i - j : Nat) : Int)) := by simp [binop, h, Int.ofNat_sub]
private theorem binop_div_n (i : Nat) {j : Nat} (h : 0 < j) : binop "/" (.int i) (.int j) = some (.int ((i / j : Nat) : Int)) := by simp [binop, h]
private theorem binop_mod_n (i : Nat) {j : Nat} (h : 0 < j) : binop "%" (.int i) (.int j) = some (.int ((i % j : Nat) : Int)) := by simp [binop, h]
private theorem binop_eq_n (i j : Nat) : binop "==" (.int i) (.int j) = some (.bool (decide (i = j))) := by
  have h : ((i : Int) == (j : Int)) = decide (i = j) := Bool.eq_iff_iff.mpr (by simp; exact Int.ofNat_inj)
  simp [binop, h]
private theorem binop_ne_n (i j : Nat) : binop "!=" (.int i) (.int j) = some (.bool (decide (i ≠ j))) := by
  have h : ((i : Int) == (j : Int)) = decide (i = j) := Bool.eq_iff_iff.mpr (by simp; exact Int.ofNat_inj)
  simp [binop, bne, h]
private theorem binop_lt_n (i j : Nat) : binop "<" (.int i) (.int j) = some (.bool (decide (i < j))) := by simp [binop]
private theorem binop_le_n (i j : Nat) : binop "<=" (.int i) (.int j) = some (.bool (decide (i ≤ j))) := by simp [binop]
private theorem binop_gt_n (i j : Nat) : binop ">" (.int i) (.int j) = some (.bool (decide (j < i))) := by simp [binop]
private theorem binop_ge_n (i j : Nat) : binop ">=" (.int i) (.int j) = some (.bool (decide (j ≤ i))) := by simp [binop]

private theorem match_bool_and {p q : Prop} [Decidable p] [Decidable q] :
    (match (some (Val.bool (decide p)) : Option Val) with
     | some (Val.bool true) => some (Val.bool (decide q))
     | some (Val.bool false) => some (Val.bool false)
     | _ => none) = some (Val.bool (decide (p ∧ q))) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem match_bool_or {p q : Prop} [Decidable p] [Decidable q] :
    (match (some (Val.bool (decide p)) : Option Val) with
     | some (Val.bool true) => some (Val.bool true)
     | some (Val.bool false) => some (Val.bool (decide q))
     | _ => none) = some (Val.bool (decide (p ∨ q))) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem match_bool_nat {p : Prop} [Decidable p] (a b : Nat) :
    (match (some (Val.bool (decide p)) : Option Val) with
     | some (Val.bool true) => some (Val.int a)
     | some (Val.bool false) => some (Val.int b)
     | _ => none) = some (Val.int ((if p then a else b : Nat) : Int)) := by
  by_cases hp : p <;> simp [hp]

private theorem evalBody_num_lit (F : Oracle) (e : List (String × Val)) (z : Int) (hz : 0 ≤ z) :
    evalBody F e (.num z) = some (Val.int ((z.toNat : Nat) : Int)) := by
  simp [evalBody, hz, Int.toNat_of_nonneg hz]

private theorem evalBody_bin (F : Oracle) (e : List (String × Val)) (op : String) (x y : SExpr) :
    evalBody F e (.bin op x y) =
      match evalBody F e x, evalBody F e y with
      | some vx, some vy => binop op vx vy
      | _, _ => none := rfl

private theorem evalBody_ifx (F : Oracle) (e : List (String × Val)) (c x y : SExpr) :
    evalBody F e (.ifx c x y) =
      match evalBody F e c with
      | some (.bool true) => evalBody F e x
      | some (.bool false) => evalBody F e y
      | _ => none := rfl

private theorem decide_eq_true_triv : decide True = true := rfl
private theorem decide_eq_false_triv : decide False = false := rfl
private theorem nat_zero_eq_zero : ((0 : Nat) = 0) = True := eq_true rfl
private theorem nat_zero_eq_one : ((0 : Nat) = 1) = False := eq_false (by decide)

local syntax "ev_pure" : tactic
local macro_rules
  | `(tactic| ev_pure) =>
    `(tactic|
      (simp only [
        evalBody_num_lit, Int.reduceLE, Int.reduceToNat, evalBody_bin, evalBody_ifx,
        binop_add_n, binop_mul_n, binop_sub_n, binop_div_n, binop_mod_n,
        binop_eq_n, binop_ne_n, binop_lt_n, binop_le_n, binop_ge_n, binop_gt_n,
        nat_zero_eq_zero, nat_zero_eq_one, decide_eq_true_triv, decide_eq_false_triv,
        match_bool_and, match_bool_or, match_bool_nat,
        show 0 < 2 by decide, show 0 < 4 by decide, show 0 < 16 by decide,
        show 0 < 32 by decide, show 0 < 64 by decide, show 0 < 1024 by decide,
        show 0 < 4096 by decide, show 0 < 32768 by decide, show 0 < 65536 by decide,
        show 0 < 524288 by decide, show 0 < 2097152 by decide, show 0 < 4194304 by decide,
        show 0 < 8388608 by decide, show 0 < 16777216 by decide, show 0 < 67108864 by decide,
        and_assoc, or_assoc];
       try rfl))

theorem eval_decTop11Vec (F : Oracle) (w : Nat) :
    evalBody F [("a0", .int w)] Arm64WordDefs.d_f4.body = some (.int (decTop11Vec w)) := by
  have ha0 : evalBody F [("a0", .int w)] (.name "a0") = some (.int w) := rfl
  dsimp only [Arm64WordDefs.d_f4, decTop11Vec]
  simp only [evalBody_bin, evalBody_ifx, ha0]; ev_pure

theorem eval_decTop11Gpr (F : Oracle) (w : Nat) :
    evalBody F [("a0", .int w)] Arm64WordDefs.d_f5.body = some (.int (decTop11Gpr w)) := by
  have ha0 : evalBody F [("a0", .int w)] (.name "a0") = some (.int w) := rfl
  dsimp only [Arm64WordDefs.d_f5, decTop11Gpr]
  simp only [evalBody_bin, evalBody_ifx, ha0]; ev_pure

theorem eval_decTop10 (F : Oracle) (w : Nat) :
    evalBody F [("a0", .int w)] Arm64WordDefs.d_f6.body = some (.int (decTop10 w)) := by
  have ha0 : evalBody F [("a0", .int w)] (.name "a0") = some (.int w) := rfl
  dsimp only [Arm64WordDefs.d_f6, decTop10]
  simp only [evalBody_bin, evalBody_ifx, ha0]; ev_pure

theorem eval_decFixedBranch (F : Oracle) (w : Nat) :
    evalBody F [("a0", .int w)] Arm64WordDefs.d_f7.body = some (.int (decFixedBranch w)) := by
  have ha0 : evalBody F [("a0", .int w)] (.name "a0") = some (.int w) := rfl
  dsimp only [Arm64WordDefs.d_f7, decFixedBranch]
  simp only [evalBody_bin, evalBody_ifx, ha0]; ev_pure

theorem eval_decNeeds (F : Oracle) (op : Nat) :
    evalBody F [("a0", .int op)] Arm64WordDefs.d_f13.body = some (.int (decNeeds op)) := by
  have ha0 : evalBody F [("a0", .int op)] (.name "a0") = some (.int op) := rfl
  dsimp only [Arm64WordDefs.d_f13, decNeeds]
  simp only [evalBody_bin, evalBody_ifx, ha0]; ev_pure

theorem eval_decFlags (F : Oracle) (op : Nat) :
    evalBody F [("a0", .int op)] Arm64WordDefs.d_f12.body = some (.int (decFlags op)) := by
  have ha0 : evalBody F [("a0", .int op)] (.name "a0") = some (.int op) := rfl
  dsimp only [Arm64WordDefs.d_f12, decFlags]
  simp only [evalBody_bin, evalBody_ifx, ha0]; ev_pure

theorem eval_decNops (F : Oracle) (op : Nat) :
    evalBody F [("a0", .int op)] Arm64WordDefs.d_f11.body = some (.int (decNops op)) := by
  have ha0 : evalBody F [("a0", .int op)] (.name "a0") = some (.int op) := rfl
  dsimp only [Arm64WordDefs.d_f11, decNops]
  simp only [evalBody_bin, evalBody_ifx, ha0]; ev_pure

theorem eval_decOp0 (F : Oracle) (w op : Nat) :
    evalBody F [("a0", .int w), ("a1", .int op)] Arm64WordDefs.d_f10.body = some (.int (decOp0 w op)) := by
  have ha0 : evalBody F [("a0", .int w), ("a1", .int op)] (.name "a0") = some (.int w) := rfl
  have ha1 : evalBody F [("a0", .int w), ("a1", .int op)] (.name "a1") = some (.int op) := rfl
  have hsub1 : w % 67108864 ≤ 67108864 := by omega
  have hsub2 : 4 * (67108864 - w % 67108864) ≤ 4294967296 := by omega
  have hsub3 : w / 32 % 524288 ≤ 524288 := by omega
  have hsub4 : 4 * (524288 - w / 32 % 524288) ≤ 4294967296 := by omega
  dsimp only [Arm64WordDefs.d_f10, decOp0]
  simp only [evalBody_bin, evalBody_ifx, ha0, ha1]
  simp only [evalBody_num_lit, Int.reduceLE, Int.reduceToNat,
    binop_mul_n, binop_sub_n, binop_div_n, binop_mod_n,
    binop_eq_n, binop_le_n, binop_ge_n,
    nat_zero_eq_one, decide_eq_true_triv, decide_eq_false_triv,
    match_bool_and, match_bool_or, match_bool_nat,
    hsub1, hsub2, hsub3, hsub4,
    show 0 < 32 by decide, show 0 < 1024 by decide, show 0 < 4096 by decide,
    show 0 < 524288 by decide, show 0 < 67108864 by decide,
    or_assoc]

theorem eval_decOp1 (F : Oracle) (w op : Nat) :
    evalBody F [("a0", .int w), ("a1", .int op)] Arm64WordDefs.d_f9.body = some (.int (decOp1 w op)) := by
  have ha0 : evalBody F [("a0", .int w), ("a1", .int op)] (.name "a0") = some (.int w) := rfl
  have ha1 : evalBody F [("a0", .int w), ("a1", .int op)] (.name "a1") = some (.int op) := rfl
  dsimp only [Arm64WordDefs.d_f9, decOp1]
  simp only [evalBody_bin, evalBody_ifx, ha0, ha1]; ev_pure

theorem eval_decOp2 (F : Oracle) (w op : Nat) :
    evalBody F [("a0", .int w), ("a1", .int op)] Arm64WordDefs.d_f8.body = some (.int (decOp2 w op)) := by
  have ha0 : evalBody F [("a0", .int w), ("a1", .int op)] (.name "a0") = some (.int w) := rfl
  have ha1 : evalBody F [("a0", .int w), ("a1", .int op)] (.name "a1") = some (.int op) := rfl
  have hsub1 : w / 65536 % 64 ≤ 64 := by omega
  have hsub2 : w / 65536 % 32 ≤ 32 := by omega
  dsimp only [Arm64WordDefs.d_f8, decOp2]
  simp only [evalBody_bin, evalBody_ifx, ha0, ha1]
  simp only [evalBody_num_lit, Int.reduceLE, Int.reduceToNat,
    binop_mul_n, binop_sub_n, binop_div_n, binop_mod_n,
    binop_eq_n, binop_le_n, binop_ge_n,
    nat_zero_eq_one, decide_eq_true_triv, decide_eq_false_triv,
    match_bool_and, match_bool_or, match_bool_nat,
    hsub1, hsub2,
    show 0 < 4 by decide, show 0 < 32 by decide, show 0 < 64 by decide,
    show 0 < 1024 by decide, show 0 < 4096 by decide, show 0 < 65536 by decide,
    show 0 < 2097152 by decide,
    or_assoc]

theorem eval_decOp3 (F : Oracle) (w op : Nat) :
    evalBody F [("a0", .int w), ("a1", .int op)] Arm64WordDefs.d_f2.body = some (.int (decOp3 w op)) := by
  have ha0 : evalBody F [("a0", .int w), ("a1", .int op)] (.name "a0") = some (.int w) := rfl
  have ha1 : evalBody F [("a0", .int w), ("a1", .int op)] (.name "a1") = some (.int op) := rfl
  dsimp only [Arm64WordDefs.d_f2, decOp3]
  simp only [evalBody_bin, evalBody_ifx, ha0, ha1]; ev_pure

theorem eval_needsAllowed (F : Oracle) (nd allow : Nat) :
    evalBody F [("a0", .int nd), ("a1", .int allow)] Arm64ExecDefs.d_f15.body =
      some (.int (Arm64TextModel.needsAllowed nd allow)) := by
  have ha0 : evalBody F [("a0", .int nd), ("a1", .int allow)] (.name "a0") = some (.int nd) := rfl
  have ha1 : evalBody F [("a0", .int nd), ("a1", .int allow)] (.name "a1") = some (.int allow) := rfl
  dsimp only [Arm64ExecDefs.d_f15, Arm64TextModel.needsAllowed]
  simp only [evalBody_bin, evalBody_ifx, ha0, ha1]; ev_pure

theorem eval_branchTargetOk (F : Oracle) (w op k n : Nat) (hkn : k ≤ n) :
    evalBody F [("a0", .int w), ("a1", .int op), ("a2", .int k), ("a3", .int n)] Arm64ExecDefs.d_f7.body =
      some (.int (Arm64TextModel.branchTargetOk w op k n)) := by
  have ha0 : evalBody F [("a0", .int w), ("a1", .int op), ("a2", .int k), ("a3", .int n)] (.name "a0") = some (.int w) := rfl
  have ha1 : evalBody F [("a0", .int w), ("a1", .int op), ("a2", .int k), ("a3", .int n)] (.name "a1") = some (.int op) := rfl
  have ha2 : evalBody F [("a0", .int w), ("a1", .int op), ("a2", .int k), ("a3", .int n)] (.name "a2") = some (.int k) := rfl
  have ha3 : evalBody F [("a0", .int w), ("a1", .int op), ("a2", .int k), ("a3", .int n)] (.name "a3") = some (.int n) := rfl
  have hsub1 : w % 67108864 ≤ 67108864 := by omega
  have hsub2 : w / 32 % 524288 ≤ 524288 := by omega
  dsimp only [Arm64ExecDefs.d_f7, Arm64TextModel.branchTargetOk]
  simp only [evalBody_bin, evalBody_ifx, ha0, ha1, ha2, ha3]
  simp only [evalBody_num_lit, Int.reduceLE, Int.reduceToNat,
    binop_sub_n, binop_div_n, binop_mod_n,
    binop_eq_n, binop_lt_n, binop_le_n, binop_ge_n,
    nat_zero_eq_one, decide_eq_false_triv,
    match_bool_and, match_bool_nat,
    hkn, hsub1, hsub2,
    show 0 < 32 by decide, show 0 < 524288 by decide, show 0 < 67108864 by decide]

private theorem ite_lt_bound {p : Prop} [Decidable p] {a b M : Nat} (ha : a < M) (hb : b < M) :
    (if p then a else b) < M := by
  by_cases hp : p <;> simp [hp, ha, hb]

private theorem decFixedBranch_lt (w : Nat) : decFixedBranch w < 4294967296 := by
  dsimp only [decFixedBranch]; repeat' (first | refine ite_lt_bound ?_ ?_ | omega)

private theorem decTop10_lt (w : Nat) : decTop10 w < 4294967296 := by
  dsimp only [decTop10]; repeat' (first | refine ite_lt_bound ?_ ?_ | omega)

private theorem decTop11Gpr_lt (w : Nat) : decTop11Gpr w < 4294967296 := by
  dsimp only [decTop11Gpr]; repeat' (first | refine ite_lt_bound ?_ ?_ | omega)

private theorem decTop11Vec_lt (w : Nat) : decTop11Vec w < 4294967296 := by
  dsimp only [decTop11Vec]; repeat' (first | refine ite_lt_bound ?_ ?_ | omega)

private theorem decOpcode_lt (w : Nat) : decOpcode w < 4294967296 := by
  dsimp only [decOpcode]
  exact ite_lt_bound (decFixedBranch_lt w) (ite_lt_bound (decTop10_lt w)
    (ite_lt_bound (decTop11Gpr_lt w) (decTop11Vec_lt w)))

theorem decWordField_lt (w j : Nat) : decWordField w j < 4294967296 := by
  dsimp only [decWordField]
  refine ite_lt_bound (decOpcode_lt w) (ite_lt_bound ?_ (ite_lt_bound ?_ (ite_lt_bound ?_
    (ite_lt_bound ?_ (ite_lt_bound ?_ (ite_lt_bound ?_ ?_))))))
  · dsimp only [decNeeds]; repeat' (first | refine ite_lt_bound ?_ ?_ | omega)
  · dsimp only [decFlags]; repeat' (first | refine ite_lt_bound ?_ ?_ | omega)
  · dsimp only [decNops]; repeat' (first | refine ite_lt_bound ?_ ?_ | omega)
  · dsimp only [decOp0]; repeat' (first | refine ite_lt_bound ?_ ?_ | omega)
  · dsimp only [decOp1]; repeat' (first | refine ite_lt_bound ?_ ?_ | omega)
  · dsimp only [decOp2]; repeat' (first | refine ite_lt_bound ?_ ?_ | omega)
  · dsimp only [decOp3]; repeat' (first | refine ite_lt_bound ?_ ?_ | omega)

end Arm64DecodeShared

/-! ## Bridge 1: Standalone word decoder library `arm64_decode_word` (`xnm6bewo...`) -/

namespace Arm64WordBridge
open Ode DecodeEval Arm64Tab Arm64WordDefs Arm64DecodeShared

def Shape (ds : List Def) : Prop :=
  ∀ d ∈ expectedDefs, findDef ds d.name = some d

def checkShape (ds : List Def) : Bool :=
  expectedDefs.all fun d => decide (findDef ds d.name = some d)

theorem checkShape_sound {ds : List Def} (h : checkShape ds = true) : Shape ds := by
  intro d hm; unfold checkShape at h; rw [List.all_eq_true] at h
  exact of_decide_eq_true (h d hm)

private theorem shape_find {ds : List Def} (sh : Shape ds) (d : Def) (h : d ∈ expectedDefs) :
    findDef ds d.name = some d := sh d h

private theorem val_f4 {ds : List Def} (sh : Shape ds) {env args} {w : Nat}
    (ha : Values ds env args [.int w]) : Value ds env (.call "f4" args) (.int (decTop11Vec w)) :=
  (Value.call (f := "f4") (by decide) (by decide) (shape_find sh d_f4 (by simp [expectedDefs])) rfl ha _).mpr
    (evalBody_sound (emptyOracle_ok ds) (eval_decTop11Vec emptyOracle w))

private theorem val_f5 {ds : List Def} (sh : Shape ds) {env args} {w : Nat}
    (ha : Values ds env args [.int w]) : Value ds env (.call "f5" args) (.int (decTop11Gpr w)) :=
  (Value.call (f := "f5") (by decide) (by decide) (shape_find sh d_f5 (by simp [expectedDefs])) rfl ha _).mpr
    (evalBody_sound (emptyOracle_ok ds) (eval_decTop11Gpr emptyOracle w))

private theorem val_f6 {ds : List Def} (sh : Shape ds) {env args} {w : Nat}
    (ha : Values ds env args [.int w]) : Value ds env (.call "f6" args) (.int (decTop10 w)) :=
  (Value.call (f := "f6") (by decide) (by decide) (shape_find sh d_f6 (by simp [expectedDefs])) rfl ha _).mpr
    (evalBody_sound (emptyOracle_ok ds) (eval_decTop10 emptyOracle w))

private theorem val_f7 {ds : List Def} (sh : Shape ds) {env args} {w : Nat}
    (ha : Values ds env args [.int w]) : Value ds env (.call "f7" args) (.int (decFixedBranch w)) :=
  (Value.call (f := "f7") (by decide) (by decide) (shape_find sh d_f7 (by simp [expectedDefs])) rfl ha _).mpr
    (evalBody_sound (emptyOracle_ok ds) (eval_decFixedBranch emptyOracle w))

private def mk1 (f : Nat → Nat) : List Val → Option Val
  | [v0] => onNat v0 fun a => some (.int (f a))
  | _ => none

private def mk2 (f : Nat → Nat → Nat) : List Val → Option Val
  | [v0, v1] => onNat v0 fun a => onNat v1 fun b => some (.int (f a b))
  | _ => none

private theorem val_f3 {ds : List Def} (sh : Shape ds) {env args} {w : Nat}
    (ha : Values ds env args [.int w]) : Value ds env (.call "f3" args) (.int (decOpcode w)) := by
  refine (Value.call (f := "f3") (by decide) (by decide) (shape_find sh d_f3 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F : Oracle := ext (ext (ext (ext emptyOracle "f4" (mk1 decTop11Vec)) "f5" (mk1 decTop11Gpr)) "f6" (mk1 decTop10)) "f7" (mk1 decFixedBranch)
  have hF : OracleOk ds F :=
    ext_ok (ext_ok (ext_ok (ext_ok (emptyOracle_ok ds)
      (fun vs v h e a ha => by rcases vs with _ | ⟨x, _ | _⟩ <;> simp [mk1] at h; rcases onNat_elim h with ⟨n, rfl, h⟩; cases h; exact val_f4 sh ha))
      (fun vs v h e a ha => by rcases vs with _ | ⟨x, _ | _⟩ <;> simp [mk1] at h; rcases onNat_elim h with ⟨n, rfl, h⟩; cases h; exact val_f5 sh ha))
      (fun vs v h e a ha => by rcases vs with _ | ⟨x, _ | _⟩ <;> simp [mk1] at h; rcases onNat_elim h with ⟨n, rfl, h⟩; cases h; exact val_f6 sh ha))
      (fun vs v h e a ha => by rcases vs with _ | ⟨x, _ | _⟩ <;> simp [mk1] at h; rcases onNat_elim h with ⟨n, rfl, h⟩; cases h; exact val_f7 sh ha)
  apply evalBody_sound hF
  let e : List (String × Val) := [("a0", .int w)]
  have ha0 : evalBody F e (.name "a0") = some (.int w) := rfl
  have hf7 : evalBody F e (.call "f7" (.cons (.name "a0") .nil)) = some (.int (decFixedBranch w)) :=
    eb_call (by decide) (eb_cons ha0 eb_nil) (by simp [F, ext, mk1, onNat_eq])
  have hf6 : evalBody F e (.call "f6" (.cons (.name "a0") .nil)) = some (.int (decTop10 w)) :=
    eb_call (by decide) (eb_cons ha0 eb_nil) (by simp [F, ext, mk1, onNat_eq])
  have hf5 : evalBody F e (.call "f5" (.cons (.name "a0") .nil)) = some (.int (decTop11Gpr w)) :=
    eb_call (by decide) (eb_cons ha0 eb_nil) (by simp [F, ext, mk1, onNat_eq])
  have hf4 : evalBody F e (.call "f4" (.cons (.name "a0") .nil)) = some (.int (decTop11Vec w)) :=
    eb_call (by decide) (eb_cons ha0 eb_nil) (by simp [F, ext, mk1, onNat_eq])
  dsimp only [d_f3, decOpcode]
  exact eb_ite_nat (eb_ne hf7 (eb_num 0)) (fun _ => hf7)
    (fun _ => eb_ite_nat (eb_ne hf6 (eb_num 0)) (fun _ => hf6)
      (fun _ => eb_ite_nat (eb_ne hf5 (eb_num 0)) (fun _ => hf5) (fun _ => hf4)))

private theorem val_f1 {ds : List Def} (sh : Shape ds) {env args} {w j : Nat}
    (ha : Values ds env args [.int w, .int j]) : Value ds env (.call "f1" args) (.int (decWordField w j)) := by
  refine (Value.call (f := "f1") (by decide) (by decide) (shape_find sh d_f1 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F : Oracle :=
    ext (ext (ext (ext (ext (ext (ext (ext emptyOracle
      "f3" (mk1 decOpcode))
      "f13" (mk1 decNeeds))
      "f12" (mk1 decFlags))
      "f11" (mk1 decNops))
      "f10" (mk2 decOp0))
      "f9" (mk2 decOp1))
      "f8" (mk2 decOp2))
      "f2" (mk2 decOp3)
  have hF : OracleOk ds F :=
    ext_ok (ext_ok (ext_ok (ext_ok (ext_ok (ext_ok (ext_ok (ext_ok (emptyOracle_ok ds)
      (fun vs v h e a ha => by rcases vs with _ | ⟨x, _ | _⟩ <;> simp [mk1] at h; rcases onNat_elim h with ⟨n, rfl, h⟩; cases h; exact val_f3 sh ha))
      (fun vs v h e a ha => by rcases vs with _ | ⟨x, _ | _⟩ <;> simp [mk1] at h; rcases onNat_elim h with ⟨n, rfl, h⟩; cases h; exact (Value.call (f := "f13") (by decide) (by decide) (shape_find sh d_f13 (by simp [expectedDefs])) rfl ha _).mpr (evalBody_sound (emptyOracle_ok ds) (eval_decNeeds emptyOracle n))))
      (fun vs v h e a ha => by rcases vs with _ | ⟨x, _ | _⟩ <;> simp [mk1] at h; rcases onNat_elim h with ⟨n, rfl, h⟩; cases h; exact (Value.call (f := "f12") (by decide) (by decide) (shape_find sh d_f12 (by simp [expectedDefs])) rfl ha _).mpr (evalBody_sound (emptyOracle_ok ds) (eval_decFlags emptyOracle n))))
      (fun vs v h e a ha => by rcases vs with _ | ⟨x, _ | _⟩ <;> simp [mk1] at h; rcases onNat_elim h with ⟨n, rfl, h⟩; cases h; exact (Value.call (f := "f11") (by decide) (by decide) (shape_find sh d_f11 (by simp [expectedDefs])) rfl ha _).mpr (evalBody_sound (emptyOracle_ok ds) (eval_decNops emptyOracle n))))
      (fun vs v h e a ha => by rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [mk2] at h; rcases onNat_elim h with ⟨n, rfl, h1⟩; rcases onNat_elim h1 with ⟨m, rfl, h2⟩; cases h2; exact (Value.call (f := "f10") (by decide) (by decide) (shape_find sh d_f10 (by simp [expectedDefs])) rfl ha _).mpr (evalBody_sound (emptyOracle_ok ds) (eval_decOp0 emptyOracle n m))))
      (fun vs v h e a ha => by rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [mk2] at h; rcases onNat_elim h with ⟨n, rfl, h1⟩; rcases onNat_elim h1 with ⟨m, rfl, h2⟩; cases h2; exact (Value.call (f := "f9") (by decide) (by decide) (shape_find sh d_f9 (by simp [expectedDefs])) rfl ha _).mpr (evalBody_sound (emptyOracle_ok ds) (eval_decOp1 emptyOracle n m))))
      (fun vs v h e a ha => by rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [mk2] at h; rcases onNat_elim h with ⟨n, rfl, h1⟩; rcases onNat_elim h1 with ⟨m, rfl, h2⟩; cases h2; exact (Value.call (f := "f8") (by decide) (by decide) (shape_find sh d_f8 (by simp [expectedDefs])) rfl ha _).mpr (evalBody_sound (emptyOracle_ok ds) (eval_decOp2 emptyOracle n m))))
      (fun vs v h e a ha => by rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [mk2] at h; rcases onNat_elim h with ⟨n, rfl, h1⟩; rcases onNat_elim h1 with ⟨m, rfl, h2⟩; cases h2; exact (Value.call (f := "f2") (by decide) (by decide) (shape_find sh d_f2 (by simp [expectedDefs])) rfl ha _).mpr (evalBody_sound (emptyOracle_ok ds) (eval_decOp3 emptyOracle n m)))
  apply evalBody_sound hF
  let e : List (String × Val) := [("a0", .int w), ("a1", .int j)]
  have ha0 : evalBody F e (.name "a0") = some (.int w) := rfl
  have ha1 : evalBody F e (.name "a1") = some (.int j) := rfl
  have hf3 : evalBody F e (.call "f3" (.cons (.name "a0") .nil)) = some (.int (decOpcode w)) :=
    eb_call (by decide) (eb_cons ha0 eb_nil) (by simp [F, ext, mk1, onNat_eq])
  dsimp only [d_f1, decWordField]
  refine eb_ite_nat (eb_eq ha1 (eb_num 0)) (fun _ => hf3) (fun _ =>
    eb_ite_nat (eb_eq ha1 (eb_num 1)) (fun _ => eb_call (by decide) (eb_cons hf3 eb_nil) (by simp [F, ext, mk1, onNat_eq])) (fun _ =>
    eb_ite_nat (eb_eq ha1 (eb_num 2)) (fun _ => eb_call (by decide) (eb_cons hf3 eb_nil) (by simp [F, ext, mk1, onNat_eq])) (fun _ =>
    eb_ite_nat (eb_eq ha1 (eb_num 3)) (fun _ => eb_call (by decide) (eb_cons hf3 eb_nil) (by simp [F, ext, mk1, onNat_eq])) (fun _ =>
    eb_ite_nat (eb_eq ha1 (eb_num 4)) (fun _ => eb_call (by decide) (eb_cons ha0 (eb_cons hf3 eb_nil)) (by simp [F, ext, mk2, onNat_eq])) (fun _ =>
    eb_ite_nat (eb_eq ha1 (eb_num 5)) (fun _ => eb_call (by decide) (eb_cons ha0 (eb_cons hf3 eb_nil)) (by simp [F, ext, mk2, onNat_eq])) (fun _ =>
    eb_ite_nat (eb_eq ha1 (eb_num 6)) (fun _ => eb_call (by decide) (eb_cons ha0 (eb_cons hf3 eb_nil)) (by simp [F, ext, mk2, onNat_eq])) (fun _ =>
      eb_call (by decide) (eb_cons ha0 (eb_cons hf3 eb_nil)) (by simp [F, ext, mk2, onNat_eq]))))))))

theorem f0_gives {ds : List Def} (sh : Shape ds) {env args} {w : Nat}
    (ha : Values ds env args [.int w]) : Value ds env (.call "f0" args) (.bytes (decWordOut w)) := by
  refine (Value.call (f := "f0") (by decide) (by decide) (shape_find sh d_f0 (by simp [expectedDefs])) rfl ha _).mpr ?_
  have h := value_le_bytes4_each (ds := ds) (env := [("a0", .int w)]) (e := .call "f1" (.cons (.name "a0") (.cons (.name "v0") .nil)))
    (x := "v0") 8 (decWordField w)
    (fun i _ => val_f1 sh (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))
    (fun i _ => decWordField_lt w i)
  have heq : ((List.range 8).map (decWordField w)).flatMap u32BytesLE = decWordOut w := by
    simp [decWordOut, u32BytesLE, u32LE, List.flatMap_map]
  rw [heq] at h; exact h

end Arm64WordBridge
