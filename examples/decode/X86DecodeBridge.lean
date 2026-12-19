import X86Tab
import X86DecodeDefs

/-!
# Equation bridge for all 24 canonical definitions of `x86_decode_one` (`zbkq7szk...`)

Proves:
- `X86OneBridge.f0_gives`: under `X86OneBridge.Shape ds` (all 24 canonical equations `f0..f23`),
  `f0(b, at_)` evaluates in `Ode.Value` to `Val.int (X86Tab.decOne b at_)` for all `at_ ≤ b.length`.
- `X86OneBridge.f6_gives_shifted`: via `DecodeEval.Value_rename` (`f_k -> f_{k+6}`), under any
  `ds` containing `X86ExecDefs.d_f6..d_f29`, `f6(b, at_)` evaluates in `Ode.Value` to
  `Val.int (X86Tab.decOne b at_)` for all `at_ ≤ b.length`.
-/

namespace X86OneBridge
open Ode DecodeEval X86Tab X86OneDefs X86Shift

def Shape (ds : List Def) : Prop :=
  ∀ d ∈ X86OneDefs.expectedDefs, findDef ds d.name = some d

def checkShape (ds : List Def) : Bool :=
  X86OneDefs.expectedDefs.all fun d => decide (findDef ds d.name = some d)

theorem checkShape_sound {ds : List Def} (h : checkShape ds = true) : Shape ds := by
  intro d hd
  have h1 := List.all_eq_true.mp h d hd
  exact of_decide_eq_true h1

/-! ## Short-circuiting structural evaluator lemmas for `ev_nat` / `ev_bool` -/

private theorem eb_num_int {F : Oracle} {e : List (String × Val)} (z : Int) (hz : 0 ≤ z) :
    evalBody F e (.num z) = some (.int (z.toNat : Int)) := by
  simp [evalBody, hz, Int.toNat_of_nonneg hz]

private theorem eb_len_var {F : Oracle} {e : List (String × Val)} {x : String} {b : List Nat}
    (hx : evalBody F e (.name x) = some (.bytes b)) :
    evalBody F e (.call "len" (.cons (.name x) .nil)) = some (.int b.length) :=
  DecodeEval.eb_len hx

private theorem eb_idx_var {F : Oracle} {e : List (String × Val)} {x : String} {ei : SExpr}
    {b : List Nat} {i : Nat}
    (hx : evalBody F e (.name x) = some (.bytes b))
    (hi : evalBody F e ei = some (.int i)) (hlt : i < b.length) :
    evalBody F e (.index (.name x) ei) = some (.int (b.getD i 0)) :=
  DecodeEval.eb_idx hx hi hlt

private theorem eb_add_n {F : Oracle} {e : List (String × Val)} {x y : SExpr} {a b : Nat}
    (hx : evalBody F e x = some (.int a)) (hy : evalBody F e y = some (.int b)) :
    evalBody F e (.bin "+" x y) = some (.int ((a + b : Nat) : Int)) := by
  simp [evalBody, hx, hy, binop]

private theorem eb_sub_n {F : Oracle} {e : List (String × Val)} {x y : SExpr} {a b : Nat}
    (hx : evalBody F e x = some (.int a)) (hy : evalBody F e y = some (.int b)) (hle : b ≤ a) :
    evalBody F e (.bin "-" x y) = some (.int ((a - b : Nat) : Int)) := by
  simp [evalBody, hx, hy, binop, hle, Int.ofNat_sub]

private theorem eb_mul_n {F : Oracle} {e : List (String × Val)} {x y : SExpr} {a b : Nat}
    (hx : evalBody F e x = some (.int a)) (hy : evalBody F e y = some (.int b)) :
    evalBody F e (.bin "*" x y) = some (.int ((a * b : Nat) : Int)) := by
  simp [evalBody, hx, hy, binop]

private theorem eb_div_n {F : Oracle} {e : List (String × Val)} {x y : SExpr} {a b : Nat}
    (hx : evalBody F e x = some (.int a)) (hy : evalBody F e y = some (.int b)) (hpos : 0 < b) :
    evalBody F e (.bin "/" x y) = some (.int ((a / b : Nat) : Int)) := by
  simp [evalBody, hx, hy, binop, hpos]

private theorem eb_mod_n {F : Oracle} {e : List (String × Val)} {x y : SExpr} {a b : Nat}
    (hx : evalBody F e x = some (.int a)) (hy : evalBody F e y = some (.int b)) (hpos : 0 < b) :
    evalBody F e (.bin "%" x y) = some (.int ((a % b : Nat) : Int)) := by
  simp [evalBody, hx, hy, binop, hpos]

private theorem eb_eq_n {F : Oracle} {e : List (String × Val)} {x y : SExpr} {a b : Nat}
    (hx : evalBody F e x = some (.int a)) (hy : evalBody F e y = some (.int b)) :
    evalBody F e (.bin "==" x y) = some (.bool (decide (a = b))) := by
  have h : ((a : Int) == (b : Int)) = decide (a = b) :=
    Bool.eq_iff_iff.mpr (by simp; exact Int.ofNat_inj)
  simp [evalBody, hx, hy, binop, h]

private theorem eb_ne_n {F : Oracle} {e : List (String × Val)} {x y : SExpr} {a b : Nat}
    (hx : evalBody F e x = some (.int a)) (hy : evalBody F e y = some (.int b)) :
    evalBody F e (.bin "!=" x y) = some (.bool (decide (a ≠ b))) := by
  have h : ((a : Int) == (b : Int)) = decide (a = b) :=
    Bool.eq_iff_iff.mpr (by simp; exact Int.ofNat_inj)
  simp [evalBody, hx, hy, binop, bne, h]

private theorem eb_lt_n {F : Oracle} {e : List (String × Val)} {x y : SExpr} {a b : Nat}
    (hx : evalBody F e x = some (.int a)) (hy : evalBody F e y = some (.int b)) :
    evalBody F e (.bin "<" x y) = some (.bool (decide (a < b))) := by
  simp [evalBody, hx, hy, binop]

private theorem eb_le_n {F : Oracle} {e : List (String × Val)} {x y : SExpr} {a b : Nat}
    (hx : evalBody F e x = some (.int a)) (hy : evalBody F e y = some (.int b)) :
    evalBody F e (.bin "<=" x y) = some (.bool (decide (a ≤ b))) := by
  simp [evalBody, hx, hy, binop]

private theorem eb_gt_n {F : Oracle} {e : List (String × Val)} {x y : SExpr} {a b : Nat}
    (hx : evalBody F e x = some (.int a)) (hy : evalBody F e y = some (.int b)) :
    evalBody F e (.bin ">" x y) = some (.bool (decide (a > b))) := by
  simp [evalBody, hx, hy, binop]

private theorem eb_ge_n {F : Oracle} {e : List (String × Val)} {x y : SExpr} {a b : Nat}
    (hx : evalBody F e x = some (.int a)) (hy : evalBody F e y = some (.int b)) :
    evalBody F e (.bin ">=" x y) = some (.bool (decide (a ≥ b))) := by
  simp [evalBody, hx, hy, binop]

private theorem eb_sc_and {F : Oracle} {e : List (String × Val)} {c1 c2 : SExpr}
    {p q : Prop} [Decidable p] [Decidable q]
    (h1 : evalBody F e c1 = some (.bool (decide p)))
    (h2 : p → evalBody F e c2 = some (.bool (decide q))) :
    evalBody F e (.ifx c1 c2 (.bin "==" (.num 0) (.num 1))) = some (.bool (decide (p ∧ q))) := by
  dsimp only [evalBody]; rw [h1]
  by_cases hp : p
  · simp only [hp, decide_true, true_and]; exact h2 hp
  · simp [hp, binop]

private theorem eb_sc_or {F : Oracle} {e : List (String × Val)} {c1 c2 : SExpr}
    {p q : Prop} [Decidable p] [Decidable q]
    (h1 : evalBody F e c1 = some (.bool (decide p)))
    (h2 : ¬p → evalBody F e c2 = some (.bool (decide q))) :
    evalBody F e (.ifx c1 (.bin "==" (.num 0) (.num 0)) c2) = some (.bool (decide (p ∨ q))) := by
  dsimp only [evalBody]; rw [h1]
  by_cases hp : p
  · simp [hp, binop]
  · simp only [hp, decide_false, false_or]; exact h2 hp

private theorem eb_if_nat {F : Oracle} {e : List (String × Val)} {c t f : SExpr}
    {p : Prop} [Decidable p] {a b : Nat}
    (hc : evalBody F e c = some (.bool (decide p)))
    (ht : p → evalBody F e t = some (.int a))
    (hf : ¬p → evalBody F e f = some (.int b)) :
    evalBody F e (.ifx c t f) = some (.int ((if p then a else b : Nat) : Int)) := by
  dsimp only [evalBody]; rw [hc]
  by_cases hp : p
  · simp only [hp, decide_true, ↓reduceIte]; exact ht hp
  · simp only [hp, decide_false, ↓reduceIte]; exact hf hp

private theorem eb_if_nat_eq {F : Oracle} {e : List (String × Val)} {c t f : SExpr}
    {p : Prop} [Decidable p] {a b r : Nat}
    (hc : evalBody F e c = some (.bool (decide p)))
    (ht : p → evalBody F e t = some (.int a))
    (hf : ¬p → evalBody F e f = some (.int b))
    (heq : (if p then a else b) = r) :
    evalBody F e (.ifx c t f) = some (.int r) := by
  rw [← heq]; exact eb_if_nat hc ht hf

private theorem eb_var_n {F : Oracle} {e : List (String × Val)} {x : String} {n : Nat}
    (h : e.lookup x = some (.int n)) : evalBody F e (.name x) = some (.int n) := h

private theorem eb_call_n4 {F : Oracle} {e : List (String × Val)} {fn : String}
    {x1 x2 x3 x4 : SExpr} {a1 a2 a3 a4 r : Nat} (hlen : (fn == "len") = false)
    (h1 : evalBody F e x1 = some (.int a1)) (h2 : evalBody F e x2 = some (.int a2))
    (h3 : evalBody F e x3 = some (.int a3)) (h4 : evalBody F e x4 = some (.int a4))
    (hF : F fn [.int a1, .int a2, .int a3, .int a4] = some (.int r)) :
    evalBody F e (.call fn (.cons x1 (.cons x2 (.cons x3 (.cons x4 .nil))))) = some (.int r) :=
  eb_call hlen (eb_cons h1 (eb_cons h2 (eb_cons h3 (eb_cons h4 eb_nil)))) hF

private theorem eb_call_b1 {F : Oracle} {e : List (String × Val)} {fn x : String}
    {x1 : SExpr} {b : List Nat} {a1 r : Nat} (hlen : (fn == "len") = false)
    (h0 : e.lookup x = some (.bytes b))
    (h1 : evalBody F e x1 = some (.int a1))
    (hF : F fn [.bytes b, .int a1] = some (.int r)) :
    evalBody F e (.call fn (.cons (.name x) (.cons x1 .nil))) = some (.int r) :=
  eb_call hlen (eb_cons h0 (eb_cons h1 eb_nil)) hF

private theorem eb_call_b3 {F : Oracle} {e : List (String × Val)} {fn x : String}
    {x1 x2 x3 : SExpr} {b : List Nat} {a1 a2 a3 r : Nat} (hlen : (fn == "len") = false)
    (h0 : e.lookup x = some (.bytes b))
    (h1 : evalBody F e x1 = some (.int a1)) (h2 : evalBody F e x2 = some (.int a2))
    (h3 : evalBody F e x3 = some (.int a3))
    (hF : F fn [.bytes b, .int a1, .int a2, .int a3] = some (.int r)) :
    evalBody F e (.call fn (.cons (.name x) (.cons x1 (.cons x2 (.cons x3 .nil))))) = some (.int r) :=
  eb_call hlen (eb_cons h0 (eb_cons h1 (eb_cons h2 (eb_cons h3 eb_nil)))) hF

private theorem eb_call_b4 {F : Oracle} {e : List (String × Val)} {fn x : String}
    {x1 x2 x3 x4 : SExpr} {b : List Nat} {a1 a2 a3 a4 r : Nat} (hlen : (fn == "len") = false)
    (h0 : e.lookup x = some (.bytes b))
    (h1 : evalBody F e x1 = some (.int a1)) (h2 : evalBody F e x2 = some (.int a2))
    (h3 : evalBody F e x3 = some (.int a3)) (h4 : evalBody F e x4 = some (.int a4))
    (hF : F fn [.bytes b, .int a1, .int a2, .int a3, .int a4] = some (.int r)) :
    evalBody F e (.call fn (.cons (.name x) (.cons x1 (.cons x2 (.cons x3 (.cons x4 .nil)))))) = some (.int r) :=
  eb_call hlen (eb_cons h0 (eb_cons h1 (eb_cons h2 (eb_cons h3 (eb_cons h4 eb_nil))))) hF

private theorem eb_call_b5 {F : Oracle} {e : List (String × Val)} {fn x : String}
    {x1 x2 x3 x4 x5 : SExpr} {b : List Nat} {a1 a2 a3 a4 a5 r : Nat} (hlen : (fn == "len") = false)
    (h0 : e.lookup x = some (.bytes b))
    (h1 : evalBody F e x1 = some (.int a1)) (h2 : evalBody F e x2 = some (.int a2))
    (h3 : evalBody F e x3 = some (.int a3)) (h4 : evalBody F e x4 = some (.int a4))
    (h5 : evalBody F e x5 = some (.int a5))
    (hF : F fn [.bytes b, .int a1, .int a2, .int a3, .int a4, .int a5] = some (.int r)) :
    evalBody F e (.call fn (.cons (.name x) (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 .nil))))))) = some (.int r) :=
  eb_call hlen (eb_cons h0 (eb_cons h1 (eb_cons h2 (eb_cons h3 (eb_cons h4 (eb_cons h5 eb_nil)))))) hF

private theorem decide_and_assoc_l {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] :
    decide (p ∧ (q ∧ r)) = decide ((p ∧ q) ∧ r) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]

private theorem decide_or_assoc_l {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] :
    decide (p ∨ (q ∨ r)) = decide ((p ∨ q) ∨ r) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]

/-! ## Automated recursive `ev_nat` / `ev_bool` tactics for arbitrary short-circuiting `SExpr`s -/

private def g_f5 : List Val → Option Val
  | [v0, v1, v2, v3] => onNat v0 fun r => onNat v1 fun w => onNat v2 fun nd => onNat v3 fun n =>
      some (.int (packRes r w nd n))
  | _ => none

private def g_f8 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun off =>
      if off + 4 ≤ b.length then some (.int (rdU32LE b off)) else none
  | _ => none

private def g_f7 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5] => onBytes v0 fun b => onNat v1 fun pos => onNat v2 fun after =>
      onNat v3 fun md => onNat v4 fun base7 => onNat v5 fun mode =>
      if pos ≤ b.length then some (.int (parseDisp b pos after md base7 mode)) else none
  | _ => none

private def g_f6 : List Val → Option Val
  | [v0, v1, v2, v3, v4] => onBytes v0 fun b => onNat v1 fun pos => onNat v2 fun mrm =>
      onNat v3 fun rx => onNat v4 fun mode =>
      if pos ≤ b.length then some (.int (parseMem b pos mrm rx mode)) else none
  | _ => none

private def g_f23 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun pos =>
      if pos ≤ b.length then some (.int (isNopTail9 b pos)) else none
  | _ => none

private def g_f22 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun at_ =>
      if at_ ≤ b.length then some (.int (decLit66 b at_)) else none
  | _ => none

private def g_f21 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun at_ =>
      if at_ ≤ b.length then some (.int (decLit b at_)) else none
  | _ => none

private theorem getD_lt_256 {b : List Nat} (hb : ∀ x ∈ b, x < 256) (i : Nat) :
    b.getD i 0 < 256 := by
  by_cases h : i < b.length
  · simp only [List.getD, List.getElem?_eq_getElem h, Option.getD_some]; exact hb _ (List.getElem_mem h)
  · simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]

private theorem getD_div128_le1 {b : List Nat} (hb : ∀ x ∈ b, x < 256) (i : Nat) :
    b.getD i 0 / 128 ≤ 1 := by
  have := getD_lt_256 hb i; omega

private def g_f20 (hb : List Nat → Prop) [DecidablePred hb] : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun at_ =>
      if at_ + 6 ≤ b.length ∧ hb b then some (.int (decEvexMem b at_)) else none
  | _ => none

private def g_f19 (hb : List Nat → Prop) [DecidablePred hb] : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun at_ =>
      if at_ + 6 ≤ b.length ∧ hb b then some (.int (decEvexReg b at_)) else none
  | _ => none

private def g_f18 (hb : List Nat → Prop) [DecidablePred hb] : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun at_ =>
      if at_ ≤ b.length ∧ hb b then some (.int (decEvex b at_)) else none
  | _ => none

private def g_f17 : List Val → Option Val
  | [v0, v1, v2, v3] => onBytes v0 fun b => onNat v1 fun at_ => onNat v2 fun pos => onNat v3 fun vinfo =>
      if at_ ≤ pos ∧ pos < b.length then some (.int (decVexMem b at_ pos vinfo)) else none
  | _ => none

private def g_f16 : List Val → Option Val
  | [v0, v1, v2, v3] => onBytes v0 fun b => onNat v1 fun at_ => onNat v2 fun pos => onNat v3 fun vinfo =>
      if at_ ≤ pos ∧ pos < b.length then some (.int (decVexReg b at_ pos vinfo)) else none
  | _ => none

private def g_f15 (hb : List Nat → Prop) [DecidablePred hb] : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun at_ =>
      if at_ ≤ b.length ∧ hb b then some (.int (decVex b at_)) else none
  | _ => none

private def g_f14 : List Val → Option Val
  | [v0, v1, v2, v3] => onBytes v0 fun b => onNat v1 fun at_ => onNat v2 fun pos => onNat v3 fun info =>
      if at_ ≤ pos ∧ pos ≤ b.length then some (.int (decLegNomod b at_ pos info)) else none
  | _ => none

private def g_f13 : List Val → Option Val
  | [v0, v1, v2, v3] => onBytes v0 fun b => onNat v1 fun at_ => onNat v2 fun pos => onNat v3 fun info =>
      if at_ ≤ pos ∧ pos < b.length then some (.int (decLegW1Reg b at_ pos info)) else none
  | _ => none

private def g_f12 : List Val → Option Val
  | [v0, v1, v2, v3] => onBytes v0 fun b => onNat v1 fun at_ => onNat v2 fun pos => onNat v3 fun info =>
      if at_ ≤ pos ∧ pos < b.length then some (.int (decLegW1Mem b at_ pos info)) else none
  | _ => none

private def g_f11 : List Val → Option Val
  | [v0, v1, v2, v3] => onBytes v0 fun b => onNat v1 fun at_ => onNat v2 fun pos => onNat v3 fun info =>
      if at_ ≤ pos ∧ pos < b.length then some (.int (decLegW0M0 b at_ pos info)) else none
  | _ => none

private def g_f10 : List Val → Option Val
  | [v0, v1, v2, v3] => onBytes v0 fun b => onNat v1 fun at_ => onNat v2 fun pos => onNat v3 fun info =>
      if at_ ≤ pos ∧ pos ≤ b.length then some (.int (decLegM23 b at_ pos info)) else none
  | _ => none

private def g_f9 : List Val → Option Val
  | [v0, v1, v2, v3] => onBytes v0 fun b => onNat v1 fun at_ => onNat v2 fun pos => onNat v3 fun info =>
      if at_ ≤ pos ∧ pos ≤ b.length then some (.int (decLegM1P0 b at_ pos info)) else none
  | _ => none

private def g_f4 : List Val → Option Val
  | [v0, v1, v2, v3] => onBytes v0 fun b => onNat v1 fun at_ => onNat v2 fun pos => onNat v3 fun info =>
      if at_ ≤ pos ∧ pos ≤ b.length then some (.int (decLegM1P66 b at_ pos info)) else none
  | _ => none

private def g_f3 : List Val → Option Val
  | [v0, v1, v2, v3] => onBytes v0 fun b => onNat v1 fun at_ => onNat v2 fun p2 => onNat v3 fun pfx =>
      if at_ ≤ p2 ∧ p2 ≤ b.length then some (.int (decLegacyAfterRex b at_ p2 pfx)) else none
  | _ => none

private def g_f2 : List Val → Option Val
  | [v0, v1, v2, v3] => onBytes v0 fun b => onNat v1 fun at_ => onNat v2 fun p1 => onNat v3 fun pp66 =>
      if at_ ≤ p1 ∧ p1 ≤ b.length then some (.int (decLegacyAfterPp b at_ p1 pp66)) else none
  | _ => none

private def g_f1 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun at_ =>
      if at_ ≤ b.length then some (.int (decLegacy b at_)) else none
  | _ => none

private def orcBase : Oracle
  | "f5", vs => g_f5 vs
  | "f6", vs => g_f6 vs
  | "f7", vs => g_f7 vs
  | "f8", vs => g_f8 vs
  | "f23", vs => g_f23 vs
  | _, _ => none

private def bytesLt256 (b : List Nat) : Prop := ∀ x ∈ b, x < 256
private instance : DecidablePred bytesLt256 := fun b =>
  if h : b.all (fun x => decide (x < 256)) = true then
    isTrue fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)
  else
    isFalse fun hall => h (List.all_eq_true.mpr fun x hx => decide_eq_true (hall x hx))

private def orcMid : Oracle
  | "f5", vs => g_f5 vs
  | "f4", vs => g_f4 vs
  | "f9", vs => g_f9 vs
  | "f10", vs => g_f10 vs
  | "f11", vs => g_f11 vs
  | "f12", vs => g_f12 vs
  | "f13", vs => g_f13 vs
  | "f14", vs => g_f14 vs
  | "f16", vs => g_f16 vs
  | "f17", vs => g_f17 vs
  | "f19", vs => g_f19 bytesLt256 vs
  | "f20", vs => g_f20 bytesLt256 vs
  | "f22", vs => g_f22 vs
  | _, _ => none

private def orcTop : Oracle
  | "f1", vs => g_f1 vs
  | "f2", vs => g_f2 vs
  | "f3", vs => g_f3 vs
  | "f15", vs => g_f15 bytesLt256 vs
  | "f18", vs => g_f18 bytesLt256 vs
  | "f21", vs => g_f21 vs
  | _, _ => none

local syntax "ev_nat" : tactic
local syntax "ev_bool" : tactic

local macro "ev_orc" : tactic => `(tactic| (
  (try dsimp only [orcBase, orcMid, orcTop])
  simp only [ext, onNat_eq, onBytes_eq, Int.reduceToNat, ↓reduceIte,
             g_f5, g_f6, g_f7, g_f8, g_f23, g_f22, g_f21, g_f20, g_f19, g_f18,
             g_f17, g_f16, g_f15, g_f14, g_f13, g_f12, g_f11, g_f10, g_f9, g_f4, g_f3, g_f2, g_f1]
  (try (rw [iteT]; rotate_left 1; focus (first | omega | (refine ⟨by omega, ?_⟩; assumption))))
  (try rfl)))

local macro_rules
  | `(tactic| ev_bool) => `(tactic| first
      | (apply eb_eq_n; (focus ev_nat); (focus ev_nat))
      | (apply eb_ne_n; (focus ev_nat); (focus ev_nat))
      | (apply eb_lt_n; (focus ev_nat); (focus ev_nat))
      | (apply eb_le_n; (focus ev_nat); (focus ev_nat))
      | (apply eb_gt_n; (focus ev_nat); (focus ev_nat))
      | (apply eb_ge_n; (focus ev_nat); (focus ev_nat))
      | (apply eb_sc_and; (focus ev_bool); (focus (intro _; ev_bool)))
      | (apply eb_sc_or; (focus ev_bool); (focus (intro _; ev_bool))))
  | `(tactic| ev_nat) => `(tactic| first
      | (apply eb_if_nat; (focus ev_bool); (focus (intro _; ev_nat)); (focus (intro _; ev_nat)))
      | (apply eb_var_n; rfl)
      | (apply eb_num_int; focus decide)
      | (apply eb_len_var; rfl)
      | (apply eb_idx_var; (focus rfl); (focus ev_nat); (focus ((try simp only [Int.reduceToNat]); omega)))
      | (apply eb_add_n; (focus ev_nat); (focus ev_nat))
      | (apply eb_sub_n; (focus ev_nat); (focus ev_nat); (focus ((try simp only [Int.reduceToNat]); first | omega | (apply getD_div128_le1; assumption))))
      | (apply eb_mul_n; (focus ev_nat); (focus ev_nat))
      | (apply eb_div_n; (focus ev_nat); (focus ev_nat); (focus ((try simp only [Int.reduceToNat]); decide)))
      | (apply eb_mod_n; (focus ev_nat); (focus ev_nat); (focus ((try simp only [Int.reduceToNat]); decide)))
      | (apply eb_call_n4; (focus decide); (focus ev_nat); (focus ev_nat); (focus ev_nat); (focus ev_nat); (focus ev_orc))
      | (apply eb_call_b1; (focus decide); (focus rfl); (focus ev_nat); (focus ev_orc))
      | (apply eb_call_b3; (focus decide); (focus rfl); (focus ev_nat); (focus ev_nat); (focus ev_nat); (focus ev_orc))
      | (apply eb_call_b4; (focus decide); (focus rfl); (focus ev_nat); (focus ev_nat); (focus ev_nat); (focus ev_nat); (focus ev_orc))
      | (apply eb_call_b5; (focus decide); (focus rfl); (focus ev_nat); (focus ev_nat); (focus ev_nat); (focus ev_nat); (focus ev_nat); (focus ev_orc)))

/-! ## Helper: `shape_find` & Oracle builders -/

private theorem shape_find {ds : List Def} (sh : Shape ds) (d : Def)
    (hd : d ∈ X86OneDefs.expectedDefs) : findDef ds d.name = some d :=
  sh d hd

private theorem val_f5 {ds : List Def} (sh : Shape ds) {env args} {r w nd n : Nat}
    (ha : Values ds env args [.int r, .int w, .int nd, .int n]) :
    Value ds env (.call "f5" args) (.int (packRes r w nd n)) := by
  refine (Value.call (f := "f5") (by decide) (by decide) (shape_find sh d_f5 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (emptyOracle_ok ds)
  dsimp only [d_f5, packRes, List.zip, List.zipWith]
  ev_nat

private theorem ok_f5 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f5 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f5" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp [g_f5] at h
  rcases onNat_elim h with ⟨r, rfl, h1⟩; rcases onNat_elim h1 with ⟨w, rfl, h2⟩
  rcases onNat_elim h2 with ⟨nd, rfl, h3⟩; rcases onNat_elim h3 with ⟨n, rfl, h4⟩
  cases h4; exact val_f5 sh ha

private theorem val_f8 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {off : Nat}
    (hbd : off + 4 ≤ b.length) (ha : Values ds env args [.bytes b, .int off]) :
    Value ds env (.call "f8" args) (.int (rdU32LE b off)) := by
  refine (Value.call (f := "f8") (by decide) (by decide) (shape_find sh d_f8 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (emptyOracle_ok ds)
  dsimp only [d_f8, rdU32LE]; simp only [List.zip, List.zipWith]
  ev_nat

private theorem ok_f8 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f8 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f8" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp [g_f8] at h
  rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨off, rfl, h2⟩
  split at h2
  · rename_i hbd; cases h2; exact val_f8 sh hbd ha
  · cases h2

private theorem val_f7 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {pos after md base7 mode : Nat}
    (hpos : pos ≤ b.length)
    (ha : Values ds env args [.bytes b, .int pos, .int after, .int md, .int base7, .int mode]) :
    Value ds env (.call "f7" args) (.int (parseDisp b pos after md base7 mode)) := by
  refine (Value.call (f := "f7") (by decide) (by decide) (shape_find sh d_f7 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (ext_ok (emptyOracle_ok ds) (ok_f8 sh))
  dsimp only [d_f7, parseDisp]; simp only [List.zip, List.zipWith]
  ev_nat

private theorem ok_f7 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f7 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f7" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp [g_f7] at h
  rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨pos, rfl, h2⟩
  rcases onNat_elim h2 with ⟨after, rfl, h3⟩; rcases onNat_elim h3 with ⟨md, rfl, h4⟩
  rcases onNat_elim h4 with ⟨base7, rfl, h5⟩; rcases onNat_elim h5 with ⟨mode, rfl, h6⟩
  split at h6
  · rename_i hpos; cases h6; exact val_f7 sh hpos ha
  · cases h6

private theorem val_f6 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {pos mrm rx mode : Nat}
    (hpos : pos ≤ b.length)
    (ha : Values ds env args [.bytes b, .int pos, .int mrm, .int rx, .int mode]) :
    Value ds env (.call "f6" args) (.int (parseMem b pos mrm rx mode)) := by
  refine (Value.call (f := "f6") (by decide) (by decide) (shape_find sh d_f6 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (ext_ok (emptyOracle_ok ds) (ok_f7 sh))
  dsimp only [d_f6, parseMem]; simp only [List.zip, List.zipWith]
  ev_nat

private theorem ok_f6 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f6 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f6" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp [g_f6] at h
  rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨pos, rfl, h2⟩
  rcases onNat_elim h2 with ⟨mrm, rfl, h3⟩; rcases onNat_elim h3 with ⟨rx, rfl, h4⟩
  rcases onNat_elim h4 with ⟨mode, rfl, h5⟩
  split at h5
  · rename_i hpos; cases h5; exact val_f6 sh hpos ha
  · cases h5

private theorem val_f23 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {pos : Nat}
    (_hpos : pos ≤ b.length) (ha : Values ds env args [.bytes b, .int pos]) :
    Value ds env (.call "f23" args) (.int (isNopTail9 b pos)) := by
  refine (Value.call (f := "f23") (by decide) (by decide) (shape_find sh d_f23 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (emptyOracle_ok ds)
  dsimp only [d_f23, isNopTail9]; simp only [List.zip, List.zipWith, ← and_assoc]
  ev_nat

private theorem ok_f23 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f23 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f23" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp [g_f23] at h
  rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨pos, rfl, h2⟩
  split at h2
  · rename_i hpos; cases h2; exact val_f23 sh hpos ha
  · cases h2

private theorem orcBase_ok {ds : List Def} (sh : Shape ds) : OracleOk ds orcBase := by
  intro f vs v _ h e a ha
  unfold orcBase at h
  split at h
  · exact ok_f5 sh vs v h e a ha
  · exact ok_f6 sh vs v h e a ha
  · exact ok_f7 sh vs v h e a ha
  · exact ok_f8 sh vs v h e a ha
  · exact ok_f23 sh vs v h e a ha
  · cases h

private theorem eval_f22_tail (b : List Nat) (at_ : Nat) (hat : at_ ≤ b.length)
    (h1 : ¬(b.length - at_ < 2 ∨ b.getD at_ 0 ≠ 102)) :
    evalBody orcBase [("a0", .bytes b), ("a1", .int at_)]
      (match d_f22.body with
       | .ifx _ _ (.ifx _ _ (.ifx _ _ tail)) => tail
       | x => x) =
      some (.int ((
        if isNopTail9 b (at_ + 1) = 1 then packRes 65 99 0 10
        else if b.length - at_ ≥ 11 ∧ b.getD (at_ + 1) 0 = 102 ∧ isNopTail9 b (at_ + 2) = 1 then packRes 65 100 0 11
        else if b.length - at_ ≥ 12 ∧ b.getD (at_ + 1) 0 = 102 ∧ b.getD (at_ + 2) 0 = 102 ∧ isNopTail9 b (at_ + 3) = 1 then packRes 65 101 0 12
        else if b.length - at_ ≥ 13 ∧ b.getD (at_ + 1) 0 = 102 ∧ b.getD (at_ + 2) 0 = 102 ∧ b.getD (at_ + 3) 0 = 102 ∧ isNopTail9 b (at_ + 4) = 1 then packRes 65 102 0 13
        else if b.length - at_ ≥ 14 ∧ b.getD (at_ + 1) 0 = 102 ∧ b.getD (at_ + 2) 0 = 102 ∧ b.getD (at_ + 3) 0 = 102 ∧ b.getD (at_ + 4) 0 = 102 ∧ isNopTail9 b (at_ + 5) = 1 then packRes 65 103 0 14
        else if b.length - at_ ≥ 15 ∧ b.getD (at_ + 1) 0 = 102 ∧ b.getD (at_ + 2) 0 = 102 ∧ b.getD (at_ + 3) 0 = 102 ∧ b.getD (at_ + 4) 0 = 102 ∧ b.getD (at_ + 5) 0 = 102 ∧ isNopTail9 b (at_ + 6) = 1 then packRes 65 104 0 15
        else 0 : Nat) : Int)) := by
  dsimp only [d_f22]; simp only [← and_assoc]
  ev_nat

private theorem val_f22 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {at_ : Nat}
    (hat : at_ ≤ b.length) (ha : Values ds env args [.bytes b, .int at_]) :
    Value ds env (.call "f22" args) (.int (decLit66 b at_)) := by
  refine (Value.call (f := "f22") (by decide) (by decide) (shape_find sh d_f22 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (orcBase_ok sh)
  dsimp only [d_f22, decLit66]; simp only [List.zip, List.zipWith, ← and_assoc]
  apply eb_if_nat; (focus ev_bool); (focus (intro _; ev_nat))
  intro h1
  apply eb_if_nat; (focus ev_bool); (focus (intro _; ev_nat))
  intro _
  apply eb_if_nat; (focus ev_bool); (focus (intro _; ev_nat))
  intro _
  simpa only [← and_assoc, d_f22] using eval_f22_tail b at_ hat h1

private theorem val_f20 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {at_ : Nat}
    (hat : at_ + 6 ≤ b.length) (_hb : bytesLt256 b) (ha : Values ds env args [.bytes b, .int at_]) :
    Value ds env (.call "f20" args) (.int (decEvexMem b at_)) := by
  refine (Value.call (f := "f20") (by decide) (by decide) (shape_find sh d_f20 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (orcBase_ok sh)
  dsimp only [d_f20, decEvexMem]; simp only [List.zip, List.zipWith, ← and_assoc, ← or_assoc]
  ev_nat

private theorem val_f19 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {at_ : Nat}
    (hat : at_ + 6 ≤ b.length) (hb : bytesLt256 b) (ha : Values ds env args [.bytes b, .int at_]) :
    Value ds env (.call "f19" args) (.int (decEvexReg b at_)) := by
  refine (Value.call (f := "f19") (by decide) (by decide) (shape_find sh d_f19 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (orcBase_ok sh)
  dsimp only [d_f19, decEvexReg]; simp only [List.zip, List.zipWith, ← and_assoc]
  ev_nat

private theorem val_f17 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {at_ pos vinfo : Nat}
    (h1 : at_ ≤ pos) (h2 : pos < b.length)
    (ha : Values ds env args [.bytes b, .int at_, .int pos, .int vinfo]) :
    Value ds env (.call "f17" args) (.int (decVexMem b at_ pos vinfo)) := by
  refine (Value.call (f := "f17") (by decide) (by decide) (shape_find sh d_f17 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (orcBase_ok sh)
  dsimp only [d_f17, decVexMem]; simp only [List.zip, List.zipWith, ← and_assoc, ← or_assoc]
  ev_nat

private theorem val_f16 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {at_ pos vinfo : Nat}
    (h1 : at_ ≤ pos) (h2 : pos < b.length)
    (ha : Values ds env args [.bytes b, .int at_, .int pos, .int vinfo]) :
    Value ds env (.call "f16" args) (.int (decVexReg b at_ pos vinfo)) := by
  refine (Value.call (f := "f16") (by decide) (by decide) (shape_find sh d_f16 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (orcBase_ok sh)
  dsimp only [d_f16, decVexReg]; simp only [List.zip, List.zipWith, ← and_assoc]
  ev_nat

private theorem val_f14 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {at_ pos info : Nat}
    (h1 : at_ ≤ pos) (h2 : pos ≤ b.length)
    (ha : Values ds env args [.bytes b, .int at_, .int pos, .int info]) :
    Value ds env (.call "f14" args) (.int (decLegNomod b at_ pos info)) := by
  refine (Value.call (f := "f14") (by decide) (by decide) (shape_find sh d_f14 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (orcBase_ok sh)
  dsimp only [d_f14, decLegNomod]; simp only [List.zip, List.zipWith, ← and_assoc]
  ev_nat

private theorem val_f13 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {at_ pos info : Nat}
    (h1 : at_ ≤ pos) (h2 : pos < b.length)
    (ha : Values ds env args [.bytes b, .int at_, .int pos, .int info]) :
    Value ds env (.call "f13" args) (.int (decLegW1Reg b at_ pos info)) := by
  refine (Value.call (f := "f13") (by decide) (by decide) (shape_find sh d_f13 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (orcBase_ok sh)
  dsimp only [d_f13, decLegW1Reg]; simp only [List.zip, List.zipWith, ← and_assoc]
  ev_nat

private theorem val_f12 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {at_ pos info : Nat}
    (h1 : at_ ≤ pos) (h2 : pos < b.length)
    (ha : Values ds env args [.bytes b, .int at_, .int pos, .int info]) :
    Value ds env (.call "f12" args) (.int (decLegW1Mem b at_ pos info)) := by
  refine (Value.call (f := "f12") (by decide) (by decide) (shape_find sh d_f12 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (orcBase_ok sh)
  dsimp only [d_f12, decLegW1Mem]; simp only [List.zip, List.zipWith, ← and_assoc]
  ev_nat

private theorem val_f11 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {at_ pos info : Nat}
    (h1 : at_ ≤ pos) (h2 : pos < b.length)
    (ha : Values ds env args [.bytes b, .int at_, .int pos, .int info]) :
    Value ds env (.call "f11" args) (.int (decLegW0M0 b at_ pos info)) := by
  refine (Value.call (f := "f11") (by decide) (by decide) (shape_find sh d_f11 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (orcBase_ok sh)
  dsimp only [d_f11, decLegW0M0]; simp only [List.zip, List.zipWith, ← and_assoc, ← or_assoc]
  ev_nat

private theorem val_f10 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {at_ pos info : Nat}
    (h1 : at_ ≤ pos) (h2 : pos ≤ b.length)
    (ha : Values ds env args [.bytes b, .int at_, .int pos, .int info]) :
    Value ds env (.call "f10" args) (.int (decLegM23 b at_ pos info)) := by
  refine (Value.call (f := "f10") (by decide) (by decide) (shape_find sh d_f10 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (orcBase_ok sh)
  dsimp only [d_f10, decLegM23]; simp only [List.zip, List.zipWith, ← and_assoc, ← or_assoc]
  ev_nat

private theorem eval_f9_after182 (b : List Nat) (at_ pos info : Nat)
    (h1 : at_ ≤ pos) (h2 : pos ≤ b.length) (hrem : ¬(b.length - pos < 1)) :
    evalBody orcBase [("a0", .bytes b), ("a1", .int at_), ("a2", .int pos), ("a3", .int info)]
      (match d_f9.body with
       | .ifx _ _ (.ifx _ _ (.ifx _ _ rest)) => rest
       | x => x) =
      some (.int ((
        if (info / 16384) % 2 = 0 ∧ (info / 8192) % 2 + (info / 4096) % 2 + (info / 2048) % 2 + (info / 1024) % 2 ≠ 0 then 0
        else if (info / 16384) % 2 ≠ 0 ∧ (info / 8192) % 2 + (info / 4096) % 2 + (info / 2048) % 2 + (info / 1024) % 2 = 0 then 0
        else if (info / 8192) % 2 = 1 then
          if b.getD pos 0 / 64 ≠ 3 ∨ (info / 2048) % 2 ≠ 0 then 0
          else if info % 256 = 175 then packRes 7 11 0 (pos - at_ + 1)
          else if info % 256 = 68 then packRes 28 43 0 (pos - at_ + 1)
          else if info % 256 = 69 then packRes 29 44 0 (pos - at_ + 1)
          else if info % 256 = 66 then packRes 30 45 0 (pos - at_ + 1)
          else if info % 256 = 67 then packRes 31 46 0 (pos - at_ + 1)
          else if info % 256 = 71 then packRes 32 47 0 (pos - at_ + 1)
          else if info % 256 = 70 then packRes 33 48 0 (pos - at_ + 1)
          else 0
        else if info % 256 = 24 ∧ (info / 4096) % 2 = 0 then
          if (b.getD pos 0 / 8) % 8 = 1 then
            if parseMem b pos (b.getD pos 0) ((info / 2048) % 2) 0 ≠ 0 then
              packRes 66 106 0 (pos - at_ + parseMem b pos (b.getD pos 0) ((info / 2048) % 2) 0)
            else if parseMem b pos (b.getD pos 0) ((info / 2048) % 2) 1 ≠ 0 then
              packRes 67 107 0 (pos - at_ + parseMem b pos (b.getD pos 0) ((info / 2048) % 2) 1)
            else 0
          else if (b.getD pos 0 / 8) % 8 = 0 then
            if parseMem b pos (b.getD pos 0) ((info / 2048) % 2) 0 ≠ 0 then
              packRes 68 108 0 (pos - at_ + parseMem b pos (b.getD pos 0) ((info / 2048) % 2) 0)
            else 0
          else 0
        else if info % 256 = 40 then
          if b.getD pos 0 / 64 = 3 ∧ (info / 2048) % 2 = 0 then packRes 73 119 0 (pos - at_ + 1)
          else if b.getD pos 0 / 64 = 0 ∧ b.getD pos 0 % 8 = 5 ∧ (info / 2048) % 2 = 0 ∧ (info / 1024) % 2 = 0 ∧ b.length - pos ≥ 5 then
            packRes 72 117 0 (pos - at_ + 5)
          else 0
        else if info % 256 = 198 ∧ b.getD pos 0 / 64 = 3 ∧ (info / 2048) % 2 = 0 ∧ b.length - pos ≥ 2 then
          packRes 84 144 0 (pos - at_ + 2)
        else if parseMem b pos (b.getD pos 0) ((info / 2048) % 2) 0 = 0 then 0
        else if info % 256 = 16 then packRes 69 109 0 (pos - at_ + parseMem b pos (b.getD pos 0) ((info / 2048) % 2) 0)
        else if info % 256 = 17 then packRes 70 112 0 (pos - at_ + parseMem b pos (b.getD pos 0) ((info / 2048) % 2) 0)
        else 0 : Nat) : Int)) := by
  dsimp only [d_f9]; simp only [← and_assoc]
  ev_nat

private theorem val_f9 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {at_ pos info : Nat}
    (h1 : at_ ≤ pos) (h2 : pos ≤ b.length)
    (ha : Values ds env args [.bytes b, .int at_, .int pos, .int info]) :
    Value ds env (.call "f9" args) (.int (decLegM1P0 b at_ pos info)) := by
  refine (Value.call (f := "f9") (by decide) (by decide) (shape_find sh d_f9 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (orcBase_ok sh)
  dsimp only [d_f9, decLegM1P0]; simp only [List.zip, List.zipWith, ← and_assoc, ← or_assoc]
  apply eb_if_nat; (focus ev_bool); (focus (intro _; ev_nat))
  intro _
  apply eb_if_nat; (focus ev_bool); (focus (intro _; ev_nat))
  intro hrem
  apply eb_if_nat; (focus ev_bool); (focus (intro _; ev_nat))
  intro _
  simpa only [← and_assoc, d_f9] using eval_f9_after182 b at_ pos info h1 h2 hrem

private theorem val_f4 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {at_ pos info : Nat}
    (h1 : at_ ≤ pos) (h2 : pos ≤ b.length)
    (ha : Values ds env args [.bytes b, .int at_, .int pos, .int info]) :
    Value ds env (.call "f4" args) (.int (decLegM1P66 b at_ pos info)) := by
  refine (Value.call (f := "f4") (by decide) (by decide) (shape_find sh d_f4 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (orcBase_ok sh)
  dsimp only [d_f4, decLegM1P66]; simp only [List.zip, List.zipWith, ← and_assoc]
  ev_nat

private theorem orcMid_ok {ds : List Def} (sh : Shape ds) : OracleOk ds orcMid := by
  intro f vs v _ h e a ha
  unfold orcMid at h
  split at h
  · exact ok_f5 sh vs v h e a ha
  · rcases vs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp [g_f4] at h
    rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨at_, rfl, h2⟩
    rcases onNat_elim h2 with ⟨pos, rfl, h3⟩; rcases onNat_elim h3 with ⟨info, rfl, h4⟩
    split at h4; · rename_i hc; cases h4; exact val_f4 sh hc.1 hc.2 ha
    · cases h4
  · rcases vs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp [g_f9] at h
    rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨at_, rfl, h2⟩
    rcases onNat_elim h2 with ⟨pos, rfl, h3⟩; rcases onNat_elim h3 with ⟨info, rfl, h4⟩
    split at h4; · rename_i hc; cases h4; exact val_f9 sh hc.1 hc.2 ha
    · cases h4
  · rcases vs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp [g_f10] at h
    rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨at_, rfl, h2⟩
    rcases onNat_elim h2 with ⟨pos, rfl, h3⟩; rcases onNat_elim h3 with ⟨info, rfl, h4⟩
    split at h4; · rename_i hc; cases h4; exact val_f10 sh hc.1 hc.2 ha
    · cases h4
  · rcases vs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp [g_f11] at h
    rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨at_, rfl, h2⟩
    rcases onNat_elim h2 with ⟨pos, rfl, h3⟩; rcases onNat_elim h3 with ⟨info, rfl, h4⟩
    split at h4; · rename_i hc; cases h4; exact val_f11 sh hc.1 hc.2 ha
    · cases h4
  · rcases vs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp [g_f12] at h
    rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨at_, rfl, h2⟩
    rcases onNat_elim h2 with ⟨pos, rfl, h3⟩; rcases onNat_elim h3 with ⟨info, rfl, h4⟩
    split at h4; · rename_i hc; cases h4; exact val_f12 sh hc.1 hc.2 ha
    · cases h4
  · rcases vs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp [g_f13] at h
    rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨at_, rfl, h2⟩
    rcases onNat_elim h2 with ⟨pos, rfl, h3⟩; rcases onNat_elim h3 with ⟨info, rfl, h4⟩
    split at h4; · rename_i hc; cases h4; exact val_f13 sh hc.1 hc.2 ha
    · cases h4
  · rcases vs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp [g_f14] at h
    rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨at_, rfl, h2⟩
    rcases onNat_elim h2 with ⟨pos, rfl, h3⟩; rcases onNat_elim h3 with ⟨info, rfl, h4⟩
    split at h4; · rename_i hc; cases h4; exact val_f14 sh hc.1 hc.2 ha
    · cases h4
  · rcases vs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp [g_f16] at h
    rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨at_, rfl, h2⟩
    rcases onNat_elim h2 with ⟨pos, rfl, h3⟩; rcases onNat_elim h3 with ⟨vinfo, rfl, h4⟩
    split at h4; · rename_i hc; cases h4; exact val_f16 sh hc.1 hc.2 ha
    · cases h4
  · rcases vs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp [g_f17] at h
    rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨at_, rfl, h2⟩
    rcases onNat_elim h2 with ⟨pos, rfl, h3⟩; rcases onNat_elim h3 with ⟨vinfo, rfl, h4⟩
    split at h4; · rename_i hc; cases h4; exact val_f17 sh hc.1 hc.2 ha
    · cases h4
  · rcases vs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp [g_f19] at h
    rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨at_, rfl, h2⟩
    split at h2; · rename_i hc; cases h2; exact val_f19 sh hc.1 hc.2 ha
    · cases h2
  · rcases vs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp [g_f20] at h
    rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨at_, rfl, h2⟩
    split at h2; · rename_i hc; cases h2; exact val_f20 sh hc.1 hc.2 ha
    · cases h2
  · rcases vs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp [g_f22] at h
    rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨at_, rfl, h2⟩
    split at h2; · rename_i hc; cases h2; exact val_f22 sh hc ha
    · cases h2
  · cases h

private theorem val_f21 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {at_ : Nat}
    (hat : at_ ≤ b.length) (ha : Values ds env args [.bytes b, .int at_]) :
    Value ds env (.call "f21" args) (.int (decLit b at_)) := by
  refine (Value.call (f := "f21") (by decide) (by decide) (shape_find sh d_f21 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (orcMid_ok sh)
  dsimp only [d_f21, decLit]; simp only [List.zip, List.zipWith, ← and_assoc]
  ev_nat

private theorem val_f18 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {at_ : Nat}
    (hat : at_ ≤ b.length) (hb : bytesLt256 b) (ha : Values ds env args [.bytes b, .int at_]) :
    Value ds env (.call "f18" args) (.int (decEvex b at_)) := by
  refine (Value.call (f := "f18") (by decide) (by decide) (shape_find sh d_f18 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (orcMid_ok sh)
  dsimp only [d_f18, decEvex]; simp only [List.zip, List.zipWith, ← and_assoc, ← or_assoc]
  ev_nat

private theorem val_f15 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {at_ : Nat}
    (hat : at_ ≤ b.length) (hb : bytesLt256 b) (ha : Values ds env args [.bytes b, .int at_]) :
    Value ds env (.call "f15" args) (.int (decVex b at_)) := by
  refine (Value.call (f := "f15") (by decide) (by decide) (shape_find sh d_f15 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (orcMid_ok sh)
  dsimp only [d_f15, decVex]; simp only [List.zip, List.zipWith, ← and_assoc, ← or_assoc]
  ev_nat

private theorem val_f3 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {at_ p2 pfx : Nat}
    (h1 : at_ ≤ p2) (_h2 : p2 ≤ b.length)
    (ha : Values ds env args [.bytes b, .int at_, .int p2, .int pfx]) :
    Value ds env (.call "f3" args) (.int (decLegacyAfterRex b at_ p2 pfx)) := by
  refine (Value.call (f := "f3") (by decide) (by decide) (shape_find sh d_f3 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (orcMid_ok sh)
  dsimp only [d_f3, decLegacyAfterRex]; simp only [List.zip, List.zipWith]
  ev_nat

private theorem ok_f3 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f3 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f3" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp [g_f3] at h
  rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨at_, rfl, h2⟩
  rcases onNat_elim h2 with ⟨p2, rfl, h3⟩; rcases onNat_elim h3 with ⟨pfx, rfl, h4⟩
  split at h4; · rename_i hc; cases h4; exact val_f3 sh hc.1 hc.2 ha
  · cases h4

private theorem val_f2 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {at_ p1 pp66 : Nat}
    (h1 : at_ ≤ p1) (_h2 : p1 ≤ b.length)
    (ha : Values ds env args [.bytes b, .int at_, .int p1, .int pp66]) :
    Value ds env (.call "f2" args) (.int (decLegacyAfterPp b at_ p1 pp66)) := by
  refine (Value.call (f := "f2") (by decide) (by decide) (shape_find sh d_f2 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (ext_ok (emptyOracle_ok ds) (ok_f3 sh))
  dsimp only [d_f2, decLegacyAfterPp]; simp only [List.zip, List.zipWith]
  ev_nat

private theorem ok_f2 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f2 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f2" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp [g_f2] at h
  rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨at_, rfl, h2⟩
  rcases onNat_elim h2 with ⟨p1, rfl, h3⟩; rcases onNat_elim h3 with ⟨pp66, rfl, h4⟩
  split at h4; · rename_i hc; cases h4; exact val_f2 sh hc.1 hc.2 ha
  · cases h4

private theorem val_f1 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {at_ : Nat}
    (_hat : at_ ≤ b.length) (ha : Values ds env args [.bytes b, .int at_]) :
    Value ds env (.call "f1" args) (.int (decLegacy b at_)) := by
  refine (Value.call (f := "f1") (by decide) (by decide) (shape_find sh d_f1 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (ext_ok (emptyOracle_ok ds) (ok_f2 sh))
  dsimp only [d_f1, decLegacy]; simp only [List.zip, List.zipWith]
  ev_nat

private theorem orcTop_ok {ds : List Def} (sh : Shape ds) : OracleOk ds orcTop := by
  intro f vs v _ h e a ha
  unfold orcTop at h
  split at h
  · rcases vs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp [g_f1] at h
    rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨at_, rfl, h2⟩
    split at h2; · rename_i hc; cases h2; exact val_f1 sh hc ha
    · cases h2
  · exact ok_f2 sh vs v h e a ha
  · exact ok_f3 sh vs v h e a ha
  · rcases vs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp [g_f15] at h
    rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨at_, rfl, h2⟩
    split at h2; · rename_i hc; cases h2; exact val_f15 sh hc.1 hc.2 ha
    · cases h2
  · rcases vs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp [g_f18] at h
    rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨at_, rfl, h2⟩
    split at h2; · rename_i hc; cases h2; exact val_f18 sh hc.1 hc.2 ha
    · cases h2
  · rcases vs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp [g_f21] at h
    rcases onBytes_elim h with ⟨b, rfl, h1⟩; rcases onNat_elim h1 with ⟨at_, rfl, h2⟩
    split at h2; · rename_i hc; cases h2; exact val_f21 sh hc ha
    · cases h2
  · cases h

theorem f0_gives {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {at_ : Nat}
    (hat : at_ ≤ b.length) (hb : ∀ x ∈ b, x < 256)
    (ha : Values ds env args [.bytes b, .int at_]) :
    Value ds env (.call "f0" args) (.int (decOne b at_)) := by
  have hb' : bytesLt256 b := hb
  refine (Value.call (f := "f0") (by decide) (by decide) (shape_find sh d_f0 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (orcTop_ok sh)
  dsimp only [d_f0, decOne]; simp only [List.zip, List.zipWith]
  ev_nat

/-! ## Zero-duplication transport to `X86ExecDefs` (`f0..f23` -> `f6..f29`) via `DecodeEval.Value_rename` -/

private theorem shiftDef_eq_renameDef :
    X86OneDefs.expectedDefs.all (fun d => decide (shiftDef 6 d = renameDef (shiftName 6) d)) = true := by
  decide

private theorem shiftName_safe (f : String) (hlen : f ≠ "len") (hown : !own.contains f) :
    shiftName 6 f ≠ "len" ∧ !own.contains (shiftName 6 f) := by
  unfold shiftName
  simp only [beq_self_eq_true, ↓reduceIte]
  split
  all_goals first | (constructor <;> decide) | exact ⟨hlen, hown⟩

private theorem oneDefs_findDef :
    X86OneDefs.expectedDefs.all (fun d => decide (findDef X86OneDefs.expectedDefs d.name = some d)) = true := by
  decide

private theorem findDef_mem_name : ∀ (l : List Def) (f : String) (d : Def),
    findDef l f = some d → d ∈ l ∧ d.name = f
  | [], _, _, h => by simp [findDef] at h
  | x :: xs, f, d, h => by
    unfold findDef at h
    simp only [List.find?_cons] at h
    cases heq : (x.name == f) with
    | true =>
      rw [heq] at h; injection h with h; subst h
      exact ⟨List.Mem.head _, beq_iff_eq.mp heq⟩
    | false =>
      rw [heq] at h
      have ⟨hm, hn⟩ := findDef_mem_name xs f d h
      exact ⟨List.Mem.tail _ hm, hn⟩

theorem f6_gives_shifted {ds' : List Def}
    (hsub' : ∀ d ∈ X86OneDefs.expectedDefs, findDef ds' (shiftName 6 d.name) = some (shiftDef 6 d))
    {env : List (String × Val)} {a0 a1 : SExpr} {b : List Nat} {at_ : Nat}
    (hat : at_ ≤ b.length) (hb : ∀ x ∈ b, x < 256)
    (h0 : Value ds' env a0 (.bytes b)) (h1 : Value ds' env a1 (.int at_)) :
    Value ds' env (.call "f6" (.cons a0 (.cons a1 .nil))) (.int (decOne b at_)) := by
  have sh1 : Shape X86OneDefs.expectedDefs := fun d hd =>
    of_decide_eq_true (List.all_eq_true.mp oneDefs_findDef d hd)
  have hv1 : Value X86OneDefs.expectedDefs [("x0", .bytes b), ("x1", .int at_)]
      (.call "f0" (.cons (.name "x0") (.cons (.name "x1") .nil))) (.int (decOne b at_)) :=
    f0_gives sh1 hat hb (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))
  have hsub : ∀ f d, findDef X86OneDefs.expectedDefs f = some d → f ≠ "len" → !own.contains f →
      findDef ds' (shiftName 6 f) = some (renameDef (shiftName 6) d) := by
    intro f d hfd _ _
    have ⟨hd_mem, hname⟩ := findDef_mem_name _ f d hfd
    subst hname
    have hsr : shiftDef 6 d = renameDef (shiftName 6) d :=
      of_decide_eq_true (List.all_eq_true.mp shiftDef_eq_renameDef d hd_mem)
    rw [← hsr]; exact hsub' d hd_mem
  have hv2 := Value_rename shiftName_safe hsub hv1
  have hren_eq : renameExpr (shiftName 6) (.call "f0" (.cons (.name "x0") (.cons (.name "x1") .nil))) =
      .call "f6" (.cons (.name "x0") (.cons (.name "x1") .nil)) := rfl
  rw [hren_eq] at hv2
  have hfind6 : findDef ds' "f6" = some (shiftDef 6 d_f0) :=
    hsub' d_f0 (by simp [X86OneDefs.expectedDefs])
  have hbody := (Value.call (f := "f6") (by decide) (by decide) hfind6 rfl
    (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)) _).mp hv2
  exact (Value.call (f := "f6") (by decide) (by decide) hfind6 rfl
    (.cons h0 (.cons h1 .nil)) _).mpr hbody

end X86OneBridge
