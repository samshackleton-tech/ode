import Arm64DecodeBridge

/-!
# Equation bridge for `carol_arm64_decode.acc` (`jghzchug...`, 25 canonical defs)

Proves `Arm64ExecBridge.f0_gives`: under `Arm64ExecBridge.Shape ds`, `f0(inp)`
evaluates in `Ode.Value` to `Val.bytes (Arm64TextModel.arm64DecodeVerdict inp)`.
-/

namespace Arm64ExecBridge
open Ode DecodeEval Arm64Tab Arm64TextModel Arm64ExecDefs Arm64DecodeShared

def Shape (ds : List Def) : Prop :=
  ∀ d ∈ expectedDefs, findDef ds d.name = some d

def checkShape (ds : List Def) : Bool :=
  expectedDefs.all fun d => decide (findDef ds d.name = some d)

theorem checkShape_sound {ds : List Def} (h : checkShape ds = true) : Shape ds := by
  intro d hm; unfold checkShape at h; rw [List.all_eq_true] at h
  exact of_decide_eq_true (h d hm)

private theorem shape_find {ds : List Def} (sh : Shape ds) (d : Def) (h : d ∈ expectedDefs) :
    findDef ds d.name = some d := sh d h

private theorem binop_add_n (i j : Nat) : binop "+" (.int i) (.int j) = some (.int ((i + j : Nat) : Int)) := by
  simp [binop]

private theorem binop_eq_n (i j : Nat) : binop "==" (.int i) (.int j) = some (.bool (decide (i = j))) := by
  have h : ((i : Int) == (j : Int)) = decide (i = j) := Bool.eq_iff_iff.mpr (by simp; exact Int.ofNat_inj)
  simp [binop, h]

private theorem eb_eq_true {F : Oracle} {env : List (String × Val)} {x y : SExpr} {n : Nat}
    (hx : evalBody F env x = some (.int n)) (hy : evalBody F env y = some (.int n)) :
    evalBody F env (.bin "==" x y) = some (.bool true) := by
  simpa using eb_eq hx hy

private theorem eb_ge_true {F : Oracle} {env : List (String × Val)} {x y : SExpr} {n : Nat}
    (hx : evalBody F env x = some (.int n)) (hy : evalBody F env y = some (.int n)) :
    evalBody F env (.bin ">=" x y) = some (.bool true) := by
  simpa using eb_ge hx hy

private theorem eb_ge_false {F : Oracle} {env : List (String × Val)} {x y : SExpr} {i j : Nat}
    (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) (h : i < j) :
    evalBody F env (.bin ">=" x y) = some (.bool false) := by
  rw [← decide_eq_false (Nat.not_le.mpr h)]; exact eb_ge hx hy

private theorem eb_eq_false {F : Oracle} {env : List (String × Val)} {x y : SExpr} {i j : Nat}
    (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) (hne : i ≠ j) :
    evalBody F env (.bin "==" x y) = some (.bool false) := by
  rw [← decide_eq_false hne]; exact eb_eq hx hy

private def mk1 (f : Nat → Nat) : List Val → Option Val
  | [v0] => onNat v0 fun a => some (.int (f a))
  | _ => none

private def mk2 (f : Nat → Nat → Nat) : List Val → Option Val
  | [v0, v1] => onNat v0 fun a => onNat v1 fun b => some (.int (f a b))
  | _ => none

private theorem val_f11 {ds : List Def} (sh : Shape ds) {env args} {w : Nat}
    (ha : Values ds env args [.int w]) : Value ds env (.call "f11" args) (.int (decTop11Vec w)) :=
  (Value.call (f := "f11") (by decide) (by decide) (shape_find sh d_f11 (by simp [expectedDefs])) rfl ha _).mpr
    (evalBody_sound (emptyOracle_ok ds) (eval_decTop11Vec emptyOracle w))

private theorem val_f12 {ds : List Def} (sh : Shape ds) {env args} {w : Nat}
    (ha : Values ds env args [.int w]) : Value ds env (.call "f12" args) (.int (decTop11Gpr w)) :=
  (Value.call (f := "f12") (by decide) (by decide) (shape_find sh d_f12 (by simp [expectedDefs])) rfl ha _).mpr
    (evalBody_sound (emptyOracle_ok ds) (eval_decTop11Gpr emptyOracle w))

private theorem val_f13 {ds : List Def} (sh : Shape ds) {env args} {w : Nat}
    (ha : Values ds env args [.int w]) : Value ds env (.call "f13" args) (.int (decTop10 w)) :=
  (Value.call (f := "f13") (by decide) (by decide) (shape_find sh d_f13 (by simp [expectedDefs])) rfl ha _).mpr
    (evalBody_sound (emptyOracle_ok ds) (eval_decTop10 emptyOracle w))

private theorem val_f14 {ds : List Def} (sh : Shape ds) {env args} {w : Nat}
    (ha : Values ds env args [.int w]) : Value ds env (.call "f14" args) (.int (decFixedBranch w)) :=
  (Value.call (f := "f14") (by decide) (by decide) (shape_find sh d_f14 (by simp [expectedDefs])) rfl ha _).mpr
    (evalBody_sound (emptyOracle_ok ds) (eval_decFixedBranch emptyOracle w))

private theorem val_f16 {ds : List Def} (sh : Shape ds) {env args} {op : Nat}
    (ha : Values ds env args [.int op]) : Value ds env (.call "f16" args) (.int (decNeeds op)) :=
  (Value.call (f := "f16") (by decide) (by decide) (shape_find sh d_f16 (by simp [expectedDefs])) rfl ha _).mpr
    (evalBody_sound (emptyOracle_ok ds) (eval_decNeeds emptyOracle op))

private theorem val_f15 {ds : List Def} (sh : Shape ds) {env args} {nd allow : Nat}
    (ha : Values ds env args [.int nd, .int allow]) : Value ds env (.call "f15" args) (.int (needsAllowed nd allow)) :=
  (Value.call (f := "f15") (by decide) (by decide) (shape_find sh d_f15 (by simp [expectedDefs])) rfl ha _).mpr
    (evalBody_sound (emptyOracle_ok ds) (eval_needsAllowed emptyOracle nd allow))

private theorem val_f7 {ds : List Def} (sh : Shape ds) {env args} {w op k n : Nat} (hkn : k ≤ n)
    (ha : Values ds env args [.int w, .int op, .int k, .int n]) :
    Value ds env (.call "f7" args) (.int (branchTargetOk w op k n)) :=
  (Value.call (f := "f7") (by decide) (by decide) (shape_find sh d_f7 (by simp [expectedDefs])) rfl ha _).mpr
    (evalBody_sound (emptyOracle_ok ds) (eval_branchTargetOk emptyOracle w op k n hkn))

private theorem val_f10 {ds : List Def} (sh : Shape ds) {env args} {w : Nat}
    (ha : Values ds env args [.int w]) : Value ds env (.call "f10" args) (.int (decOpcode w)) := by
  refine (Value.call (f := "f10") (by decide) (by decide) (shape_find sh d_f10 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F : Oracle := ext (ext (ext (ext emptyOracle "f11" (mk1 decTop11Vec)) "f12" (mk1 decTop11Gpr)) "f13" (mk1 decTop10)) "f14" (mk1 decFixedBranch)
  have hF : OracleOk ds F :=
    ext_ok (ext_ok (ext_ok (ext_ok (emptyOracle_ok ds)
      (fun vs v h e a ha => by rcases vs with _ | ⟨x, _ | _⟩ <;> simp [mk1] at h; rcases onNat_elim h with ⟨n, rfl, h⟩; cases h; exact val_f11 sh ha))
      (fun vs v h e a ha => by rcases vs with _ | ⟨x, _ | _⟩ <;> simp [mk1] at h; rcases onNat_elim h with ⟨n, rfl, h⟩; cases h; exact val_f12 sh ha))
      (fun vs v h e a ha => by rcases vs with _ | ⟨x, _ | _⟩ <;> simp [mk1] at h; rcases onNat_elim h with ⟨n, rfl, h⟩; cases h; exact val_f13 sh ha))
      (fun vs v h e a ha => by rcases vs with _ | ⟨x, _ | _⟩ <;> simp [mk1] at h; rcases onNat_elim h with ⟨n, rfl, h⟩; cases h; exact val_f14 sh ha)
  apply evalBody_sound hF
  let e : List (String × Val) := [("a0", .int w)]
  have ha0 : evalBody F e (.name "a0") = some (.int w) := rfl
  have hf14 : evalBody F e (.call "f14" (.cons (.name "a0") .nil)) = some (.int (decFixedBranch w)) :=
    eb_call (f := "f14") (by decide) (eb_cons ha0 eb_nil) (by simp [F, ext, mk1, onNat_eq])
  have hf13 : evalBody F e (.call "f13" (.cons (.name "a0") .nil)) = some (.int (decTop10 w)) :=
    eb_call (f := "f13") (by decide) (eb_cons ha0 eb_nil) (by simp [F, ext, mk1, onNat_eq])
  have hf12 : evalBody F e (.call "f12" (.cons (.name "a0") .nil)) = some (.int (decTop11Gpr w)) :=
    eb_call (f := "f12") (by decide) (eb_cons ha0 eb_nil) (by simp [F, ext, mk1, onNat_eq])
  have hf11 : evalBody F e (.call "f11" (.cons (.name "a0") .nil)) = some (.int (decTop11Vec w)) :=
    eb_call (f := "f11") (by decide) (eb_cons ha0 eb_nil) (by simp [F, ext, mk1, onNat_eq])
  dsimp only [d_f10, decOpcode]
  exact eb_ite_nat (eb_ne hf14 (eb_num 0)) (fun _ => hf14)
    (fun _ => eb_ite_nat (eb_ne hf13 (eb_num 0)) (fun _ => hf13)
      (fun _ => eb_ite_nat (eb_ne hf12 (eb_num 0)) (fun _ => hf12) (fun _ => hf11)))

/-! ## Byte readers `f9`, `f8`, `f17` + reusable Oracle handlers -/

private theorem val_f9 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {off : Nat}
    (hbd : off + 2 ≤ b.length) (ha : Values ds env args [.bytes b, .int off]) :
    Value ds env (.call "f9" args) (.int (rdU16 b off)) := by
  refine (Value.call (f := "f9") (by decide) (by decide) (shape_find sh d_f9 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (emptyOracle_ok ds)
  let e : List (String × Val) := [("a0", .bytes b), ("a1", .int off)]
  have hb : evalBody emptyOracle e (.name "a0") = some (.bytes b) := rfl
  have ho : evalBody emptyOracle e (.name "a1") = some (.int off) := rfl
  exact eb_add (eb_idx hb ho (by omega)) (eb_mul (eb_num 256) (eb_idx hb (eb_add ho (eb_num 1)) (by omega)))

private def g_f9 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun o => if o + 2 ≤ b.length then some (.int (rdU16 b o)) else none
  | _ => none

private theorem ok_f9 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f9 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f9" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [g_f9] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨o0, rfl, h2⟩
  split at h2
  · rename_i hc; cases h2; exact val_f9 sh hc ha
  · cases h2

private theorem val_f8 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {off : Nat}
    (hbd : off + 4 ≤ b.length) (ha : Values ds env args [.bytes b, .int off]) :
    Value ds env (.call "f8" args) (.int (rdU32 b off)) := by
  refine (Value.call (f := "f8") (by decide) (by decide) (shape_find sh d_f8 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F := ext emptyOracle "f9" g_f9
  apply evalBody_sound (ext_ok (emptyOracle_ok ds) (ok_f9 sh))
  let e : List (String × Val) := [("a0", .bytes b), ("a1", .int off)]
  have hb : evalBody F e (.name "a0") = some (.bytes b) := rfl
  have ho : evalBody F e (.name "a1") = some (.int off) := rfl
  exact eb_add
    (eb_call (f := "f9") (by decide) (eb_cons hb (eb_cons ho eb_nil))
      (by simp only [ext, g_f9, ↓reduceIte, onBytes_eq, onNat_eq, show off + 2 ≤ b.length by omega]))
    (eb_mul (eb_num 65536) (eb_call (f := "f9") (by decide) (eb_cons hb (eb_cons (eb_add ho (eb_num 2)) eb_nil))
      (by simp only [ext, g_f9, ↓reduceIte, onBytes_eq, onNat_eq, show off + 2 + 2 ≤ b.length by omega])))

private def g_f8 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun o => if o + 4 ≤ b.length then some (.int (rdU32 b o)) else none
  | _ => none

private theorem ok_f8 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f8 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f8" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [g_f8] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨o0, rfl, h2⟩
  split at h2
  · rename_i hc; cases h2; exact val_f8 sh hc ha
  · cases h2

private theorem val_f17 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {off : Nat}
    (hbd : off + 8 ≤ b.length) (ha : Values ds env args [.bytes b, .int off]) :
    Value ds env (.call "f17" args) (.int (rdU64 b off)) := by
  refine (Value.call (f := "f17") (by decide) (by decide) (shape_find sh d_f17 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F := ext emptyOracle "f8" g_f8
  apply evalBody_sound (ext_ok (emptyOracle_ok ds) (ok_f8 sh))
  let e : List (String × Val) := [("a0", .bytes b), ("a1", .int off)]
  have hb : evalBody F e (.name "a0") = some (.bytes b) := rfl
  have ho : evalBody F e (.name "a1") = some (.int off) := rfl
  exact eb_add
    (eb_call (f := "f8") (by decide) (eb_cons hb (eb_cons ho eb_nil))
      (by simp only [ext, g_f8, ↓reduceIte, onBytes_eq, onNat_eq, show off + 4 ≤ b.length by omega]))
    (eb_mul (eb_num 4294967296) (eb_call (f := "f8") (by decide) (eb_cons hb (eb_cons (eb_add ho (eb_num 4)) eb_nil))
      (by simp only [ext, g_f8, ↓reduceIte, onBytes_eq, onNat_eq, show off + 4 + 4 ≤ b.length by omega])))

private def g_f17 : List Val → Option Val
  | [v0, v1] => onBytes v0 fun b => onNat v1 fun o => if o + 8 ≤ b.length then some (.int (rdU64 b o)) else none
  | _ => none

private theorem ok_f17 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f17 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f17" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [g_f17] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨o0, rfl, h2⟩
  split at h2
  · rename_i hc; cases h2; exact val_f17 sh hc ha
  · cases h2

/-! ## Section name & executable-section helpers `f20`, `f21`, `f19`, `f24`, `f23`, `f22`, `f18` -/

private theorem val_f20 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {p e0 : Nat}
    (hpe : p ≤ e0) (he : e0 ≤ b.length) (ha : Values ds env args [.bytes b, .int p, .int e0]) :
    Value ds env (.call "f20" args) (.int (isTextName b p e0)) := by
  refine (Value.call (f := "f20") (by decide) (by decide) (shape_find sh d_f20 (by simp [expectedDefs])) rfl ha _).mpr ?_
  apply evalBody_sound (emptyOracle_ok ds)
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int p), ("a2", .int e0)]
  have hb : evalBody emptyOracle ev (.name "a0") = some (.bytes b) := rfl
  have hp : evalBody emptyOracle ev (.name "a1") = some (.int p) := rfl
  have hev : evalBody emptyOracle ev (.name "a2") = some (.int e0) := rfl
  dsimp only [d_f20, isTextName]
  refine eb_ite_nat_r
    (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop (eb_and_prop
      (eb_eq (eb_sub hev hp hpe) (eb_num 5))
      (fun h => eb_eq (eb_idx hb hp (by omega)) (eb_num 46)))
      (fun h => eb_eq (eb_idx hb (eb_add hp (eb_num 1)) (by omega)) (eb_num 116)))
      (fun h => eb_eq (eb_idx hb (eb_add hp (eb_num 2)) (by omega)) (eb_num 101)))
      (fun h => eb_eq (eb_idx hb (eb_add hp (eb_num 3)) (by omega)) (eb_num 120)))
      (fun h => eb_eq (eb_idx hb (eb_add hp (eb_num 4)) (by omega)) (eb_num 116)))
    (by simp [and_assoc]) (fun _ => eb_num 1) (fun _ => eb_num 0)

private def g_f20 : List Val → Option Val
  | [v0, v1, v2] => onBytes v0 fun b => onNat v1 fun p => onNat v2 fun e0 =>
      if p ≤ e0 ∧ e0 ≤ b.length then some (.int (isTextName b p e0)) else none
  | _ => none

private theorem ok_f20 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f20 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f20" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp [g_f20] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨p0, rfl, h2⟩; rcases onNat_elim h2 with ⟨e0, rfl, h3⟩
  split at h3
  · rename_i hc; cases h3; exact val_f20 sh hc.1 hc.2 ha
  · cases h3

private theorem val_f21 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {pos lim : Nat}
    (hpl : pos ≤ lim) (hl : lim ≤ b.length) (ha : Values ds env args [.bytes b, .int pos, .int lim]) :
    Value ds env (.call "f21" args) (.int (cstrEnd b pos lim)) := by
  refine (Value.call (f := "f21") (by decide) (by decide) (shape_find sh d_f21 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int pos), ("a2", .int lim)]
  by_cases heq : pos = lim
  · subst heq
    have hc : cstrEnd b pos pos = pos := by unfold cstrEnd; simp
    rw [hc]
    exact evalBody_sound (emptyOracle_ok ds) (eb_ite_true (eb_ge_true (rfl : evalBody emptyOracle ev (.name "a1") = some (.int pos)) (rfl : evalBody emptyOracle ev (.name "a2") = some (.int pos))) rfl)
  · have hlt : pos < lim := by omega
    by_cases hz : b.getD pos 0 = 0
    · have hc : cstrEnd b pos lim = pos := by unfold cstrEnd; simp only [show ¬(pos ≥ lim) by omega, hz, ↓reduceIte]
      rw [hc]
      have hidx : evalBody emptyOracle ev (.index (.name "a0") (.name "a1")) = some (.int 0) := by
        have := eb_idx (F := emptyOracle) (env := ev) (rfl : evalBody emptyOracle ev (.name "a0") = some (.bytes b)) (rfl : evalBody emptyOracle ev (.name "a1") = some (.int pos)) (by omega)
        rwa [hz] at this
      exact evalBody_sound (emptyOracle_ok ds)
        (eb_ite_false (eb_ge_false (rfl : evalBody emptyOracle ev (.name "a1") = some (.int pos)) (rfl : evalBody emptyOracle ev (.name "a2") = some (.int lim)) hlt)
          (eb_ite_true (eb_eq_true hidx (eb_num 0)) rfl))
    · have hc : cstrEnd b pos lim = cstrEnd b (pos + 1) lim := by
        conv => lhs; unfold cstrEnd; simp only [show ¬(pos ≥ lim) by omega, hz, ↓reduceIte]
      rw [hc]
      have h1 := evalBody_sound (emptyOracle_ok ds) (eb_ge_false (F := emptyOracle) (env := ev) (rfl : evalBody emptyOracle ev (.name "a1") = some (.int pos)) (rfl : evalBody emptyOracle ev (.name "a2") = some (.int lim)) hlt)
      have h2 := evalBody_sound (emptyOracle_ok ds) (eb_eq_false (eb_idx (F := emptyOracle) (env := ev) (rfl : evalBody emptyOracle ev (.name "a0") = some (.bytes b)) (rfl : evalBody emptyOracle ev (.name "a1") = some (.int pos)) (by omega)) (eb_num 0) hz)
      exact (Value.ifx h1 _).mpr ((Value.ifx h2 _).mpr (val_f21 sh (by omega) hl
        (.cons (Value.name rfl) (.cons (evalBody_sound (emptyOracle_ok ds) (eb_add (rfl : evalBody emptyOracle ev (.name "a1") = _) (eb_num 1))) (.cons (Value.name rfl) .nil)))))
termination_by lim - pos

private def g_f21 : List Val → Option Val
  | [v0, v1, v2] => onBytes v0 fun b => onNat v1 fun p => onNat v2 fun l =>
      if p ≤ l ∧ l ≤ b.length then some (.int (cstrEnd b p l)) else none
  | _ => none

private theorem ok_f21 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f21 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f21" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp [g_f21] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨p0, rfl, h2⟩; rcases onNat_elim h2 with ⟨l0, rfl, h3⟩
  split at h3
  · rename_i hc; cases h3; exact val_f21 sh hc.1 hc.2 ha
  · cases h3

private theorem val_f19 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    {base shoff stOff stEnd i : Nat}
    (hb1 : base + shoff + 64 * i + 4 ≤ b.length)
    (hb2 : stOff ≤ stEnd) (hb3 : base + stEnd ≤ b.length)
    (ha : Values ds env args [.bytes b, .int base, .int shoff, .int stOff, .int stEnd, .int i]) :
    Value ds env (.call "f19" args) (.int (secIsText b base shoff stOff stEnd i)) := by
  refine (Value.call (f := "f19") (by decide) (by decide) (shape_find sh d_f19 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F := ext (ext (ext emptyOracle "f8" g_f8) "f20" g_f20) "f21" g_f21
  apply evalBody_sound (ext_ok (ext_ok (ext_ok (emptyOracle_ok ds) (ok_f8 sh)) (ok_f20 sh)) (ok_f21 sh))
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int base), ("a2", .int shoff),
    ("a3", .int stOff), ("a4", .int stEnd), ("a5", .int i)]
  have ha0 : evalBody F ev (.name "a0") = some (.bytes b) := rfl
  have ha1 : evalBody F ev (.name "a1") = some (.int base) := rfl
  have ha2 : evalBody F ev (.name "a2") = some (.int shoff) := rfl
  have ha3 : evalBody F ev (.name "a3") = some (.int stOff) := rfl
  have ha4 : evalBody F ev (.name "a4") = some (.int stEnd) := rfl
  have ha5 : evalBody F ev (.name "a5") = some (.int i) := rfl
  have hnm : evalBody F ev (.call "f8" (.cons (.name "a0") (.cons (.bin "+" (.bin "+" (.name "a1") (.name "a2")) (.bin "*" (.num 64) (.name "a5"))) .nil))) =
      some (.int (rdU32 b (base + shoff + 64 * i))) :=
    eb_call (f := "f8") (by decide) (eb_cons ha0 (eb_cons (eb_add (eb_add ha1 ha2) (eb_mul (eb_num 64) ha5)) eb_nil))
      (by simp only [F, ext, show ("f8" : String) ≠ "f21" by decide, show ("f8" : String) ≠ "f20" by decide, ↓reduceIte, g_f8, onBytes_eq, onNat_eq, hb1])
  dsimp only [d_f19, secIsText]
  refine eb_ite_nat (eb_ge hnm (eb_sub ha4 ha3 hb2)) (fun _ => eb_num 0) (fun hlt => ?_)
  have hnp := eb_add (eb_add ha1 ha3) hnm
  have hend := eb_add ha1 ha4
  have hne := eb_call (f := "f21") (val := .int (cstrEnd b (base + stOff + rdU32 b (base + shoff + 64 * i)) (base + stEnd)))
    (by decide) (eb_cons ha0 (eb_cons hnp (eb_cons hend eb_nil)))
    (by simp only [F, ext, ↓reduceIte, g_f21, onBytes_eq, onNat_eq, show base + stOff + rdU32 b (base + shoff + 64 * i) ≤ base + stEnd by omega, hb3, and_self])
  refine eb_ite_nat (eb_or_prop (eb_lt hne hnp) (fun _ => eb_ge hne hend)) (fun _ => eb_num 0) (fun hok => ?_)
  exact eb_call (f := "f20") (by decide) (eb_cons ha0 (eb_cons hnp (eb_cons hne eb_nil)))
    (by simp only [ext, show ("f20" : String) ≠ "f21" by decide, ↓reduceIte, g_f20, onBytes_eq, onNat_eq,
      show base + stOff + rdU32 b (base + shoff + 64 * i) ≤ cstrEnd b (base + stOff + rdU32 b (base + shoff + 64 * i)) (base + stEnd) by omega,
      show cstrEnd b (base + stOff + rdU32 b (base + shoff + 64 * i)) (base + stEnd) ≤ b.length by omega, and_self])

private def g_f19 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5] =>
      onBytes v0 fun b => onNat v1 fun base => onNat v2 fun shoff =>
      onNat v3 fun stOff => onNat v4 fun stEnd => onNat v5 fun i =>
        if base + shoff + 64 * i + 4 ≤ b.length ∧ stOff ≤ stEnd ∧ base + stEnd ≤ b.length
        then some (.int (secIsText b base shoff stOff stEnd i)) else none
  | _ => none

private theorem ok_f19 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f19 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f19" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨w, _ | ⟨i0, _ | _⟩⟩⟩⟩⟩⟩ <;> simp [g_f19] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨ba, rfl, h2⟩
  rcases onNat_elim h2 with ⟨so, rfl, h3⟩; rcases onNat_elim h3 with ⟨s0, rfl, h4⟩
  rcases onNat_elim h4 with ⟨s1, rfl, h5⟩; rcases onNat_elim h5 with ⟨ii, rfl, h6⟩
  split at h6
  · rename_i hc; cases h6; exact val_f19 sh hc.1 hc.2.1 hc.2.2 ha
  · cases h6

private theorem val_f24 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    {base shoff stOff stEnd i : Nat}
    (hb1 : base + shoff + 64 * i + 16 ≤ b.length)
    (hb2 : stOff ≤ stEnd) (hb3 : base + stEnd ≤ b.length)
    (ha : Values ds env args [.bytes b, .int base, .int shoff, .int stOff, .int stEnd, .int i]) :
    Value ds env (.call "f24" args) (.int (secExecOkOne b base shoff stOff stEnd i)) := by
  refine (Value.call (f := "f24") (by decide) (by decide) (shape_find sh d_f24 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F := ext (ext emptyOracle "f17" g_f17) "f19" g_f19
  apply evalBody_sound (ext_ok (ext_ok (emptyOracle_ok ds) (ok_f17 sh)) (ok_f19 sh))
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int base), ("a2", .int shoff),
    ("a3", .int stOff), ("a4", .int stEnd), ("a5", .int i)]
  have ha0 : evalBody F ev (.name "a0") = some (.bytes b) := rfl
  have ha1 : evalBody F ev (.name "a1") = some (.int base) := rfl
  have ha2 : evalBody F ev (.name "a2") = some (.int shoff) := rfl
  have ha3 : evalBody F ev (.name "a3") = some (.int stOff) := rfl
  have ha4 : evalBody F ev (.name "a4") = some (.int stEnd) := rfl
  have ha5 : evalBody F ev (.name "a5") = some (.int i) := rfl
  have hfl := eb_call (f := "f17") (val := .int (rdU64 b (base + shoff + 64 * i + 8))) (by decide)
    (eb_cons ha0 (eb_cons (eb_add (eb_add (eb_add ha1 ha2) (eb_mul (eb_num 64) ha5)) (eb_num 8)) eb_nil))
    (by simp only [F, ext, show ("f17" : String) ≠ "f19" by decide, ↓reduceIte, g_f17, onBytes_eq, onNat_eq, show base + shoff + 64 * i + 8 + 8 ≤ b.length by omega])
  dsimp only [d_f24, secExecOkOne]
  refine eb_ite_nat (eb_eq (eb_mod (eb_div hfl (eb_num 4) (by decide)) (eb_num 2) (by decide)) (eb_num 1))
    (fun _ => eb_call (f := "f19") (by decide) (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 eb_nil))))))
      (by simp only [ext, ↓reduceIte, g_f19, onBytes_eq, onNat_eq, show base + shoff + 64 * i + 4 ≤ b.length by omega, hb2, hb3, and_self]))
    (fun _ => eb_num 1)

private theorem val_f23 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    {base shoff shnum stOff stEnd i : Nat}
    (hi : i ≤ shnum) (hb1 : base + shoff + 64 * shnum ≤ b.length)
    (hb2 : stOff ≤ stEnd) (hb3 : base + stEnd ≤ b.length)
    (ha : Values ds env args [.bytes b, .int base, .int shoff, .int shnum, .int stOff, .int stEnd, .int i]) :
    Value ds env (.call "f23" args) (.int (allSecExecOk b base shoff shnum stOff stEnd i)) := by
  refine (Value.call (f := "f23") (by decide) (by decide) (shape_find sh d_f23 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int base), ("a2", .int shoff),
    ("a3", .int shnum), ("a4", .int stOff), ("a5", .int stEnd), ("a6", .int i)]
  by_cases heq : i = shnum
  · subst heq
    have h0 : allSecExecOk b base shoff i stOff stEnd i = 1 := by unfold allSecExecOk; simp
    rw [h0]
    exact evalBody_sound (emptyOracle_ok ds) (eb_ite_true (eb_ge_true (rfl : evalBody emptyOracle ev (.name "a6") = some (.int i)) (rfl : evalBody emptyOracle ev (.name "a3") = some (.int i))) (eb_num 1))
  · have hlt : i < shnum := by omega
    have hcond := evalBody_sound (emptyOracle_ok ds) (eb_ge_false (F := emptyOracle) (env := ev) (rfl : evalBody emptyOracle ev (.name "a6") = some (.int i)) (rfl : evalBody emptyOracle ev (.name "a3") = some (.int shnum)) hlt)
    have hone := val_f24 sh (show base + shoff + 64 * i + 16 ≤ b.length by omega) hb2 hb3
      (env := ev) (args := .cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a4") (.cons (.name "a5") (.cons (.name "a6") .nil))))))
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))))))
    have h1eq : Value ds ev (.bin "==" (.call "f24" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a4") (.cons (.name "a5") (.cons (.name "a6") .nil))))))) (.num 1))
        (.bool (decide (secExecOkOne b base shoff stOff stEnd i = 1))) :=
      Value.bin hone (Value.num (by omega)) (binop_eq_n _ 1)
    conv => rhs; unfold allSecExecOk
    simp only [show ¬(i ≥ shnum) by omega, ↓reduceIte]
    refine (Value.ifx hcond _).mpr ((Value.ifx h1eq _).mpr ?_)
    by_cases hok : secExecOkOne b base shoff stOff stEnd i = 1
    · simp only [hok, decide_true, ↓reduceIte]
      exact val_f23 sh (by omega) hb1 hb2 hb3
        (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl)
          (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (evalBody_sound (emptyOracle_ok ds) (eb_add (rfl : evalBody emptyOracle ev (.name "a6") = _) (eb_num 1))) .nil)))))))
    · simp only [hok, decide_false, ↓reduceIte]; exact Value.num (by omega)
termination_by shnum - i

private theorem val_f22 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    {base shoff shnum stOff stEnd i : Nat}
    (hi : i ≤ shnum) (hb1 : base + shoff + 64 * shnum ≤ b.length)
    (hb2 : stOff ≤ stEnd) (hb3 : base + stEnd ≤ b.length)
    (ha : Values ds env args [.bytes b, .int base, .int shoff, .int shnum, .int stOff, .int stEnd, .int i]) :
    Value ds env (.call "f22" args) (.int (countTextSecs b base shoff shnum stOff stEnd i)) := by
  refine (Value.call (f := "f22") (by decide) (by decide) (shape_find sh d_f22 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int base), ("a2", .int shoff),
    ("a3", .int shnum), ("a4", .int stOff), ("a5", .int stEnd), ("a6", .int i)]
  by_cases heq : i = shnum
  · subst heq
    have h0 : countTextSecs b base shoff i stOff stEnd i = 0 := by unfold countTextSecs; simp
    rw [h0]
    exact evalBody_sound (emptyOracle_ok ds) (eb_ite_true (eb_ge_true (rfl : evalBody emptyOracle ev (.name "a6") = some (.int i)) (rfl : evalBody emptyOracle ev (.name "a3") = some (.int i))) (eb_num 0))
  · have hlt : i < shnum := by omega
    have hcond := evalBody_sound (emptyOracle_ok ds) (eb_ge_false (F := emptyOracle) (env := ev) (rfl : evalBody emptyOracle ev (.name "a6") = some (.int i)) (rfl : evalBody emptyOracle ev (.name "a3") = some (.int shnum)) hlt)
    have hone := val_f19 sh (show base + shoff + 64 * i + 4 ≤ b.length by omega) hb2 hb3
      (env := ev) (args := .cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a4") (.cons (.name "a5") (.cons (.name "a6") .nil))))))
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))))))
    have hrest := val_f22 sh (by omega) hb1 hb2 hb3
      (env := ev) (args := .cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a3") (.cons (.name "a4") (.cons (.name "a5") (.cons (.bin "+" (.name "a6") (.num 1)) .nil)))))))
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl)
        (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (evalBody_sound (emptyOracle_ok ds) (eb_add (rfl : evalBody emptyOracle ev (.name "a6") = _) (eb_num 1))) .nil)))))))
    conv => rhs; unfold countTextSecs
    simp only [show ¬(i ≥ shnum) by omega, ↓reduceIte]
    exact (Value.ifx hcond _).mpr (Value.bin hone hrest (binop_add_n _ _))
termination_by shnum - i

private theorem val_f18 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    {base shoff shnum stOff stEnd i : Nat}
    (hi : i ≤ shnum) (hb1 : base + shoff + 64 * shnum ≤ b.length)
    (hb2 : stOff ≤ stEnd) (hb3 : base + stEnd ≤ b.length)
    (ha : Values ds env args [.bytes b, .int base, .int shoff, .int shnum, .int stOff, .int stEnd, .int i]) :
    Value ds env (.call "f18" args) (.int (findTextSec b base shoff shnum stOff stEnd i)) := by
  refine (Value.call (f := "f18") (by decide) (by decide) (shape_find sh d_f18 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int base), ("a2", .int shoff),
    ("a3", .int shnum), ("a4", .int stOff), ("a5", .int stEnd), ("a6", .int i)]
  by_cases heq : i = shnum
  · subst heq
    have h0 : findTextSec b base shoff i stOff stEnd i = i := by unfold findTextSec; simp
    rw [h0]
    exact evalBody_sound (emptyOracle_ok ds) (eb_ite_true (eb_ge_true (rfl : evalBody emptyOracle ev (.name "a6") = some (.int i)) (rfl : evalBody emptyOracle ev (.name "a3") = some (.int i))) rfl)
  · have hlt : i < shnum := by omega
    have hcond := evalBody_sound (emptyOracle_ok ds) (eb_ge_false (F := emptyOracle) (env := ev) (rfl : evalBody emptyOracle ev (.name "a6") = some (.int i)) (rfl : evalBody emptyOracle ev (.name "a3") = some (.int shnum)) hlt)
    have hone := val_f19 sh (show base + shoff + 64 * i + 4 ≤ b.length by omega) hb2 hb3
      (env := ev) (args := .cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a4") (.cons (.name "a5") (.cons (.name "a6") .nil))))))
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))))))
    have h1eq : Value ds ev (.bin "==" (.call "f19" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a4") (.cons (.name "a5") (.cons (.name "a6") .nil))))))) (.num 1))
        (.bool (decide (secIsText b base shoff stOff stEnd i = 1))) :=
      Value.bin hone (Value.num (by omega)) (binop_eq_n _ 1)
    conv => rhs; unfold findTextSec
    simp only [show ¬(i ≥ shnum) by omega, ↓reduceIte]
    refine (Value.ifx hcond _).mpr ((Value.ifx h1eq _).mpr ?_)
    by_cases hok : secIsText b base shoff stOff stEnd i = 1
    · simp only [hok, decide_true, ↓reduceIte]; exact Value.name rfl
    · simp only [hok, decide_false, ↓reduceIte]
      exact val_f18 sh (by omega) hb1 hb2 hb3
        (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl)
          (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (evalBody_sound (emptyOracle_ok ds) (eb_add (rfl : evalBody emptyOracle ev (.name "a6") = _) (eb_num 1))) .nil)))))))
termination_by shnum - i

/-! ## Instruction loop `f6` and `f5` -/

private def g_f7 : List Val → Option Val
  | [v0, v1, v2, v3] => onNat v0 fun w => onNat v1 fun op => onNat v2 fun k => onNat v3 fun n =>
      if k ≤ n then some (.int (branchTargetOk w op k n)) else none
  | _ => none

private theorem ok_f7 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f7 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f7" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | _⟩⟩⟩⟩ <;> simp [g_f7] at h
  rcases onNat_elim h with ⟨w0, rfl, h1⟩; rcases onNat_elim h1 with ⟨o0, rfl, h2⟩
  rcases onNat_elim h2 with ⟨k0, rfl, h3⟩; rcases onNat_elim h3 with ⟨n0, rfl, h4⟩
  split at h4
  · rename_i hc; cases h4; exact val_f7 sh hc ha
  · cases h4

private theorem val_f6 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    {tbase nInsns allow k : Nat}
    (hkn : k ≤ nInsns) (hbd : tbase + 4 * k + 4 ≤ b.length)
    (ha : Values ds env args [.bytes b, .int tbase, .int nInsns, .int allow, .int k]) :
    Value ds env (.call "f6" args) (.int (insnOkAt b tbase nInsns allow k)) := by
  refine (Value.call (f := "f6") (by decide) (by decide) (shape_find sh d_f6 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F := ext (ext (ext (ext (ext emptyOracle "f8" g_f8) "f10" (mk1 decOpcode)) "f16" (mk1 decNeeds)) "f15" (mk2 needsAllowed)) "f7" g_f7
  have hF : OracleOk ds F :=
    ext_ok (ext_ok (ext_ok (ext_ok (ext_ok (emptyOracle_ok ds) (ok_f8 sh))
      (fun vs v h e a ha => by rcases vs with _ | ⟨x, _ | _⟩ <;> simp [mk1] at h; rcases onNat_elim h with ⟨n, rfl, h⟩; cases h; exact val_f10 sh ha))
      (fun vs v h e a ha => by rcases vs with _ | ⟨x, _ | _⟩ <;> simp [mk1] at h; rcases onNat_elim h with ⟨n, rfl, h⟩; cases h; exact val_f16 sh ha))
      (fun vs v h e a ha => by rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [mk2] at h; rcases onNat_elim h with ⟨n, rfl, h1⟩; rcases onNat_elim h1 with ⟨m, rfl, h2⟩; cases h2; exact val_f15 sh ha))
      (ok_f7 sh)
  apply evalBody_sound hF
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int tbase), ("a2", .int nInsns), ("a3", .int allow), ("a4", .int k)]
  have ha0 : evalBody F ev (.name "a0") = some (.bytes b) := rfl
  have ha1 : evalBody F ev (.name "a1") = some (.int tbase) := rfl
  have ha2 : evalBody F ev (.name "a2") = some (.int nInsns) := rfl
  have ha3 : evalBody F ev (.name "a3") = some (.int allow) := rfl
  have ha4 : evalBody F ev (.name "a4") = some (.int k) := rfl
  have hw := eb_call (f := "f8") (val := .int (rdU32 b (tbase + 4 * k))) (by decide)
    (eb_cons ha0 (eb_cons (eb_add ha1 (eb_mul (eb_num 4) ha4)) eb_nil))
    (by simp only [F, ext, show ("f8" : String) ≠ "f7" by decide, show ("f8" : String) ≠ "f15" by decide,
      show ("f8" : String) ≠ "f16" by decide, show ("f8" : String) ≠ "f10" by decide, ↓reduceIte, g_f8, onBytes_eq, onNat_eq, hbd])
  have hop := eb_call (f := "f10") (val := .int (decOpcode (rdU32 b (tbase + 4 * k)))) (by decide)
    (eb_cons hw eb_nil)
    (by simp only [F, ext, show ("f10" : String) ≠ "f7" by decide, show ("f10" : String) ≠ "f15" by decide,
      show ("f10" : String) ≠ "f16" by decide, ↓reduceIte, mk1, onNat_eq])
  have hnd := eb_call (f := "f16") (val := .int (decNeeds (decOpcode (rdU32 b (tbase + 4 * k))))) (by decide)
    (eb_cons hop eb_nil)
    (by simp only [F, ext, show ("f16" : String) ≠ "f7" by decide, show ("f16" : String) ≠ "f15" by decide, ↓reduceIte, mk1, onNat_eq])
  have hal := eb_call (f := "f15") (val := .int (needsAllowed (decNeeds (decOpcode (rdU32 b (tbase + 4 * k)))) allow)) (by decide)
    (eb_cons hnd (eb_cons ha3 eb_nil))
    (by simp only [F, ext, show ("f15" : String) ≠ "f7" by decide, ↓reduceIte, mk2, onNat_eq])
  dsimp only [d_f6, insnOkAt]
  exact eb_ite_nat (eb_eq hop (eb_num 0)) (fun _ => eb_num 0)
    (fun _ => eb_ite_nat (eb_eq hal (eb_num 0)) (fun _ => eb_num 0)
      (fun _ => eb_call (f := "f7") (by decide) (eb_cons hw (eb_cons hop (eb_cons ha4 (eb_cons ha2 eb_nil))))
        (by simp only [F, ext, ↓reduceIte, g_f7, onNat_eq, hkn])))

private theorem val_f5 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    {tbase nInsns allow k : Nat}
    (hkn : k ≤ nInsns) (hbd : tbase + 4 * nInsns ≤ b.length)
    (ha : Values ds env args [.bytes b, .int tbase, .int nInsns, .int allow, .int k]) :
    Value ds env (.call "f5" args) (.int (allInsnsOk b tbase nInsns allow k)) := by
  refine (Value.call (f := "f5") (by decide) (by decide) (shape_find sh d_f5 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int tbase), ("a2", .int nInsns), ("a3", .int allow), ("a4", .int k)]
  by_cases heq : k = nInsns
  · subst heq
    have h0 : allInsnsOk b tbase k allow k = 1 := by unfold allInsnsOk; simp
    rw [h0]
    exact evalBody_sound (emptyOracle_ok ds) (eb_ite_true (eb_ge_true (rfl : evalBody emptyOracle ev (.name "a4") = some (.int k)) (rfl : evalBody emptyOracle ev (.name "a2") = some (.int k))) (eb_num 1))
  · have hlt : k < nInsns := by omega
    have hcond := evalBody_sound (emptyOracle_ok ds) (eb_ge_false (F := emptyOracle) (env := ev) (rfl : evalBody emptyOracle ev (.name "a4") = some (.int k)) (rfl : evalBody emptyOracle ev (.name "a2") = some (.int nInsns)) hlt)
    have hone := val_f6 sh (by omega) (show tbase + 4 * k + 4 ≤ b.length by omega)
      (env := ev) (args := .cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a3") (.cons (.name "a4") .nil)))))
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))))
    have h1eq : Value ds ev (.bin "==" (.call "f6" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a3") (.cons (.name "a4") .nil)))))) (.num 1))
        (.bool (decide (insnOkAt b tbase nInsns allow k = 1))) :=
      Value.bin hone (Value.num (by omega)) (binop_eq_n _ 1)
    conv => rhs; unfold allInsnsOk
    simp only [show ¬(k ≥ nInsns) by omega, ↓reduceIte]
    refine (Value.ifx hcond _).mpr ((Value.ifx h1eq _).mpr ?_)
    by_cases hok : insnOkAt b tbase nInsns allow k = 1
    · simp only [hok, decide_true, ↓reduceIte]
      exact val_f5 sh (by omega) hbd
        (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl)
          (.cons (evalBody_sound (emptyOracle_ok ds) (eb_add (rfl : evalBody emptyOracle ev (.name "a4") = _) (eb_num 1))) .nil)))))
    · simp only [hok, decide_false, ↓reduceIte]; exact Value.num (by omega)
termination_by nInsns - k

/-! ## Top stages `f4`, `f3`, `f2`, `f1`, `f0` -/

private def g_f23 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6] =>
      onBytes v0 fun b => onNat v1 fun ba => onNat v2 fun so => onNat v3 fun sn =>
      onNat v4 fun s0 => onNat v5 fun s1 => onNat v6 fun i =>
        if i ≤ sn ∧ ba + so + 64 * sn ≤ b.length ∧ s0 ≤ s1 ∧ ba + s1 ≤ b.length
        then some (.int (allSecExecOk b ba so sn s0 s1 i)) else none
  | _ => none

private theorem ok_f23 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f23 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f23" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨w, _ | ⟨r, _ | ⟨i0, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp [g_f23] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨ba, rfl, h2⟩
  rcases onNat_elim h2 with ⟨so, rfl, h3⟩; rcases onNat_elim h3 with ⟨sn, rfl, h4⟩
  rcases onNat_elim h4 with ⟨s0, rfl, h5⟩; rcases onNat_elim h5 with ⟨s1, rfl, h6⟩
  rcases onNat_elim h6 with ⟨ii, rfl, h7⟩
  split at h7
  · rename_i hc; cases h7; exact val_f23 sh hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 ha
  · cases h7

private def g_f22 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6] =>
      onBytes v0 fun b => onNat v1 fun ba => onNat v2 fun so => onNat v3 fun sn =>
      onNat v4 fun s0 => onNat v5 fun s1 => onNat v6 fun i =>
        if i ≤ sn ∧ ba + so + 64 * sn ≤ b.length ∧ s0 ≤ s1 ∧ ba + s1 ≤ b.length
        then some (.int (countTextSecs b ba so sn s0 s1 i)) else none
  | _ => none

private theorem ok_f22 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f22 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f22" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨w, _ | ⟨r, _ | ⟨i0, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp [g_f22] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨ba, rfl, h2⟩
  rcases onNat_elim h2 with ⟨so, rfl, h3⟩; rcases onNat_elim h3 with ⟨sn, rfl, h4⟩
  rcases onNat_elim h4 with ⟨s0, rfl, h5⟩; rcases onNat_elim h5 with ⟨s1, rfl, h6⟩
  rcases onNat_elim h6 with ⟨ii, rfl, h7⟩
  split at h7
  · rename_i hc; cases h7; exact val_f22 sh hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 ha
  · cases h7

private def g_f18 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6] =>
      onBytes v0 fun b => onNat v1 fun ba => onNat v2 fun so => onNat v3 fun sn =>
      onNat v4 fun s0 => onNat v5 fun s1 => onNat v6 fun i =>
        if i ≤ sn ∧ ba + so + 64 * sn ≤ b.length ∧ s0 ≤ s1 ∧ ba + s1 ≤ b.length
        then some (.int (findTextSec b ba so sn s0 s1 i)) else none
  | _ => none

private theorem ok_f18 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f18 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f18" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨w, _ | ⟨r, _ | ⟨i0, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp [g_f18] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨ba, rfl, h2⟩
  rcases onNat_elim h2 with ⟨so, rfl, h3⟩; rcases onNat_elim h3 with ⟨sn, rfl, h4⟩
  rcases onNat_elim h4 with ⟨s0, rfl, h5⟩; rcases onNat_elim h5 with ⟨s1, rfl, h6⟩
  rcases onNat_elim h6 with ⟨ii, rfl, h7⟩
  split at h7
  · rename_i hc; cases h7; exact val_f18 sh hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 ha
  · cases h7

private def g_f5 : List Val → Option Val
  | [v0, v1, v2, v3, v4] =>
      onBytes v0 fun b => onNat v1 fun tb => onNat v2 fun ni => onNat v3 fun al => onNat v4 fun k =>
        if k ≤ ni ∧ tb + 4 * ni ≤ b.length then some (.int (allInsnsOk b tb ni al k)) else none
  | _ => none

private theorem ok_f5 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f5 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f5" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨w, _ | _⟩⟩⟩⟩⟩ <;> simp [g_f5] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨tb, rfl, h2⟩
  rcases onNat_elim h2 with ⟨ni, rfl, h3⟩; rcases onNat_elim h3 with ⟨al, rfl, h4⟩
  rcases onNat_elim h4 with ⟨kk, rfl, h5⟩
  split at h5
  · rename_i hc; cases h5; exact val_f5 sh hc.1 hc.2 ha
  · cases h5

private theorem val_f4 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    {elfLen allow shoff shnum stOff stEnd : Nat}
    (helen : 1 + elfLen ≤ b.length) (hsn : 1 ≤ shnum)
    (hsh : 1 + shoff + 64 * shnum ≤ b.length) (hst : stOff ≤ stEnd) (hste : 1 + stEnd ≤ b.length)
    (ha : Values ds env args [.bytes b, .int elfLen, .int allow, .int shoff, .int shnum, .int stOff, .int stEnd]) :
    Value ds env (.call "f4" args) (.int (scanTextStage b elfLen allow shoff shnum stOff stEnd)) := by
  refine (Value.call (f := "f4") (by decide) (by decide) (shape_find sh d_f4 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F := ext (ext (ext (ext (ext (ext emptyOracle "f8" g_f8) "f17" g_f17) "f23" g_f23) "f22" g_f22) "f18" g_f18) "f5" g_f5
  apply evalBody_sound (ext_ok (ext_ok (ext_ok (ext_ok (ext_ok (ext_ok (emptyOracle_ok ds) (ok_f8 sh)) (ok_f17 sh)) (ok_f23 sh)) (ok_f22 sh)) (ok_f18 sh)) (ok_f5 sh))
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int elfLen), ("a2", .int allow),
    ("a3", .int shoff), ("a4", .int shnum), ("a5", .int stOff), ("a6", .int stEnd)]
  have ha0 : evalBody F ev (.name "a0") = some (.bytes b) := rfl
  have ha1 : evalBody F ev (.name "a1") = some (.int elfLen) := rfl
  have ha2 : evalBody F ev (.name "a2") = some (.int allow) := rfl
  have ha3 : evalBody F ev (.name "a3") = some (.int shoff) := rfl
  have ha4 : evalBody F ev (.name "a4") = some (.int shnum) := rfl
  have ha5 : evalBody F ev (.name "a5") = some (.int stOff) := rfl
  have ha6 : evalBody F ev (.name "a6") = some (.int stEnd) := rfl
  have hargs7 := eb_cons ha0 (eb_cons (eb_num 1) (eb_cons ha3 (eb_cons ha4 (eb_cons ha5 (eb_cons ha6 (eb_cons (eb_num 1) eb_nil))))))
  have hf23 := eb_call (f := "f23") (val := .int (allSecExecOk b 1 shoff shnum stOff stEnd 1)) (by decide) hargs7
    (by simp only [F, ext, show ("f23" : String) ≠ "f5" by decide, show ("f23" : String) ≠ "f18" by decide,
      show ("f23" : String) ≠ "f22" by decide, ↓reduceIte, g_f23, onBytes_eq, onNat_eq, hsn, hsh, hst, hste, and_self])
  have hf22 := eb_call (f := "f22") (val := .int (countTextSecs b 1 shoff shnum stOff stEnd 1)) (by decide) hargs7
    (by simp only [F, ext, show ("f22" : String) ≠ "f5" by decide, show ("f22" : String) ≠ "f18" by decide,
      ↓reduceIte, g_f22, onBytes_eq, onNat_eq, hsn, hsh, hst, hste, and_self])
  have hf18 := eb_call (f := "f18") (val := .int (findTextSec b 1 shoff shnum stOff stEnd 1)) (by decide) hargs7
    (by simp only [F, ext, show ("f18" : String) ≠ "f5" by decide, ↓reduceIte, g_f18, onBytes_eq, onNat_eq, hsn, hsh, hst, hste, and_self])
  dsimp only [d_f4, scanTextStage]
  refine eb_ite_nat (eb_eq hf23 (eb_num 0)) (fun _ => eb_num 0) (fun _ =>
    eb_ite_nat (eb_ne hf22 (eb_num 1)) (fun _ => eb_num 0) (fun _ =>
    eb_ite_nat (eb_or_prop (eb_eq hf18 (eb_num 0)) (fun _ => eb_ge hf18 ha4)) (fun _ => eb_num 0) (fun hti => ?_)))
  have hti_lt : findTextSec b 1 shoff shnum stOff stEnd 1 < shnum := by omega
  have hth := eb_add (eb_add (eb_num 1) ha3) (eb_mul (eb_num 64) hf18)
  have hty := eb_call (f := "f8") (val := .int (rdU32 b (1 + shoff + 64 * findTextSec b 1 shoff shnum stOff stEnd 1 + 4)))
    (by decide) (eb_cons ha0 (eb_cons (eb_add hth (eb_num 4)) eb_nil))
    (by simp only [F, ext, show ("f8" : String) ≠ "f5" by decide, show ("f8" : String) ≠ "f18" by decide,
      show ("f8" : String) ≠ "f22" by decide, show ("f8" : String) ≠ "f23" by decide, show ("f8" : String) ≠ "f17" by decide,
      ↓reduceIte, g_f8, onBytes_eq, onNat_eq, show 1 + shoff + 64 * findTextSec b 1 shoff shnum stOff stEnd 1 + 4 + 4 ≤ b.length by omega])
  have hfl := eb_call (f := "f17") (val := .int (rdU64 b (1 + shoff + 64 * findTextSec b 1 shoff shnum stOff stEnd 1 + 8)))
    (by decide) (eb_cons ha0 (eb_cons (eb_add hth (eb_num 8)) eb_nil))
    (by simp only [F, ext, show ("f17" : String) ≠ "f5" by decide, show ("f17" : String) ≠ "f18" by decide,
      show ("f17" : String) ≠ "f22" by decide, show ("f17" : String) ≠ "f23" by decide,
      ↓reduceIte, g_f17, onBytes_eq, onNat_eq, show 1 + shoff + 64 * findTextSec b 1 shoff shnum stOff stEnd 1 + 8 + 8 ≤ b.length by omega])
  have htoff := eb_call (f := "f17") (val := .int (rdU64 b (1 + shoff + 64 * findTextSec b 1 shoff shnum stOff stEnd 1 + 24)))
    (by decide) (eb_cons ha0 (eb_cons (eb_add hth (eb_num 24)) eb_nil))
    (by simp only [F, ext, show ("f17" : String) ≠ "f5" by decide, show ("f17" : String) ≠ "f18" by decide,
      show ("f17" : String) ≠ "f22" by decide, show ("f17" : String) ≠ "f23" by decide,
      ↓reduceIte, g_f17, onBytes_eq, onNat_eq, show 1 + shoff + 64 * findTextSec b 1 shoff shnum stOff stEnd 1 + 24 + 8 ≤ b.length by omega])
  have htsz := eb_call (f := "f17") (val := .int (rdU64 b (1 + shoff + 64 * findTextSec b 1 shoff shnum stOff stEnd 1 + 32)))
    (by decide) (eb_cons ha0 (eb_cons (eb_add hth (eb_num 32)) eb_nil))
    (by simp only [F, ext, show ("f17" : String) ≠ "f5" by decide, show ("f17" : String) ≠ "f18" by decide,
      show ("f17" : String) ≠ "f22" by decide, show ("f17" : String) ≠ "f23" by decide,
      ↓reduceIte, g_f17, onBytes_eq, onNat_eq, show 1 + shoff + 64 * findTextSec b 1 shoff shnum stOff stEnd 1 + 32 + 8 ≤ b.length by omega])
  refine eb_ite_nat_r
    (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop
      (eb_ne hty (eb_num 1))
      (fun _ => eb_ne (eb_mod (eb_div hfl (eb_num 4) (by decide)) (eb_num 2) (by decide)) (eb_num 1)))
      (fun _ => eb_eq htsz (eb_num 0)))
      (fun _ => eb_ne (eb_mod htsz (eb_num 4) (by decide)) (eb_num 0)))
      (fun _ => eb_gt htoff ha1))
      (fun h => eb_gt htsz (eb_sub ha1 htoff (by omega))))
    (by simp [or_assoc]) (fun _ => eb_num 0) (fun hok => ?_)
  exact eb_call (f := "f5") (by decide)
    (eb_cons ha0 (eb_cons (eb_add (eb_num 1) htoff) (eb_cons (eb_div htsz (eb_num 4) (by decide)) (eb_cons ha2 (eb_cons (eb_num 0) eb_nil)))))
    (by simp only [ext, ↓reduceIte, g_f5, onBytes_eq, onNat_eq, Nat.zero_le, true_and,
      show 1 + rdU64 b (1 + shoff + 64 * findTextSec b 1 shoff shnum stOff stEnd 1 + 24) +
           4 * (rdU64 b (1 + shoff + 64 * findTextSec b 1 shoff shnum stOff stEnd 1 + 32) / 4) ≤ b.length by omega])

private def g_f4 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5, v6] =>
      onBytes v0 fun b => onNat v1 fun el => onNat v2 fun al => onNat v3 fun so =>
      onNat v4 fun sn => onNat v5 fun s0 => onNat v6 fun s1 =>
        if 1 + el ≤ b.length ∧ 1 ≤ sn ∧ 1 + so + 64 * sn ≤ b.length ∧ s0 ≤ s1 ∧ 1 + s1 ≤ b.length
        then some (.int (scanTextStage b el al so sn s0 s1)) else none
  | _ => none

private theorem ok_f4 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f4 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f4" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨w, _ | ⟨r, _ | ⟨i0, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp [g_f4] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨el, rfl, h2⟩
  rcases onNat_elim h2 with ⟨al, rfl, h3⟩; rcases onNat_elim h3 with ⟨so, rfl, h4⟩
  rcases onNat_elim h4 with ⟨sn, rfl, h5⟩; rcases onNat_elim h5 with ⟨s0, rfl, h6⟩
  rcases onNat_elim h6 with ⟨s1, rfl, h7⟩
  split at h7
  · rename_i hc; cases h7; exact val_f4 sh hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 ha
  · cases h7

private theorem val_f3 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    {elfLen allow shoff shnum shstr : Nat}
    (helen : 1 + elfLen ≤ b.length)
    (ha : Values ds env args [.bytes b, .int elfLen, .int allow, .int shoff, .int shnum, .int shstr]) :
    Value ds env (.call "f3" args) (.int (hdrStage b elfLen allow shoff shnum shstr)) := by
  refine (Value.call (f := "f3") (by decide) (by decide) (shape_find sh d_f3 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F := ext (ext (ext emptyOracle "f8" g_f8) "f17" g_f17) "f4" g_f4
  apply evalBody_sound (ext_ok (ext_ok (ext_ok (emptyOracle_ok ds) (ok_f8 sh)) (ok_f17 sh)) (ok_f4 sh))
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int elfLen), ("a2", .int allow),
    ("a3", .int shoff), ("a4", .int shnum), ("a5", .int shstr)]
  have ha0 : evalBody F ev (.name "a0") = some (.bytes b) := rfl
  have ha1 : evalBody F ev (.name "a1") = some (.int elfLen) := rfl
  have ha2 : evalBody F ev (.name "a2") = some (.int allow) := rfl
  have ha3 : evalBody F ev (.name "a3") = some (.int shoff) := rfl
  have ha4 : evalBody F ev (.name "a4") = some (.int shnum) := rfl
  have ha5 : evalBody F ev (.name "a5") = some (.int shstr) := rfl
  dsimp only [d_f3, hdrStage]
  refine eb_ite_nat_r
    (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop
      (eb_lt ha4 (eb_num 2))
      (fun _ => eb_gt ha4 (eb_num 64)))
      (fun _ => eb_lt ha3 (eb_num 64)))
      (fun _ => eb_gt ha3 ha1))
      (fun h => eb_gt (eb_mul (eb_num 64) ha4) (eb_sub ha1 ha3 (by omega))))
      (fun _ => eb_eq ha5 (eb_num 0)))
      (fun _ => eb_ge ha5 ha4))
    (by simp [or_assoc]) (fun _ => eb_num 0) (fun hok1 => ?_)
  have h1a3 := eb_add (eb_num 1) ha3
  have hs0ty := eb_call (f := "f8") (val := .int (rdU32 b (1 + shoff + 4))) (by decide)
    (eb_cons ha0 (eb_cons (eb_add h1a3 (eb_num 4)) eb_nil))
    (by simp only [F, ext, show ("f8" : String) ≠ "f4" by decide, show ("f8" : String) ≠ "f17" by decide, ↓reduceIte, g_f8, onBytes_eq, onNat_eq, show 1 + shoff + 4 + 4 ≤ b.length by omega])
  have hs0fl := eb_call (f := "f17") (val := .int (rdU64 b (1 + shoff + 8))) (by decide)
    (eb_cons ha0 (eb_cons (eb_add h1a3 (eb_num 8)) eb_nil))
    (by simp only [F, ext, show ("f17" : String) ≠ "f4" by decide, ↓reduceIte, g_f17, onBytes_eq, onNat_eq, show 1 + shoff + 8 + 8 ≤ b.length by omega])
  have hs0sz := eb_call (f := "f17") (val := .int (rdU64 b (1 + shoff + 32))) (by decide)
    (eb_cons ha0 (eb_cons (eb_add h1a3 (eb_num 32)) eb_nil))
    (by simp only [F, ext, show ("f17" : String) ≠ "f4" by decide, ↓reduceIte, g_f17, onBytes_eq, onNat_eq, show 1 + shoff + 32 + 8 ≤ b.length by omega])
  have hsth := eb_add h1a3 (eb_mul (eb_num 64) ha5)
  have hstty := eb_call (f := "f8") (val := .int (rdU32 b (1 + shoff + 64 * shstr + 4))) (by decide)
    (eb_cons ha0 (eb_cons (eb_add hsth (eb_num 4)) eb_nil))
    (by simp only [F, ext, show ("f8" : String) ≠ "f4" by decide, show ("f8" : String) ≠ "f17" by decide, ↓reduceIte, g_f8, onBytes_eq, onNat_eq, show 1 + shoff + 64 * shstr + 4 + 4 ≤ b.length by omega])
  have hstoff := eb_call (f := "f17") (val := .int (rdU64 b (1 + shoff + 64 * shstr + 24))) (by decide)
    (eb_cons ha0 (eb_cons (eb_add hsth (eb_num 24)) eb_nil))
    (by simp only [F, ext, show ("f17" : String) ≠ "f4" by decide, ↓reduceIte, g_f17, onBytes_eq, onNat_eq, show 1 + shoff + 64 * shstr + 24 + 8 ≤ b.length by omega])
  have hstsz := eb_call (f := "f17") (val := .int (rdU64 b (1 + shoff + 64 * shstr + 32))) (by decide)
    (eb_cons ha0 (eb_cons (eb_add hsth (eb_num 32)) eb_nil))
    (by simp only [F, ext, show ("f17" : String) ≠ "f4" by decide, ↓reduceIte, g_f17, onBytes_eq, onNat_eq, show 1 + shoff + 64 * shstr + 32 + 8 ≤ b.length by omega])
  refine eb_ite_nat_r
    (eb_or_prop (eb_or_prop (eb_ne hs0ty (eb_num 0)) (fun _ => eb_ne hs0fl (eb_num 0))) (fun _ => eb_ne hs0sz (eb_num 0)))
    (by simp [or_assoc]) (fun _ => eb_num 0) (fun _ =>
    eb_ite_nat_r
      (eb_or_prop (eb_or_prop (eb_or_prop (eb_ne hstty (eb_num 3)) (fun _ => eb_eq hstsz (eb_num 0))) (fun _ => eb_gt hstoff ha1))
        (fun h => eb_gt hstsz (eb_sub ha1 hstoff (by omega))))
      (by simp [or_assoc]) (fun _ => eb_num 0) (fun hok2 => ?_))
  exact eb_call (f := "f4") (by decide)
    (eb_cons ha0 (eb_cons ha1 (eb_cons ha2 (eb_cons ha3 (eb_cons ha4 (eb_cons hstoff (eb_cons (eb_add hstoff hstsz) eb_nil)))))))
    (by simp only [ext, ↓reduceIte, g_f4, onBytes_eq, onNat_eq, helen, show 1 ≤ shnum by omega,
      show 1 + shoff + 64 * shnum ≤ b.length by omega,
      show rdU64 b (1 + shoff + 64 * shstr + 24) ≤ rdU64 b (1 + shoff + 64 * shstr + 24) + rdU64 b (1 + shoff + 64 * shstr + 32) by omega,
      show 1 + (rdU64 b (1 + shoff + 64 * shstr + 24) + rdU64 b (1 + shoff + 64 * shstr + 32)) ≤ b.length by omega, and_self])

private def g_f3 : List Val → Option Val
  | [v0, v1, v2, v3, v4, v5] =>
      onBytes v0 fun b => onNat v1 fun el => onNat v2 fun al => onNat v3 fun so =>
      onNat v4 fun sn => onNat v5 fun ss =>
        if 1 + el ≤ b.length then some (.int (hdrStage b el al so sn ss)) else none
  | _ => none

private theorem ok_f3 {ds : List Def} (sh : Shape ds) :
    ∀ vs v, g_f3 vs = some v → ∀ e a, Values ds e a vs → Value ds e (.call "f3" a) v := by
  intro vs v h e a ha
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨w, _ | ⟨r, _ | _⟩⟩⟩⟩⟩⟩ <;> simp [g_f3] at h
  rcases onBytes_elim h with ⟨b0, rfl, h1⟩; rcases onNat_elim h1 with ⟨el, rfl, h2⟩
  rcases onNat_elim h2 with ⟨al, rfl, h3⟩; rcases onNat_elim h3 with ⟨so, rfl, h4⟩
  rcases onNat_elim h4 with ⟨sn, rfl, h5⟩; rcases onNat_elim h5 with ⟨ss, rfl, h6⟩
  split at h6
  · rename_i hc; cases h6; exact val_f3 sh hc ha
  · cases h6

private theorem val_f2 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    (ha : Values ds env args [.bytes b]) : Value ds env (.call "f2" args) (.int (arm64DecodeOk b)) := by
  refine (Value.call (f := "f2") (by decide) (by decide) (shape_find sh d_f2 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F := ext (ext (ext (ext emptyOracle "f9" g_f9) "f8" g_f8) "f17" g_f17) "f3" g_f3
  apply evalBody_sound (ext_ok (ext_ok (ext_ok (ext_ok (emptyOracle_ok ds) (ok_f9 sh)) (ok_f8 sh)) (ok_f17 sh)) (ok_f3 sh))
  let ev : List (String × Val) := [("a0", .bytes b)]
  have ha0 : evalBody F ev (.name "a0") = some (.bytes b) := rfl
  have hlen := eb_len ha0
  dsimp only [d_f2, arm64DecodeOk]
  refine eb_ite_nat_r
    (eb_or_prop (eb_or_prop (eb_lt hlen (eb_num 65)) (fun h => eb_lt (eb_idx ha0 (eb_num 0) (by omega)) (eb_num 48)))
      (fun h => eb_gt (eb_idx ha0 (eb_num 0) (by omega)) (eb_num 51)))
    (by simp [or_assoc]) (fun _ => eb_num 0) (fun h1 => ?_)
  refine eb_ite_nat_r
    (eb_or_prop (eb_or_prop (eb_or_prop
      (eb_ne (eb_idx ha0 (eb_num 1) (by omega)) (eb_num 127))
      (fun _ => eb_ne (eb_idx ha0 (eb_num 2) (by omega)) (eb_num 69)))
      (fun _ => eb_ne (eb_idx ha0 (eb_num 3) (by omega)) (eb_num 76)))
      (fun _ => eb_ne (eb_idx ha0 (eb_num 4) (by omega)) (eb_num 70)))
    (by simp [or_assoc]) (fun _ => eb_num 0) (fun _ =>
    eb_ite_nat_r
      (eb_or_prop (eb_or_prop
        (eb_ne (eb_idx ha0 (eb_num 5) (by omega)) (eb_num 2))
        (fun _ => eb_ne (eb_idx ha0 (eb_num 6) (by omega)) (eb_num 1)))
        (fun _ => eb_ne (eb_idx ha0 (eb_num 7) (by omega)) (eb_num 1)))
      (by simp [or_assoc]) (fun _ => eb_num 0) (fun _ => ?_))
  have h17 := eb_call (f := "f9") (val := .int (rdU16 b 17)) (by decide) (eb_cons ha0 (eb_cons (eb_num 17) eb_nil))
    (by simp only [F, ext, show ("f9" : String) ≠ "f3" by decide, show ("f9" : String) ≠ "f17" by decide, show ("f9" : String) ≠ "f8" by decide, ↓reduceIte, g_f9, onBytes_eq, onNat_eq, show 17 + 2 ≤ b.length by omega])
  have h19 := eb_call (f := "f9") (val := .int (rdU16 b 19)) (by decide) (eb_cons ha0 (eb_cons (eb_num 19) eb_nil))
    (by simp only [F, ext, show ("f9" : String) ≠ "f3" by decide, show ("f9" : String) ≠ "f17" by decide, show ("f9" : String) ≠ "f8" by decide, ↓reduceIte, g_f9, onBytes_eq, onNat_eq, show 19 + 2 ≤ b.length by omega])
  have h21 := eb_call (f := "f8") (val := .int (rdU32 b 21)) (by decide) (eb_cons ha0 (eb_cons (eb_num 21) eb_nil))
    (by simp only [F, ext, show ("f8" : String) ≠ "f3" by decide, show ("f8" : String) ≠ "f17" by decide, ↓reduceIte, g_f8, onBytes_eq, onNat_eq, show 21 + 4 ≤ b.length by omega])
  have h53 := eb_call (f := "f9") (val := .int (rdU16 b 53)) (by decide) (eb_cons ha0 (eb_cons (eb_num 53) eb_nil))
    (by simp only [F, ext, show ("f9" : String) ≠ "f3" by decide, show ("f9" : String) ≠ "f17" by decide, show ("f9" : String) ≠ "f8" by decide, ↓reduceIte, g_f9, onBytes_eq, onNat_eq, show 53 + 2 ≤ b.length by omega])
  have h59 := eb_call (f := "f9") (val := .int (rdU16 b 59)) (by decide) (eb_cons ha0 (eb_cons (eb_num 59) eb_nil))
    (by simp only [F, ext, show ("f9" : String) ≠ "f3" by decide, show ("f9" : String) ≠ "f17" by decide, show ("f9" : String) ≠ "f8" by decide, ↓reduceIte, g_f9, onBytes_eq, onNat_eq, show 59 + 2 ≤ b.length by omega])
  refine eb_ite_nat_r
    (eb_or_prop (eb_or_prop (eb_or_prop (eb_or_prop
      (eb_and_prop (eb_ne h17 (eb_num 1)) (fun _ => eb_ne h17 (eb_num 2)))
      (fun _ => eb_ne h19 (eb_num 183)))
      (fun _ => eb_ne h21 (eb_num 1)))
      (fun _ => eb_ne h53 (eb_num 64)))
      (fun _ => eb_ne h59 (eb_num 64)))
    (by simp [or_assoc]) (fun _ => eb_num 0) (fun _ => ?_)
  have h41 := eb_call (f := "f17") (val := .int (rdU64 b 41)) (by decide) (eb_cons ha0 (eb_cons (eb_num 41) eb_nil))
    (by simp only [F, ext, show ("f17" : String) ≠ "f3" by decide, ↓reduceIte, g_f17, onBytes_eq, onNat_eq, show 41 + 8 ≤ b.length by omega])
  have h61 := eb_call (f := "f9") (val := .int (rdU16 b 61)) (by decide) (eb_cons ha0 (eb_cons (eb_num 61) eb_nil))
    (by simp only [F, ext, show ("f9" : String) ≠ "f3" by decide, show ("f9" : String) ≠ "f17" by decide, show ("f9" : String) ≠ "f8" by decide, ↓reduceIte, g_f9, onBytes_eq, onNat_eq, show 61 + 2 ≤ b.length by omega])
  have h63 := eb_call (f := "f9") (val := .int (rdU16 b 63)) (by decide) (eb_cons ha0 (eb_cons (eb_num 63) eb_nil))
    (by simp only [F, ext, show ("f9" : String) ≠ "f3" by decide, show ("f9" : String) ≠ "f17" by decide, show ("f9" : String) ≠ "f8" by decide, ↓reduceIte, g_f9, onBytes_eq, onNat_eq, show 63 + 2 ≤ b.length by omega])
  exact eb_call (f := "f3") (by decide)
    (eb_cons ha0 (eb_cons (eb_sub hlen (eb_num 1) (by omega))
      (eb_cons (eb_sub (eb_idx ha0 (eb_num 0) (by omega)) (eb_num 48) (by omega))
        (eb_cons h41 (eb_cons h61 (eb_cons h63 eb_nil))))))
    (by simp only [ext, ↓reduceIte, g_f3, onBytes_eq, onNat_eq, show 1 + (b.length - 1) ≤ b.length by omega])

private def g_f2 : List Val → Option Val
  | [v0] => onBytes v0 fun b => some (.int (arm64DecodeOk b))
  | _ => none

private theorem val_f1 {ds : List Def} (sh : Shape ds) {env args} {b : List Nat} {j : Nat}
    (ha : Values ds env args [.bytes b, .int j]) :
    Value ds env (.call "f1" args) (.int (arm64DecodeByte b j)) := by
  refine (Value.call (f := "f1") (by decide) (by decide) (shape_find sh d_f1 (by simp [expectedDefs])) rfl ha _).mpr ?_
  let F := ext emptyOracle "f2" g_f2
  have hF : OracleOk ds F := ext_ok (emptyOracle_ok ds) fun vs v h e a ha => by
    rcases vs with _ | ⟨x, _ | _⟩ <;> simp [g_f2] at h
    rcases onBytes_elim h with ⟨b0, rfl, h1⟩; cases h1; exact val_f2 sh ha
  apply evalBody_sound hF
  let ev : List (String × Val) := [("a0", .bytes b), ("a1", .int j)]
  have ha0 : evalBody F ev (.name "a0") = some (.bytes b) := rfl
  have ha1 : evalBody F ev (.name "a1") = some (.int j) := rfl
  have hf2 := eb_call (f := "f2") (val := .int (arm64DecodeOk b)) (by decide) (eb_cons ha0 eb_nil)
    (by simp only [F, ext, ↓reduceIte, g_f2, onBytes_eq])
  dsimp only [d_f1, arm64DecodeByte]
  exact eb_ite_nat (eb_eq ha1 (eb_num 1)) (fun _ => eb_num 10)
    (fun _ => eb_ite_nat (eb_eq hf2 (eb_num 1)) (fun _ => eb_num 49) (fun _ => eb_num 48))

theorem f0_gives {ds : List Def} (sh : Shape ds) {env args} {b : List Nat}
    (ha : Values ds env args [.bytes b]) :
    Value ds env (.call "f0" args) (.bytes (arm64DecodeVerdict b)) := by
  refine (Value.call (f := "f0") (by decide) (by decide) (shape_find sh d_f0 (by simp [expectedDefs])) rfl ha _).mpr ?_
  exact value_each_bytes (ds := ds) (env := [("a0", .bytes b)]) (e := .call "f1" (.cons (.name "a0") (.cons (.name "v0") .nil)))
    (x := "v0") 2 (arm64DecodeByte b)
    (fun i _ => val_f1 sh (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))

end Arm64ExecBridge
