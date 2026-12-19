import GateEval
import B32Model

/-!
Canonical `Def` shapes for `b32_verdict.ode`
(`kijqa4vqvephux4k6ajxyu5n63aap6tq7az35r47tfxopoowyfzq`).
-/

namespace GateB32Bridge
open Ode GateEval GateB32

def d_f6 : Def := ⟨"f6", ["a0", "a1"], .ifx (.bin "==" (.name "a1") (.num (0))) (.bin "%" (.bin "/" (.name "a0") (.num (2048))) (.num (32))) (.ifx (.bin "==" (.name "a1") (.num (1))) (.bin "%" (.bin "/" (.name "a0") (.num (1024))) (.num (32))) (.ifx (.bin "==" (.name "a1") (.num (2))) (.bin "%" (.bin "/" (.name "a0") (.num (512))) (.num (32))) (.ifx (.bin "==" (.name "a1") (.num (3))) (.bin "%" (.bin "/" (.name "a0") (.num (256))) (.num (32))) (.ifx (.bin "==" (.name "a1") (.num (4))) (.bin "%" (.bin "/" (.name "a0") (.num (128))) (.num (32))) (.ifx (.bin "==" (.name "a1") (.num (5))) (.bin "%" (.bin "/" (.name "a0") (.num (64))) (.num (32))) (.ifx (.bin "==" (.name "a1") (.num (6))) (.bin "%" (.bin "/" (.name "a0") (.num (32))) (.num (32))) (.bin "%" (.bin "/" (.name "a0") (.num (16))) (.num (32)))))))))⟩

def d_f5 : Def := ⟨"f5", ["a0", "a1"], .ifx (.bin "<" (.call "f6" (.cons (.bin "+" (.bin "*" (.index (.name "a0") (.bin "/" (.bin "*" (.num (5)) (.name "a1")) (.num (8)))) (.num (256))) (.ifx (.bin "<" (.bin "+" (.bin "/" (.bin "*" (.num (5)) (.name "a1")) (.num (8))) (.num (1))) (.num (32))) (.index (.name "a0") (.bin "+" (.bin "/" (.bin "*" (.num (5)) (.name "a1")) (.num (8))) (.num (1)))) (.num (0)))) (.cons (.bin "%" (.bin "*" (.num (5)) (.name "a1")) (.num (8))) (.nil)))) (.num (26))) (.bin "%" (.bin "+" (.num (97)) (.call "f6" (.cons (.bin "+" (.bin "*" (.index (.name "a0") (.bin "/" (.bin "*" (.num (5)) (.name "a1")) (.num (8)))) (.num (256))) (.ifx (.bin "<" (.bin "+" (.bin "/" (.bin "*" (.num (5)) (.name "a1")) (.num (8))) (.num (1))) (.num (32))) (.index (.name "a0") (.bin "+" (.bin "/" (.bin "*" (.num (5)) (.name "a1")) (.num (8))) (.num (1)))) (.num (0)))) (.cons (.bin "%" (.bin "*" (.num (5)) (.name "a1")) (.num (8))) (.nil))))) (.num (256))) (.bin "%" (.bin "+" (.num (24)) (.call "f6" (.cons (.bin "+" (.bin "*" (.index (.name "a0") (.bin "/" (.bin "*" (.num (5)) (.name "a1")) (.num (8)))) (.num (256))) (.ifx (.bin "<" (.bin "+" (.bin "/" (.bin "*" (.num (5)) (.name "a1")) (.num (8))) (.num (1))) (.num (32))) (.index (.name "a0") (.bin "+" (.bin "/" (.bin "*" (.num (5)) (.name "a1")) (.num (8))) (.num (1)))) (.num (0)))) (.cons (.bin "%" (.bin "*" (.num (5)) (.name "a1")) (.num (8))) (.nil))))) (.num (256)))⟩

def d_f4 : Def := ⟨"f4", ["a0", "a1", "a2"], .ifx (.bin "==" (.call "f5" (.cons (.name "a0") (.cons (.name "a2") (.nil)))) (.index (.name "a1") (.name "a2"))) (.num (1)) (.num (0))⟩

def d_f3 : Def := ⟨"f3", ["a0", "a1", "a2"], .ifx (.ifx (.ifx (.ifx (.bin "==" (.call "f4" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.nil))))) (.num (1))) (.bin "==" (.call "f4" (.cons (.name "a0") (.cons (.name "a1") (.cons (.bin "+" (.name "a2") (.num (1))) (.nil))))) (.num (1))) (.bin "==" (.num (0)) (.num (1)))) (.bin "==" (.call "f4" (.cons (.name "a0") (.cons (.name "a1") (.cons (.bin "+" (.name "a2") (.num (2))) (.nil))))) (.num (1))) (.bin "==" (.num (0)) (.num (1)))) (.bin "==" (.call "f4" (.cons (.name "a0") (.cons (.name "a1") (.cons (.bin "+" (.name "a2") (.num (3))) (.nil))))) (.num (1))) (.bin "==" (.num (0)) (.num (1)))) (.num (1)) (.num (0))⟩

def d_f2 : Def := ⟨"f2", ["a0", "a1", "a2"], .ifx (.bin "==" (.name "a2") (.num (0))) (.num (1)) (.ifx (.bin "==" (.call "f3" (.cons (.name "a0") (.cons (.name "a1") (.cons (.bin "*" (.num (4)) (.bin "-" (.name "a2") (.num (1)))) (.nil))))) (.num (1))) (.call "f2" (.cons (.name "a0") (.cons (.name "a1") (.cons (.bin "-" (.name "a2") (.num (1))) (.nil))))) (.num (0)))⟩

def d_f1 : Def := ⟨"f1", ["a0", "a1", "a2", "a3"], .ifx (.bin "==" (.name "a3") (.num (1))) (.num (10)) (.ifx (.ifx (.bin "==" (.index (.name "a0") (.num (0))) (.num (1))) (.bin "==" (.call "f2" (.cons (.name "a1") (.cons (.name "a2") (.cons (.num (13)) (.nil))))) (.num (1))) (.bin "==" (.num (0)) (.num (1)))) (.num (49)) (.num (48)))⟩

def d_f0 : Def := ⟨"f0", ["a0", "a1", "a2"], .each (.call "f1" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "v0") (.nil)))))) "v0" (.num (0)) (.num (2))⟩

def expectedDefs : List Def := [d_f6, d_f5, d_f4, d_f3, d_f2, d_f1, d_f0]

def Shape (ds : List Def) : Prop :=
  ∀ d ∈ expectedDefs, findDef ds d.name = some d

def checkShape (ds : List Def) : Bool :=
  expectedDefs.all fun d => decide (findDef ds d.name = some d)

theorem checkShape_sound {ds : List Def} (h : checkShape ds = true) : Shape ds := by
  intro d hm
  unfold checkShape at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h d hm)


/-! ## Retained-`let` canonical definitions (`Step B`) + kernel-checked `Value_unlet_rename` lift -/

def dNew_f6 : Def := ⟨"f6", ["a0", "a1"], (.ifx (.bin "==" (.name "a1") (.num (0))) (.bin "%" (.bin "/" (.name "a0") (.num (2048))) (.num (32))) (.ifx (.bin "==" (.name "a1") (.num (1))) (.bin "%" (.bin "/" (.name "a0") (.num (1024))) (.num (32))) (.ifx (.bin "==" (.name "a1") (.num (2))) (.bin "%" (.bin "/" (.name "a0") (.num (512))) (.num (32))) (.ifx (.bin "==" (.name "a1") (.num (3))) (.bin "%" (.bin "/" (.name "a0") (.num (256))) (.num (32))) (.ifx (.bin "==" (.name "a1") (.num (4))) (.bin "%" (.bin "/" (.name "a0") (.num (128))) (.num (32))) (.ifx (.bin "==" (.name "a1") (.num (5))) (.bin "%" (.bin "/" (.name "a0") (.num (64))) (.num (32))) (.ifx (.bin "==" (.name "a1") (.num (6))) (.bin "%" (.bin "/" (.name "a0") (.num (32))) (.num (32))) (.bin "%" (.bin "/" (.name "a0") (.num (16))) (.num (32))))))))))⟩
def dNew_f5 : Def := ⟨"f5", ["a0", "a1"], (.letx "v0" (.bin "*" (.num (5)) (.name "a1")) (.letx "v1" (.bin "/" (.name "v0") (.num (8))) (.letx "v2" (.bin "%" (.name "v0") (.num (8))) (.letx "v3" (.index (.name "a0") (.name "v1")) (.letx "v4" (.ifx (.bin "<" (.bin "+" (.name "v1") (.num (1))) (.num (32))) (.index (.name "a0") (.bin "+" (.name "v1") (.num (1)))) (.num (0))) (.letx "v5" (.call "f6" (.cons (.bin "+" (.bin "*" (.name "v3") (.num (256))) (.name "v4")) (.cons (.name "v2") (.nil)))) (.ifx (.bin "<" (.name "v5") (.num (26))) (.bin "%" (.bin "+" (.num (97)) (.name "v5")) (.num (256))) (.bin "%" (.bin "+" (.num (24)) (.name "v5")) (.num (256))))))))))⟩
def dNew_f4 : Def := ⟨"f4", ["a0", "a1", "a2"], (.ifx (.bin "==" (.call "f5" (.cons (.name "a0") (.cons (.name "a2") (.nil)))) (.index (.name "a1") (.name "a2"))) (.num (1)) (.num (0)))⟩
def dNew_f3 : Def := ⟨"f3", ["a0", "a1", "a2"], (.ifx (.ifx (.ifx (.ifx (.bin "==" (.call "f4" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.nil))))) (.num (1))) (.bin "==" (.call "f4" (.cons (.name "a0") (.cons (.name "a1") (.cons (.bin "+" (.name "a2") (.num (1))) (.nil))))) (.num (1))) (.bin "==" (.num (0)) (.num (1)))) (.bin "==" (.call "f4" (.cons (.name "a0") (.cons (.name "a1") (.cons (.bin "+" (.name "a2") (.num (2))) (.nil))))) (.num (1))) (.bin "==" (.num (0)) (.num (1)))) (.bin "==" (.call "f4" (.cons (.name "a0") (.cons (.name "a1") (.cons (.bin "+" (.name "a2") (.num (3))) (.nil))))) (.num (1))) (.bin "==" (.num (0)) (.num (1)))) (.num (1)) (.num (0)))⟩
def dNew_f2 : Def := ⟨"f2", ["a0", "a1", "a2"], (.ifx (.bin "==" (.name "a2") (.num (0))) (.num (1)) (.ifx (.bin "==" (.call "f3" (.cons (.name "a0") (.cons (.name "a1") (.cons (.bin "*" (.num (4)) (.bin "-" (.name "a2") (.num (1)))) (.nil))))) (.num (1))) (.call "f2" (.cons (.name "a0") (.cons (.name "a1") (.cons (.bin "-" (.name "a2") (.num (1))) (.nil))))) (.num (0))))⟩
def dNew_f1 : Def := ⟨"f1", ["a0", "a1", "a2", "a3"], (.ifx (.bin "==" (.name "a3") (.num (1))) (.num (10)) (.ifx (.ifx (.bin "==" (.index (.name "a0") (.num (0))) (.num (1))) (.bin "==" (.call "f2" (.cons (.name "a1") (.cons (.name "a2") (.cons (.num (13)) (.nil))))) (.num (1))) (.bin "==" (.num (0)) (.num (1)))) (.num (49)) (.num (48))))⟩
def dNew_f0 : Def := ⟨"f0", ["a0", "a1", "a2"], (.each (.call "f1" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "v0") (.nil)))))) "v0" (.num (0)) (.num (2)))⟩

def expectedDefsNew : List Def := [dNew_f6, dNew_f5, dNew_f4, dNew_f3, dNew_f2, dNew_f1, dNew_f0]

def renNewToOld (f : String) : String :=
  match f with
  | s => s

theorem renNewToOld_safe : ∀ f, f ≠ "len" → !own.contains f →
    renNewToOld f ≠ "len" ∧ !own.contains (renNewToOld f) := by
  intro f h1 h2
  exact ⟨h1, h2⟩

theorem expectedDefsNew_ok : expectedDefsNew.all (fun dNew =>
    match findDef expectedDefs (renNewToOld dNew.name) with
    | some dOld =>
      decide (dOld.params = dNew.params) &&
      decide (dOld.body = renameExpr renNewToOld (unletExpr dNew.body)) &&
      isCoreExpr dNew.body && noLetShadow dNew.body &&
      callsIn (expectedDefsNew.map Def.name) dNew.body
    | none => false) = true := by decide

def ShapeNew (ds : List Def) : Prop :=
  ∀ d ∈ expectedDefsNew, findDef ds d.name = some d

def checkShapeNew (ds : List Def) : Bool :=
  expectedDefsNew.all fun d => decide (findDef ds d.name = some d)

theorem checkShapeNew_sound {ds : List Def} (h : checkShapeNew ds = true) : ShapeNew ds := by
  intro d hm
  unfold checkShapeNew at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h d hm)

theorem liftValueNew {ds : List Def} (sh : ShapeNew ds) {env : List (String × Val)}
    {e : SExpr} {v : Val}
    (hc : isCoreExpr e = true) (hnl : noLetShadow e = true)
    (hci : callsIn (expectedDefsNew.map Def.name) e = true)
    (hv : Value ds env e v) :
    Value expectedDefs env (renameExpr renNewToOld (unletExpr e)) v :=
  Value_unlet_rename sh renNewToOld_safe expectedDefsNew_ok hc hnl hci hv

end GateB32Bridge
