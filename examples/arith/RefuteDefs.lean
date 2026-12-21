import SoundTop
import Reader
import RefuteVerify

/-!
# Decoded contract definitions and structural `SExpr` evaluator for `refute_check`

1. Defines `evalBody`, a fuel-free structural evaluator for straight-line `SExpr`
   bodies parameterized by an `Oracle` for callees, and proves `evalBody_sound`
   directly into `Ode.Value`.
2. Records the 46 canonical `Def` equations `def_f6 .. def_f0` of contract
   `fkvsi4j7qoduyigvjwwcnx74qshsxwq7knobdj2tbvdareur4sca` and the decidable
   predicate `Shape (ds : List Def)`.
3. Defines `specFn`, the pure-Lean oracle mapping each `f0 .. f45` to its
   corresponding `RefuteMath` function.
-/

namespace RefuteBridge
open Ode RefuteMath

/-! ## Compact constructors for decoded `SExpr` terms -/

def n (i : Nat) : SExpr := .num i
def v (x : String) : SExpr := .name x
def b (op : String) (x y : SExpr) : SExpr := .bin op x y
def ite_ (c a d : SExpr) : SExpr := .ifx c a d
def orx (x y : SExpr) : SExpr := .ifx x (.bin "==" (.num 0) (.num 0)) y
def andx (x y : SExpr) : SExpr := .ifx x y (.bin "==" (.num 0) (.num 1))
def idx (a i : SExpr) : SExpr := .index a i
def lenx (a : SExpr) : SExpr := .call "len" (.cons a .nil)
def argList : List SExpr → SExpr
  | [] => .nil
  | x :: xs => .cons x (argList xs)
def c (f : String) (xs : List SExpr) : SExpr := .call f (argList xs)

/-! ## Fuel-free structural evaluator `evalBody` and its soundness into `Ode.Value` -/

abbrev Oracle := String → List Val → Option Val

def OracleOk (ds : List Def) (F : Oracle) : Prop :=
  ∀ f vs val, (f == "len") = false → F f vs = some val →
    ∀ env args, Values ds env args vs → Value ds env (.call f args) val

def emptyOracle : Oracle := fun _ _ => none

theorem emptyOracle_ok (ds : List Def) : OracleOk ds emptyOracle :=
  fun _ _ _ _ h => nomatch h

def ext (F : Oracle) (name : String) (g : List Val → Option Val) : Oracle :=
  fun f vs => if f = name then g vs else F f vs

theorem ext_ok {ds : List Def} {F : Oracle} {name : String} {g : List Val → Option Val}
    (hF : OracleOk ds F)
    (hg : ∀ vs val, g vs = some val → ∀ env args, Values ds env args vs → Value ds env (.call name args) val) :
    OracleOk ds (ext F name g) := by
  intro f vs val hlen h env args hargs
  unfold ext at h
  by_cases hfn : f = name
  · subst hfn; rw [ite_eq_left_iff.mpr fun h0 => absurd rfl h0] at h; exact hg vs val h env args hargs
  · rw [ite_eq_right_iff.mpr fun h0 => absurd h0 hfn] at h; exact hF f vs val hlen h env args hargs

mutual
def evalBody (F : Oracle) (env : List (String × Val)) : SExpr → Option Val
  | .num k => if 0 ≤ k then some (.int k) else none
  | .name x => env.lookup x
  | .bin op x y =>
    match evalBody F env x, evalBody F env y with
    | some vx, some vy => binop op vx vy
    | _, _ => none
  | .ifx cond x y =>
    match evalBody F env cond with
    | some (.bool true) => evalBody F env x
    | some (.bool false) => evalBody F env y
    | _ => none
  | .index a i =>
    match evalBody F env a, evalBody F env i with
    | some (.list l), some (.int k) => if 0 ≤ k then l[k.toNat]? else none
    | _, _ => none
  | .call f args =>
    match evalBodyArgs F env args with
    | none => none
    | some vs =>
      if f == "len" then
        match vs with
        | [.list l] => some (.int l.length)
        | _ => none
      else F f vs
  | _ => none

def evalBodyArgs (F : Oracle) (env : List (String × Val)) : SExpr → Option (List Val)
  | .nil => some []
  | .cons a rest =>
    match evalBody F env a, evalBodyArgs F env rest with
    | some va, some vs => some (va :: vs)
    | _, _ => none
  | _ => none
end

mutual
theorem evalBody_sound {ds : List Def} {F : Oracle} (hF : OracleOk ds F)
    {env : List (String × Val)} :
    ∀ {e : SExpr} {val : Val}, evalBody F env e = some val → Value ds env e val
  | .num k, val, h => by
    dsimp only [evalBody] at h
    split at h
    · rename_i hk; injection h with h; subst h; exact Value.num hk
    · contradiction
  | .name x, val, h => Value.name h
  | .bin op x y, val, h => by
    dsimp only [evalBody] at h
    cases hx : evalBody F env x with
    | none => rw [hx] at h; contradiction
    | some vx =>
      rw [hx] at h
      cases hy : evalBody F env y with
      | none => rw [hy] at h; contradiction
      | some vy =>
        rw [hy] at h
        exact Value.bin (evalBody_sound hF hx) (evalBody_sound hF hy) h
  | .ifx cond x y, val, h => by
    dsimp only [evalBody] at h
    cases hc : evalBody F env cond with
    | none => rw [hc] at h; contradiction
    | some vc =>
      rw [hc] at h
      cases vc with
      | bool t =>
        cases t with
        | true => exact (Value.ifx (evalBody_sound hF hc) _).mpr (evalBody_sound hF h)
        | false => exact (Value.ifx (evalBody_sound hF hc) _).mpr (evalBody_sound hF h)
      | int _ | word _ | counter _ | list _ | record _ => contradiction
  | .index a i, val, h => by
    dsimp only [evalBody] at h
    cases ha : evalBody F env a with
    | none => rw [ha] at h; dsimp only at h; contradiction
    | some va =>
      rw [ha] at h
      cases hi : evalBody F env i with
      | none => rw [hi] at h; cases va <;> contradiction
      | some vi =>
        rw [hi] at h
        cases va with
        | list l =>
          cases vi with
          | int k =>
            dsimp only at h
            split at h
            · rename_i hk
              obtain ⟨f1, h1⟩ := evalBody_sound hF ha
              obtain ⟨f2, h2⟩ := evalBody_sound hF hi
              refine ⟨max f1 f2 + 1, ?_⟩
              simp only [evalSpec]
              rw [evalSpec_mono ds f1 h1 _ (Nat.le_max_left _ _),
                  evalSpec_mono ds f2 h2 _ (Nat.le_max_right _ _)]
              simp [hk, h]
            · contradiction
          | bool _ | word _ | counter _ | list _ | record _ => dsimp only at h; contradiction
        | int _ | bool _ | word _ | counter _ | record _ => dsimp only at h; contradiction
  | .call f args, val, h => by
    dsimp only [evalBody] at h
    cases hl : evalBodyArgs F env args with
    | none => rw [hl] at h; dsimp only at h; contradiction
    | some vs =>
      rw [hl] at h; dsimp only at h
      have hvs : Values ds env args vs := evalBodyArgs_sound hF hl
      by_cases hlen : (f == "len") = true
      · rw [ite_eq_left_iff.mpr fun h0 => absurd hlen h0] at h
        have hfeq : f = "len" := beq_iff_eq.mp hlen
        subst hfeq
        cases vs with
        | cons v0 vr =>
          cases vr with
          | nil =>
            cases v0 with
            | list l =>
              dsimp only at h; injection h with h; subst h
              obtain ⟨k, hk⟩ := hvs
              exact ⟨k + 1, by simp [evalSpec, hk]⟩
            | _ => dsimp only at h; contradiction
          | cons _ _ => cases v0 <;> contradiction
        | nil => contradiction
      · have hlenf : (f == "len") = false := Bool.eq_false_iff.mpr hlen
        rw [ite_eq_right_iff.mpr fun h0 => absurd h0 hlen] at h
        exact hF f vs val hlenf h env args hvs
  | .list _, _, h | .nil, _, h | .cons _ _, _, h | .letx _ _ _, _, h | .each _ _ _ _, _, h
  | .slice _ _ _, _, h | .withx _ _, _, h | .record _ _, _, h | .field _ _, _, h
  | .theNumber _ _ _ _ _, _, h | .thePower _ _ _, _, h => by
    dsimp only [evalBody] at h; contradiction

theorem evalBodyArgs_sound {ds : List Def} {F : Oracle} (hF : OracleOk ds F)
    {env : List (String × Val)} :
    ∀ {args : SExpr} {vs : List Val}, evalBodyArgs F env args = some vs → Values ds env args vs
  | .nil, vs, h => by
    dsimp only [evalBodyArgs] at h; injection h with h; subst h; exact Values.nil
  | .cons a rest, vs, h => by
    dsimp only [evalBodyArgs] at h
    cases ha : evalBody F env a with
    | none => rw [ha] at h; contradiction
    | some va =>
      rw [ha] at h
      cases hr : evalBodyArgs F env rest with
      | none => rw [hr] at h; contradiction
      | some vrs =>
        rw [hr] at h; injection h with h; subst h
        exact Values.cons (evalBody_sound hF ha) (evalBodyArgs_sound hF hr)
  | .num _, _, h | .name _, _, h | .bin _ _ _, _, h | .ifx _ _ _, _, h | .index _ _, _, h
  | .call _ _, _, h | .list _, _, h | .letx _ _ _, _, h | .each _ _ _ _, _, h | .slice _ _ _, _, h
  | .withx _ _, _, h | .record _ _, _, h | .field _ _, _, h | .theNumber _ _ _ _ _, _, h | .thePower _ _ _, _, h => by
    dsimp only [evalBodyArgs] at h; contradiction
end

/-! ## Clean `evalBody` rewrite lemmas for integer, boolean, byte-slice, and call expressions -/

section EvalLemmas
variable {F : Oracle} {env : List (String × Val)} {x y z : SExpr} {i j : Nat} {t u : Bool}

theorem eb_num (k : Nat) : evalBody F env (n k) = some (.int k) := by
  simp [evalBody, n]

theorem eb_name {s : String} {val : Val} (h : env.lookup s = some val) :
    evalBody F env (v s) = some val := h

theorem eb_add (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) :
    evalBody F env (b "+" x y) = some (.int ((i + j : Nat) : Int)) := by
  simp [evalBody, b, hx, hy, binop]

theorem eb_sub (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) (h : j ≤ i) :
    evalBody F env (b "-" x y) = some (.int ((i - j : Nat) : Int)) := by
  simp [evalBody, b, hx, hy, binop, h, Int.ofNat_sub]

theorem eb_mul (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) :
    evalBody F env (b "*" x y) = some (.int ((i * j : Nat) : Int)) := by
  simp [evalBody, b, hx, hy, binop]

theorem eb_div (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) (h : 0 < j) :
    evalBody F env (b "/" x y) = some (.int ((i / j : Nat) : Int)) := by
  simp [evalBody, b, hx, hy, binop, h]

theorem eb_mod (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) (h : 0 < j) :
    evalBody F env (b "%" x y) = some (.int ((i % j : Nat) : Int)) := by
  simp [evalBody, b, hx, hy, binop, h]

private theorem nat_beq_int (i j : Nat) : ((i : Int) == (j : Int)) = decide (i = j) :=
  Bool.eq_iff_iff.mpr (by simp; exact Int.ofNat_inj)

theorem eb_eq (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) :
    evalBody F env (b "==" x y) = some (.bool (decide (i = j))) := by
  simp [evalBody, b, hx, hy, binop, nat_beq_int]

theorem eb_ne (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) :
    evalBody F env (b "!=" x y) = some (.bool (decide (i ≠ j))) := by
  simp [evalBody, b, hx, hy, binop, bne, nat_beq_int]

theorem eb_lt (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) :
    evalBody F env (b "<" x y) = some (.bool (decide (i < j))) := by
  simp [evalBody, b, hx, hy, binop]

theorem eb_le (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) :
    evalBody F env (b "<=" x y) = some (.bool (decide (i ≤ j))) := by
  simp [evalBody, b, hx, hy, binop]

theorem eb_gt (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) :
    evalBody F env (b ">" x y) = some (.bool (decide (j < i))) := by
  simp [evalBody, b, hx, hy, binop]

theorem eb_ge (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) :
    evalBody F env (b ">=" x y) = some (.bool (decide (j ≤ i))) := by
  simp [evalBody, b, hx, hy, binop]

theorem eb_ite_true {val : Val} (hc : evalBody F env x = some (.bool true)) (ht : evalBody F env y = some val) :
    evalBody F env (ite_ x y z) = some val := by
  simp [evalBody, ite_, hc, ht]

theorem eb_ite_false {val : Val} (hc : evalBody F env x = some (.bool false)) (hf : evalBody F env z = some val) :
    evalBody F env (ite_ x y z) = some val := by
  simp [evalBody, ite_, hc, hf]

theorem eb_ite {val : Val} (hc : evalBody F env x = some (.bool t))
    (hb : evalBody F env (if t then y else z) = some val) :
    evalBody F env (ite_ x y z) = some val := by
  cases t <;> simp [evalBody, ite_, hc] <;> exact hb

theorem eb_or_true (hx : evalBody F env x = some (.bool true)) :
    evalBody F env (orx x y) = some (.bool true) := by
  simp [evalBody, orx, hx, binop]

theorem eb_or_false (hx : evalBody F env x = some (.bool false)) (hy : evalBody F env y = some (.bool u)) :
    evalBody F env (orx x y) = some (.bool u) := by
  simp [evalBody, orx, hx, hy]

theorem eb_or (hx : evalBody F env x = some (.bool t)) (hy : evalBody F env y = some (.bool u)) :
    evalBody F env (orx x y) = some (.bool (t || u)) := by
  cases t
  · exact eb_or_false hx hy
  · exact eb_or_true hx

theorem eb_and_false (hx : evalBody F env x = some (.bool false)) :
    evalBody F env (andx x y) = some (.bool false) := by
  simp [evalBody, andx, hx, binop]

theorem eb_and_true (hx : evalBody F env x = some (.bool true)) (hy : evalBody F env y = some (.bool u)) :
    evalBody F env (andx x y) = some (.bool u) := by
  simp [evalBody, andx, hx, hy]

theorem eb_and (hx : evalBody F env x = some (.bool t)) (hy : evalBody F env y = some (.bool u)) :
    evalBody F env (andx x y) = some (.bool (t && u)) := by
  cases t
  · exact eb_and_false hx
  · exact eb_and_true hx hy

theorem eb_len {xs : List Nat} (hx : evalBody F env x = some (.bytes xs)) :
    evalBody F env (lenx x) = some (.int xs.length) := by
  simp [evalBody, evalBodyArgs, lenx, hx, Val.bytes]

theorem eb_idx {xs : List Nat} {k : Nat} (hx : evalBody F env x = some (.bytes xs))
    (hk : evalBody F env y = some (.int k)) (hlt : k < xs.length) :
    evalBody F env (idx x y) = some (.int (byteAt xs k)) := by
  simp [evalBody, idx, hx, hk, Val.bytes, hlt, byteAt_eq_getElem xs k hlt]

theorem eb_idx_get {xs : List Nat} {k : Nat} (hx : evalBody F env x = some (.bytes xs))
    (hk : evalBody F env y = some (.int k)) (hlt : k < xs.length) :
    evalBody F env (idx x y) = some (.int (xs[k]'hlt)) := by
  simp [evalBody, idx, hx, hk, Val.bytes, hlt]

theorem eb_call {f : String} {xs : List SExpr} {vs : List Val} {val : Val}
    (hlen : (f == "len") = false)
    (hargs : evalBodyArgs F env (argList xs) = some vs)
    (hf : F f vs = some val) :
    evalBody F env (c f xs) = some val := by
  simp [evalBody, c, hargs, hlen, hf]

theorem el_nil : evalBodyArgs F env (argList []) = some [] := rfl

theorem el_cons {xs : List SExpr} {v0 : Val} {vs : List Val}
    (h0 : evalBody F env x = some v0)
    (hr : evalBodyArgs F env (argList xs) = some vs) :
    evalBodyArgs F env (argList (x :: xs)) = some (v0 :: vs) := by
  simp [argList, evalBodyArgs, h0, hr]

end EvalLemmas

/-! ## The 46 canonical contract definitions (`def_f6 .. def_f0`) -/
def def_f6 : Def :=
  let e0 := (b "*" (n 2) (v "a3"))
  let e1 := (b "/" (v "a0") (n 42535295865117307932921825928971026432))
  let e2 := (b "%" (v "a0") (n 42535295865117307932921825928971026432))
  let e3 := (b "*" (n 2) (v "a2"))
  let e4 := (b "-" (v "a4") (n 1))
  let e5 := (b "*" (n 2) e2)
  let e6 := (b "%" e3 (n 85070591730234615865843651857942052864))
  let e7 := (b "+" e0 e1)
  ⟨"f6", ["a0", "a1", "a2", "a3", "a4", "a5"], (ite_ (b "==" (v "a4") (n 0)) (ite_ (b "==" (v "a5") (n 0)) (v "a2") (v "a3")) (ite_ (b ">=" e7 (v "a1")) (c "f6" [e5, (v "a1"), (b "+" e6 (n 1)), (b "-" e7 (v "a1")), e4, (v "a5")]) (c "f6" [e5, (v "a1"), e6, e7, e4, (v "a5")])))⟩

def def_f5 : Def := ⟨"f5", ["a0", "a1"], (b "%" (c "f6" [(v "a0"), (v "a1"), (n 0), (n 0), (n 126), (n 0)]) (n 18446744073709551616))⟩

def def_f7 : Def := ⟨"f7", ["a0", "a1"], (b "/" (c "f6" [(v "a0"), (v "a1"), (n 0), (n 0), (n 126), (n 0)]) (n 18446744073709551616))⟩

def def_f8 : Def := ⟨"f8", ["a0", "a1"], (b "/" (c "f6" [(v "a0"), (v "a1"), (n 0), (n 0), (n 126), (n 1)]) (n 18446744073709551616))⟩

def def_f9 : Def := ⟨"f9", ["a0", "a1"], (b "%" (c "f6" [(v "a0"), (v "a1"), (n 0), (n 0), (n 126), (n 1)]) (n 18446744073709551616))⟩

def def_f4 : Def :=
  let e0 := (c "f7" [(v "a0"), (v "a1")])
  let e1 := (c "f5" [(v "a0"), (v "a1")])
  let e2 := (b "==" (v "a3") (n 0))
  let e3 := (b "-" (n 4611686018427387903) e0)
  ⟨"f4", ["a0", "a1", "a2", "a3"], (ite_ (b ">=" e0 (n 4611686018427387904)) (n 0) (ite_ (andx (b "==" (c "f8" [(v "a0"), (v "a1")]) (n 0)) (b "==" (c "f9" [(v "a0"), (v "a1")]) (n 0))) (ite_ (b "==" e1 (n 0)) (ite_ e2 (b "-" (n 4611686018427387904) e0) (n 0)) (ite_ e2 e3 (b "-" (n 18446744073709551616) e1))) (ite_ (b "==" (v "a2") (n 0)) (n 0) (ite_ (andx (b "==" e0 (n 4611686018427387903)) (b "==" e1 (n 18446744073709551615))) (n 0) (ite_ e2 e3 (b "-" (n 18446744073709551615) e1))))))⟩

def def_f3 : Def :=
  let e0 := (b "-" (v "a0") (n 85070591730234615865843651857942052864))
  let e1 := (c "f7" [e0, (v "a1")])
  ⟨"f3", ["a0", "a1", "a2", "a3"], (ite_ (orx (orx (orx (b "==" (v "a0") (n 0)) (b ">=" (v "a0") (n 170141183460469231731687303715884105728))) (b "==" (v "a1") (n 0))) (b ">=" (v "a1") (n 85070591730234615865843651857942052864))) (n 0) (ite_ (b ">=" (v "a0") (n 85070591730234615865843651857942052864)) (ite_ (b ">=" e1 (n 4611686018427387904)) (n 0) (ite_ (andx (b "==" (v "a2") (n 0)) (orx (b "!=" (c "f8" [e0, (v "a1")]) (n 0)) (b "!=" (c "f9" [e0, (v "a1")]) (n 0)))) (n 0) (ite_ (b "==" (v "a3") (n 0)) (b "+" (n 4611686018427387904) e1) (c "f5" [e0, (v "a1")])))) (c "f4" [(b "-" (n 85070591730234615865843651857942052864) (v "a0")), (v "a1"), (v "a2"), (v "a3")])))⟩

def def_f11 : Def :=
  let e0 := (b "+" (v "a0") (v "a1"))
  ⟨"f11", ["a0", "a1"], (ite_ (orx (orx (orx (b "==" (v "a0") (n 0)) (b "==" (v "a1") (n 0))) (b ">=" (v "a0") (n 170141183460469231731687303715884105728))) (b ">=" (v "a1") (n 170141183460469231731687303715884105728))) (n 0) (ite_ (b "<=" e0 (n 85070591730234615865843651857942052864)) (n 0) (ite_ (b ">=" e0 (n 255211775190703847597530955573826158592)) (n 0) (b "-" e0 (n 85070591730234615865843651857942052864)))))⟩

def def_f10 : Def :=
  let e0 := (c "f11" [(v "a0"), (v "a1")])
  ⟨"f10", ["a0", "a1", "a2"], (ite_ (b "==" (v "a2") (n 0)) (b "/" e0 (n 18446744073709551616)) (b "%" e0 (n 18446744073709551616)))⟩

def def_f14 : Def :=
  let e0 := (b "*" (n 2) (v "a2"))
  let e1 := (b "%" (v "a1") (n 42535295865117307932921825928971026432))
  let e2 := (b "-" (v "a3") (n 1))
  let e3 := (b "+" e0 (v "a0"))
  let e4 := (b "*" (n 2) e1)
  ⟨"f14", ["a0", "a1", "a2", "a3"], (ite_ (b "==" (v "a3") (n 0)) (v "a2") (ite_ (b ">=" (v "a2") (n 42535295865117307932921825928971026432)) (n 85070591730234615865843651857942052864) (ite_ (b "==" (b "/" (v "a1") (n 42535295865117307932921825928971026432)) (n 1)) (ite_ (b ">=" e3 (n 85070591730234615865843651857942052864)) (n 85070591730234615865843651857942052864) (c "f14" [(v "a0"), e4, e3, e2])) (c "f14" [(v "a0"), e4, e0, e2]))))⟩

def def_f13 : Def := ⟨"f13", ["a0", "a1"], (b "%" (c "f14" [(v "a0"), (v "a1"), (n 0), (n 126)]) (n 18446744073709551616))⟩

def def_f15 : Def := ⟨"f15", ["a0", "a1"], (b "/" (c "f14" [(v "a0"), (v "a1"), (n 0), (n 126)]) (n 18446744073709551616))⟩

def def_f12 : Def :=
  let e0 := (b "-" (n 85070591730234615865843651857942052864) (v "a1"))
  let e1 := (b "-" (v "a1") (n 85070591730234615865843651857942052864))
  let e2 := (b "==" (v "a2") (n 0))
  let e3 := (c "f15" [(v "a0"), e0])
  let e4 := (c "f15" [(v "a0"), e1])
  let e5 := (c "f13" [(v "a0"), e0])
  ⟨"f12", ["a0", "a1", "a2"], (ite_ (orx (orx (orx (b "==" (v "a0") (n 0)) (b ">=" (v "a0") (n 85070591730234615865843651857942052864))) (b "==" (v "a1") (n 0))) (b ">=" (v "a1") (n 170141183460469231731687303715884105728))) (n 0) (ite_ (b ">=" (v "a1") (n 85070591730234615865843651857942052864)) (ite_ (b ">=" e4 (n 4611686018427387904)) (n 0) (ite_ e2 (b "+" (n 4611686018427387904) e4) (c "f13" [(v "a0"), e1]))) (ite_ (b ">=" e3 (n 4611686018427387904)) (n 0) (ite_ (b "==" e5 (n 0)) (ite_ e2 (b "-" (n 4611686018427387904) e3) (n 0)) (ite_ e2 (b "-" (n 4611686018427387903) e3) (b "-" (n 18446744073709551616) e5))))))⟩

def def_f17 : Def := ⟨"f17", ["a0", "a1", "a2"], (ite_ (orx (b ">=" (v "a1") (v "a2")) (b ">=" (v "a1") (lenx (v "a0")))) (v "a2") (ite_ (b "==" (idx (v "a0") (v "a1")) (n 32)) (v "a1") (c "f17" [(v "a0"), (b "+" (v "a1") (n 1)), (v "a2")])))⟩

def def_f18 : Def := ⟨"f18", ["a0", "a1", "a2"], (ite_ (orx (b ">=" (v "a1") (v "a2")) (b ">=" (v "a1") (lenx (v "a0")))) (v "a2") (ite_ (b "==" (idx (v "a0") (v "a1")) (n 32)) (c "f18" [(v "a0"), (b "+" (v "a1") (n 1)), (v "a2")]) (v "a1")))⟩

def def_f22 : Def := ⟨"f22", ["a0"], (ite_ (andx (b ">=" (v "a0") (n 48)) (b "<=" (v "a0") (n 57))) (b "-" (v "a0") (n 48)) (n 10))⟩

def def_f21 : Def :=
  let e0 := (idx (v "a0") (v "a1"))
  let e1 := (b "*" (n 10) (v "a3"))
  let e2 := (c "f22" [e0])
  let e3 := (b "+" e1 e2)
  ⟨"f21", ["a0", "a1", "a2", "a3"], (ite_ (orx (b ">=" (v "a1") (v "a2")) (b ">=" (v "a1") (lenx (v "a0")))) (v "a3") (ite_ (b ">=" e2 (n 10)) (n 85070591730234615865843651857942052864) (ite_ (b ">=" e3 (n 85070591730234615865843651857942052864)) (n 85070591730234615865843651857942052864) (c "f21" [(v "a0"), (b "+" (v "a1") (n 1)), (v "a2"), e3]))))⟩

def def_f20 : Def := ⟨"f20", ["a0", "a1", "a2"], (ite_ (orx (b ">=" (v "a1") (v "a2")) (b ">" (v "a2") (lenx (v "a0")))) (n 85070591730234615865843651857942052864) (c "f21" [(v "a0"), (v "a1"), (v "a2"), (n 0)]))⟩

def def_f19 : Def :=
  let e0 := (c "f18" [(v "a0"), (v "a1"), (v "a2")])
  let e1 := (c "f17" [(v "a0"), e0, (v "a2")])
  ⟨"f19", ["a0", "a1", "a2", "a3"], (ite_ (orx (orx (b "<" e0 (v "a1")) (b ">=" e0 (v "a2"))) (b ">=" e0 (lenx (v "a0")))) (n 85070591730234615865843651857942052864) (ite_ (orx (b "<=" e1 e0) (b ">" e1 (v "a2"))) (n 85070591730234615865843651857942052864) (ite_ (b "==" (v "a3") (n 0)) (c "f20" [(v "a0"), e0, e1]) (c "f19" [(v "a0"), e1, (v "a2"), (b "-" (v "a3") (n 1))]))))⟩

def def_f16 : Def :=
  let e0 := (c "f18" [(v "a0"), (v "a1"), (v "a2")])
  let e1 := (c "f17" [(v "a0"), e0, (v "a2")])
  ⟨"f16", ["a0", "a1", "a2", "a3"], (ite_ (orx (orx (b "<" e0 (v "a1")) (b ">=" e0 (v "a2"))) (b ">=" e0 (lenx (v "a0")))) (n 85070591730234615865843651857942052864) (ite_ (andx (b "==" e1 (b "+" e0 (n 1))) (b "==" (idx (v "a0") e0) (n 115))) (c "f19" [(v "a0"), e1, (v "a2"), (v "a3")]) (n 85070591730234615865843651857942052864)))⟩

def def_f25 : Def := ⟨"f25", ["a0", "a1"], (ite_ (b ">=" (v "a1") (lenx (v "a0"))) (lenx (v "a0")) (ite_ (b "==" (idx (v "a0") (v "a1")) (n 10)) (v "a1") (c "f25" [(v "a0"), (b "+" (v "a1") (n 1))])))⟩

def def_f24 : Def :=
  let e0 := (c "f25" [(v "a0"), (v "a1")])
  ⟨"f24", ["a0", "a1"], (ite_ (b "<" e0 (lenx (v "a0"))) (b "+" e0 (n 1)) (lenx (v "a0")))⟩

def def_f26 : Def :=
  let e0 := (c "f25" [(v "a0"), (v "a1")])
  let e1 := (b "-" e0 (n 1))
  ⟨"f26", ["a0", "a1"], (ite_ (andx (andx (b "<" e0 (lenx (v "a0"))) (b ">" e0 (v "a1"))) (b "==" (idx (v "a0") e1) (n 13))) e1 e0)⟩

def def_f23 : Def :=
  let e0 := (c "f24" [(v "a0"), (v "a1")])
  let e1 := (c "f26" [(v "a0"), (v "a1")])
  let e2 := (c "f18" [(v "a0"), (v "a1"), e1])
  ⟨"f23", ["a0", "a1", "a2"], (ite_ (b ">=" (v "a1") (lenx (v "a0"))) (lenx (v "a0")) (ite_ (orx (orx (orx (b "<=" e0 (v "a1")) (b ">" e0 (lenx (v "a0")))) (b "<" e1 (v "a1"))) (b ">" e1 e0)) (lenx (v "a0")) (ite_ (orx (b "<" e2 (v "a1")) (b ">=" e2 e1)) (c "f23" [(v "a0"), e0, (v "a2")]) (ite_ (b "==" (v "a2") (n 0)) (v "a1") (c "f23" [(v "a0"), e0, (b "-" (v "a2") (n 1))])))))⟩

def def_f32 : Def := ⟨"f32", ["a0"], (ite_ (andx (b ">=" (v "a0") (n 48)) (b "<=" (v "a0") (n 57))) (b "-" (v "a0") (n 48)) (ite_ (andx (b ">=" (v "a0") (n 65)) (b "<=" (v "a0") (n 70))) (b "-" (v "a0") (n 55)) (ite_ (andx (b ">=" (v "a0") (n 97)) (b "<=" (v "a0") (n 102))) (b "-" (v "a0") (n 87)) (n 16))))⟩

def def_f31 : Def :=
  let e0 := (idx (v "a0") (v "a1"))
  let e1 := (b "*" (n 16) (v "a3"))
  let e2 := (c "f32" [e0])
  let e3 := (b "+" e1 e2)
  ⟨"f31", ["a0", "a1", "a2", "a3"], (ite_ (orx (b ">=" (v "a1") (v "a2")) (b ">=" (v "a1") (lenx (v "a0")))) (v "a3") (ite_ (b ">=" e2 (n 16)) (n 85070591730234615865843651857942052864) (ite_ (b ">=" e3 (n 85070591730234615865843651857942052864)) (n 85070591730234615865843651857942052864) (c "f31" [(v "a0"), (b "+" (v "a1") (n 1)), (v "a2"), e3]))))⟩

def def_f30 : Def :=
  let e0 := (b "+" (v "a1") (n 2))
  ⟨"f30", ["a0", "a1", "a2"], (ite_ (orx (b ">=" (v "a1") (v "a2")) (b ">" (v "a2") (lenx (v "a0")))) (n 85070591730234615865843651857942052864) (ite_ (andx (andx (b "<" e0 (v "a2")) (b "==" (idx (v "a0") (v "a1")) (n 48))) (b "==" (idx (v "a0") (b "+" (v "a1") (n 1))) (n 120))) (c "f31" [(v "a0"), e0, (v "a2"), (n 0)]) (c "f21" [(v "a0"), (v "a1"), (v "a2"), (n 0)])))⟩

def def_f29 : Def :=
  let e0 := (b "+" (v "a1") (n 1))
  let e1 := (c "f30" [(v "a0"), (v "a1"), (v "a2")])
  let e2 := (c "f30" [(v "a0"), e0, (v "a2")])
  ⟨"f29", ["a0", "a1", "a2"], (ite_ (orx (b ">=" (v "a1") (v "a2")) (b ">" (v "a2") (lenx (v "a0")))) (n 0) (ite_ (b "==" (idx (v "a0") (v "a1")) (n 45)) (ite_ (b ">=" e2 (n 85070591730234615865843651857942052864)) (n 0) (b "-" (n 85070591730234615865843651857942052864) e2)) (ite_ (b ">=" e1 (n 85070591730234615865843651857942052864)) (n 0) (b "+" (n 85070591730234615865843651857942052864) e1))))⟩

def def_f28 : Def :=
  let e0 := (c "f18" [(v "a0"), (v "a1"), (v "a2")])
  let e1 := (c "f17" [(v "a0"), e0, (v "a2")])
  ⟨"f28", ["a0", "a1", "a2", "a3"], (ite_ (orx (orx (b "<" e0 (v "a1")) (b ">=" e0 (v "a2"))) (b ">=" e0 (lenx (v "a0")))) (n 85070591730234615865843651857942052864) (ite_ (orx (b "<=" e1 e0) (b ">" e1 (v "a2"))) (n 0) (ite_ (b "==" (v "a3") (n 0)) (c "f29" [(v "a0"), e0, e1]) (c "f28" [(v "a0"), e1, (v "a2"), (b "-" (v "a3") (n 1))]))))⟩

def def_f27 : Def :=
  let e0 := (c "f18" [(v "a0"), (v "a1"), (v "a2")])
  let e1 := (c "f17" [(v "a0"), e0, (v "a2")])
  ⟨"f27", ["a0", "a1", "a2", "a3"], (ite_ (orx (orx (b "<" e0 (v "a1")) (b ">=" e0 (v "a2"))) (b ">=" e0 (lenx (v "a0")))) (n 0) (ite_ (andx (b "==" e1 (b "+" e0 (n 1))) (b "==" (idx (v "a0") e0) (n 114))) (c "f28" [(v "a0"), e1, (v "a2"), (v "a3")]) (n 0)))⟩

def def_f2 : Def :=
  let e0 := (c "f23" [(v "a0"), (n 0), (v "a3")])
  let e1 := (c "f26" [(v "a0"), e0])
  let e2 := (c "f16" [(v "a0"), e0, e1, (n 0)])
  let e3 := (c "f16" [(v "a0"), e0, e1, (n 2)])
  let e4 := (c "f16" [(v "a0"), e0, e1, (n 1)])
  let e5 := (c "f16" [(v "a0"), e0, e1, (n 3)])
  let e6 := (c "f27" [(v "a0"), e0, e1, (v "a2")])
  let e7 := (c "f16" [(v "a0"), e0, e1, (n 4)])
  let e8 := (c "f2" [(v "a0"), (v "a1"), (v "a2"), e2, (n 0)])
  let e9 := (c "f2" [(v "a0"), (v "a1"), (v "a2"), e2, (n 1)])
  let e10 := (c "f2" [(v "a0"), (v "a1"), (v "a2"), e3, (n 0)])
  let e11 := (c "f2" [(v "a0"), (v "a1"), (v "a2"), e3, (n 1)])
  let e12 := (b "*" e8 (n 18446744073709551616))
  let e13 := (b "*" e10 (n 18446744073709551616))
  let e14 := (b "+" e12 e9)
  let e15 := (b "+" e13 e11)
  let e16 := (c "f12" [e4, e14, (n 0)])
  let e17 := (c "f12" [e4, e14, (n 1)])
  let e18 := (c "f12" [e5, e15, (n 0)])
  let e19 := (c "f12" [e5, e15, (n 1)])
  let e20 := (b "*" e16 (n 18446744073709551616))
  let e21 := (b "*" e18 (n 18446744073709551616))
  let e22 := (b "+" e20 e17)
  let e23 := (b "+" e21 e19)
  ⟨"f2", ["a0", "a1", "a2", "a3", "a4"], (ite_ (b ">=" e0 (lenx (v "a0"))) (n 0) (ite_ (orx (b "<" e1 e0) (b ">" e1 (lenx (v "a0")))) (n 0) (ite_ (b "<" (v "a3") (v "a1")) (ite_ (b "==" (v "a4") (n 0)) (b "/" e6 (n 18446744073709551616)) (b "%" e6 (n 18446744073709551616))) (ite_ (b ">=" e2 (v "a3")) (n 0) (ite_ (b "==" e4 (n 0)) (n 0) (ite_ (b ">=" e3 (v "a3")) (n 0) (ite_ (b "==" e5 (n 0)) (n 0) (ite_ (b "==" e7 (n 0)) (n 0) (c "f3" [(b "+" (b "*" (c "f10" [e22, e23, (n 0)]) (n 18446744073709551616)) (c "f10" [e22, e23, (n 1)])), e7, (ite_ (b "==" (v "a2") (n 0)) (n 1) (n 0)), (v "a4")])))))))))⟩

def def_f34 : Def :=
  let e0 := (c "f23" [(v "a0"), (n 0), (v "a2")])
  let e1 := (c "f26" [(v "a0"), e0])
  ⟨"f34", ["a0", "a1", "a2", "a3"], (ite_ (b ">=" (v "a2") (v "a3")) (n 0) (ite_ (b ">=" e0 (lenx (v "a0"))) (n 0) (ite_ (orx (b "<" e1 e0) (b ">" e1 (lenx (v "a0")))) (n 0) (ite_ (b "==" (c "f16" [(v "a0"), e0, e1, (n 0)]) (v "a1")) (n 1) (ite_ (b "==" (c "f16" [(v "a0"), e0, e1, (n 2)]) (v "a1")) (n 1) (c "f34" [(v "a0"), (v "a1"), (b "+" (v "a2") (n 1)), (v "a3")]))))))⟩

def def_f33 : Def :=
  let e0 := (b "+" (v "a3") (n 1))
  let e1 := (c "f33" [(v "a0"), (v "a1"), (v "a2"), e0, (v "a4")])
  ⟨"f33", ["a0", "a1", "a2", "a3", "a4"], (ite_ (b ">=" e0 (v "a4")) (n 1) (ite_ (b "==" (c "f34" [(v "a0"), (v "a3"), e0, (v "a4")]) (n 1)) e1 (ite_ (andx (b "==" (c "f2" [(v "a0"), (v "a1"), (v "a2"), (v "a3"), (n 0)]) (n 0)) (b "==" (c "f2" [(v "a0"), (v "a1"), (v "a2"), (v "a3"), (n 1)]) (n 0))) (n 0) e1)))⟩

def def_f1 : Def :=
  let e0 := (b "-" (v "a2") (n 1))
  let e1 := (b "+" (v "a3") (n 1))
  let e2 := (c "f2" [(v "a0"), (v "a1"), (v "a3"), e0, (n 0)])
  let e3 := (c "f2" [(v "a0"), (v "a1"), (v "a3"), e0, (n 1)])
  let e4 := (c "f1" [(v "a0"), (v "a1"), (v "a2"), e1, (v "a4")])
  ⟨"f1", ["a0", "a1", "a2", "a3", "a4"], (ite_ (b ">=" (v "a3") (v "a4")) (n 1) (ite_ (b "==" (v "a2") (n 0)) (n 0) (ite_ (b "==" (c "f33" [(v "a0"), (v "a1"), (v "a3"), (v "a1"), (v "a2")]) (n 0)) (n 0) (ite_ (b "==" (v "a3") (n 0)) (ite_ (orx (andx (b "==" e2 (n 0)) (b "==" e3 (n 0))) (b ">=" e2 (n 4611686018427387904))) (n 0) e4) (ite_ (orx (b "!=" e2 (n 4611686018427387904)) (b "!=" e3 (n 0))) (n 0) e4)))))⟩

def def_f36 : Def :=
  let e0 := (c "f18" [(v "a0"), (v "a1"), (v "a2")])
  let e1 := (c "f17" [(v "a0"), e0, (v "a2")])
  ⟨"f36", ["a0", "a1", "a2"], (ite_ (orx (orx (b "<" e0 (v "a1")) (b ">=" e0 (v "a2"))) (b ">=" e0 (lenx (v "a0")))) (n 0) (ite_ (andx (b "==" e1 (b "+" e0 (n 1))) (b "==" (idx (v "a0") e0) (n 113))) (ite_ (b ">=" (c "f18" [(v "a0"), e1, (v "a2")]) (v "a2")) (n 1) (n 0)) (n 0)))⟩

def def_f38 : Def :=
  let e0 := (c "f18" [(v "a0"), (v "a1"), (v "a2")])
  let e1 := (c "f17" [(v "a0"), e0, (v "a2")])
  ⟨"f38", ["a0", "a1", "a2", "a3"], (ite_ (orx (orx (b "<" e0 (v "a1")) (b ">=" e0 (v "a2"))) (b ">=" e0 (lenx (v "a0")))) (v "a3") (ite_ (orx (b "<=" e1 e0) (b ">" e1 (v "a2"))) (n 0) (ite_ (b ">=" (c "f20" [(v "a0"), e0, e1]) (n 85070591730234615865843651857942052864)) (n 0) (c "f38" [(v "a0"), e1, (v "a2"), (b "+" (v "a3") (n 1))]))))⟩

def def_f37 : Def :=
  let e0 := (c "f18" [(v "a0"), (v "a1"), (v "a2")])
  let e1 := (c "f17" [(v "a0"), e0, (v "a2")])
  ⟨"f37", ["a0", "a1", "a2", "a3"], (ite_ (orx (orx (b "<" e0 (v "a1")) (b ">=" e0 (v "a2"))) (b ">=" e0 (lenx (v "a0")))) (n 0) (ite_ (orx (b "!=" e1 (b "+" e0 (n 1))) (b "!=" (idx (v "a0") e0) (n 115))) (n 0) (ite_ (b "!=" (c "f38" [(v "a0"), e1, (v "a2"), (n 0)]) (n 5)) (n 0) (ite_ (b ">=" (c "f19" [(v "a0"), e1, (v "a2"), (n 0)]) (v "a3")) (n 0) (ite_ (b "==" (c "f19" [(v "a0"), e1, (v "a2"), (n 1)]) (n 0)) (n 0) (ite_ (b ">=" (c "f19" [(v "a0"), e1, (v "a2"), (n 2)]) (v "a3")) (n 0) (ite_ (b "==" (c "f19" [(v "a0"), e1, (v "a2"), (n 3)]) (n 0)) (n 0) (ite_ (b "==" (c "f19" [(v "a0"), e1, (v "a2"), (n 4)]) (n 0)) (n 0) (n 1)))))))))⟩

def def_f40 : Def :=
  let e0 := (c "f18" [(v "a0"), (v "a1"), (v "a2")])
  let e1 := (c "f17" [(v "a0"), e0, (v "a2")])
  let e2 := (c "f29" [(v "a0"), e0, e1])
  ⟨"f40", ["a0", "a1", "a2", "a3", "a4"], (ite_ (orx (orx (b "<" e0 (v "a1")) (b ">=" e0 (v "a2"))) (b ">=" e0 (lenx (v "a0")))) (ite_ (b "==" (v "a3") (n 0)) (n 0) (ite_ (andx (b ">=" (v "a3") (n 2)) (b "==" (v "a4") (n 1))) (n 0) (v "a3"))) (ite_ (orx (b "<=" e1 e0) (b ">" e1 (v "a2"))) (n 0) (ite_ (b "==" e2 (n 0)) (n 0) (c "f40" [(v "a0"), e1, (v "a2"), (b "+" (v "a3") (n 1)), (ite_ (b "==" e2 (n 85070591730234615865843651857942052864)) (n 1) (n 0))]))))⟩

def def_f39 : Def :=
  let e0 := (c "f18" [(v "a0"), (v "a1"), (v "a2")])
  let e1 := (c "f17" [(v "a0"), e0, (v "a2")])
  ⟨"f39", ["a0", "a1", "a2"], (ite_ (orx (orx (b "<" e0 (v "a1")) (b ">=" e0 (v "a2"))) (b ">=" e0 (lenx (v "a0")))) (n 0) (ite_ (andx (b "==" e1 (b "+" e0 (n 1))) (b "==" (idx (v "a0") e0) (n 114))) (c "f40" [(v "a0"), e1, (v "a2"), (n 0), (n 0)]) (n 0)))⟩

def def_f43 : Def :=
  let e0 := (c "f18" [(v "a3"), (v "a4"), (v "a5")])
  let e1 := (c "f18" [(v "a0"), (v "a1"), (v "a2")])
  let e2 := (b "<" e0 (v "a4"))
  let e3 := (b ">=" e0 (v "a5"))
  let e4 := (c "f17" [(v "a0"), e1, (v "a2")])
  let e5 := (c "f17" [(v "a3"), e0, (v "a5")])
  let e6 := (b ">=" e0 (lenx (v "a3")))
  let e7 := (c "f29" [(v "a0"), e1, e4])
  ⟨"f43", ["a0", "a1", "a2", "a3", "a4", "a5"], (ite_ (orx (orx (b "<" e1 (v "a1")) (b ">=" e1 (v "a2"))) (b ">=" e1 (lenx (v "a0")))) (ite_ (orx (orx e2 e3) e6) (n 1) (n 0)) (ite_ (orx (orx e2 e3) e6) (n 0) (ite_ (orx (orx (orx (b "<=" e4 e1) (b ">" e4 (v "a2"))) (b "<=" e5 e0)) (b ">" e5 (v "a5"))) (n 0) (ite_ (orx (b "==" e7 (n 0)) (b "!=" e7 (c "f29" [(v "a3"), e0, e5]))) (n 0) (c "f43" [(v "a0"), e4, (v "a2"), (v "a3"), e5, (v "a5")])))))⟩

def def_f42 : Def :=
  let e0 := (c "f18" [(v "a0"), (v "a1"), (v "a2")])
  let e1 := (c "f18" [(v "a3"), (v "a4"), (v "a5")])
  let e2 := (c "f17" [(v "a0"), e0, (v "a2")])
  let e3 := (c "f17" [(v "a3"), e1, (v "a5")])
  ⟨"f42", ["a0", "a1", "a2", "a3", "a4", "a5"], (ite_ (orx (orx (orx (orx (orx (b "<" e0 (v "a1")) (b ">=" e0 (v "a2"))) (b ">=" e0 (lenx (v "a0")))) (b "<" e1 (v "a4"))) (b ">=" e1 (v "a5"))) (b ">=" e1 (lenx (v "a3")))) (n 0) (ite_ (andx (andx (andx (b "==" e2 (b "+" e0 (n 1))) (b "==" (idx (v "a0") e0) (n 114))) (b "==" e3 (b "+" e1 (n 1)))) (b "==" (idx (v "a3") e1) (n 114))) (c "f43" [(v "a0"), e2, (v "a2"), (v "a3"), e3, (v "a5")]) (n 0)))⟩

def def_f41 : Def :=
  let e0 := (c "f26" [(v "a0"), (v "a1")])
  let e1 := (c "f24" [(v "a0"), (v "a1")])
  ⟨"f41", ["a0", "a1", "a2", "a3", "a4"], (ite_ (b ">=" (v "a1") (lenx (v "a0"))) (n 0) (ite_ (orx (orx (orx (b "<=" e1 (v "a1")) (b ">" e1 (lenx (v "a0")))) (b "<" e0 (v "a1"))) (b ">" e0 e1)) (n 0) (ite_ (andx (b "<" (c "f18" [(v "a0"), (v "a1"), e0]) e0) (b "==" (c "f42" [(v "a0"), (v "a1"), e0, (v "a2"), (v "a3"), (v "a4")]) (n 1))) (n 1) (c "f41" [(v "a0"), e1, (v "a2"), (v "a3"), (v "a4")]))))⟩

def def_f44 : Def :=
  let e0 := (idx (v "a0") (v "a1"))
  ⟨"f44", ["a0", "a1", "a2"], (ite_ (orx (b ">=" (v "a1") (v "a2")) (b ">=" (v "a1") (lenx (v "a0")))) (n 1) (ite_ (orx (b "<" e0 (n 32)) (b ">=" e0 (n 127))) (n 0) (c "f44" [(v "a0"), (b "+" (v "a1") (n 1)), (v "a2")])))⟩

def def_f35 : Def :=
  let e0 := (c "f26" [(v "a1"), (v "a2")])
  let e1 := (c "f24" [(v "a1"), (v "a2")])
  let e2 := (b "+" (v "a4") (v "a5"))
  let e3 := (b "==" (v "a3") (n 2))
  let e4 := (b "==" (v "a4") (n 0))
  let e5 := (b ">=" e2 (n 256))
  let e6 := (c "f18" [(v "a1"), (v "a2"), e0])
  let e7 := (c "f39" [(v "a1"), (v "a2"), e0])
  let e8 := (idx (v "a1") e6)
  ⟨"f35", ["a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7"], (ite_ (b ">=" (v "a2") (lenx (v "a1"))) (ite_ (andx (andx e3 (b ">=" (v "a4") (n 1))) (b "<=" e2 (n 256))) (ite_ (b "==" (v "a7") (n 0)) (n 1) (ite_ (b "==" (v "a7") (n 1)) (v "a4") (ite_ (b "==" (v "a7") (n 2)) (v "a5") (v "a6")))) (n 0)) (ite_ (orx (orx (orx (b "<=" e1 (v "a2")) (b ">" e1 (lenx (v "a1")))) (b "<" e0 (v "a2"))) (b ">" e0 e1)) (n 0) (ite_ (b "==" (c "f44" [(v "a1"), (v "a2"), e0]) (n 0)) (n 0) (ite_ (orx (b "<" e6 (v "a2")) (b ">=" e6 e0)) (c "f35" [(v "a0"), (v "a1"), e1, (v "a3"), (v "a4"), (v "a5"), (v "a6"), (v "a7")]) (ite_ e3 (n 0) (ite_ (b "!=" (c "f17" [(v "a1"), e6, e0]) (b "+" e6 (n 1))) (n 0) (ite_ (b "==" e8 (n 114)) (ite_ (orx (b "!=" (v "a3") (n 0)) e5) (n 0) (ite_ (b "==" e7 (n 0)) (n 0) (ite_ (b "==" (c "f41" [(v "a0"), (n 0), (v "a1"), (v "a2"), e0]) (n 0)) (n 0) (c "f35" [(v "a0"), (v "a1"), e1, (n 0), (b "+" (v "a4") (n 1)), (v "a5"), (ite_ (b ">" e7 (v "a6")) e7 (v "a6")), (v "a7")])))) (ite_ (b "==" e8 (n 115)) (ite_ (orx e4 e5) (n 0) (ite_ (b "==" (c "f37" [(v "a1"), (v "a2"), e0, e2]) (n 0)) (n 0) (c "f35" [(v "a0"), (v "a1"), e1, (n 1), (v "a4"), (b "+" (v "a5") (n 1)), (v "a6"), (v "a7")]))) (ite_ (b "==" e8 (n 113)) (ite_ (orx e4 (b "==" (c "f36" [(v "a1"), (v "a2"), e0]) (n 0))) (n 0) (c "f35" [(v "a0"), (v "a1"), e1, (n 2), (v "a4"), (v "a5"), (v "a6"), (v "a7")])) (n 0))))))))))⟩

def def_f45 : Def :=
  let e0 := (c "f26" [(v "a0"), (v "a1")])
  let e1 := (c "f24" [(v "a0"), (v "a1")])
  let e2 := (c "f45" [(v "a0"), e1])
  ⟨"f45", ["a0", "a1"], (ite_ (b ">=" (v "a1") (lenx (v "a0"))) (n 1) (ite_ (orx (orx (orx (b "<=" e1 (v "a1")) (b ">" e1 (lenx (v "a0")))) (b "<" e0 (v "a1"))) (b ">" e0 e1)) (n 0) (ite_ (b "==" (c "f44" [(v "a0"), (v "a1"), e0]) (n 0)) (n 0) (ite_ (b ">=" (c "f18" [(v "a0"), (v "a1"), e0]) e0) e2 (ite_ (b "==" (c "f39" [(v "a0"), (v "a1"), e0]) (n 0)) (n 0) e2)))))⟩

def def_f0 : Def :=
  let e0 := (c "f35" [(v "a0"), (v "a1"), (n 0), (n 0), (n 0), (n 0), (n 0), (n 1)])
  let e1 := (c "f35" [(v "a0"), (v "a1"), (n 0), (n 0), (n 0), (n 0), (n 0), (n 2)])
  let e2 := (c "f35" [(v "a0"), (v "a1"), (n 0), (n 0), (n 0), (n 0), (n 0), (n 3)])
  let e3 := (b "+" e0 e1)
  ⟨"f0", ["a0", "a1"], (ite_ (b "==" (c "f45" [(v "a0"), (n 0)]) (n 0)) (n 0) (ite_ (b "==" (c "f35" [(v "a0"), (v "a1"), (n 0), (n 0), (n 0), (n 0), (n 0), (n 0)]) (n 0)) (n 0) (ite_ (orx (orx (orx (b ">" e0 (n 256)) (b ">" e1 (n 256))) (b ">" e3 (n 256))) (b ">" e2 (n 1048576))) (n 0) (c "f1" [(v "a1"), e0, e3, (n 0), e2]))))⟩

/-! ## Exact 46-equation `Shape` predicate and `specFn` oracle -/

private instance : DecidableEq Def := fun a b =>
  if h1 : a.name = b.name then
    if h2 : a.params = b.params then
      if h3 : a.body = b.body then
        isTrue (by cases a; cases b; simp_all)
      else isFalse (fun h => h3 (congrArg Def.body h))
    else isFalse (fun h => h2 (congrArg Def.params h))
  else isFalse (fun h => h1 (congrArg Def.name h))

def expectedDefs : List Def := [
  def_f6, def_f5, def_f7, def_f8, def_f9, def_f4, def_f3,
  def_f11, def_f10, def_f14, def_f13, def_f15, def_f12,
  def_f17, def_f18, def_f22, def_f21, def_f20, def_f19, def_f16,
  def_f25, def_f24, def_f26, def_f23,
  def_f32, def_f31, def_f30, def_f29, def_f28, def_f27,
  def_f2, def_f34, def_f33, def_f1,
  def_f36, def_f38, def_f37, def_f40, def_f39, def_f43, def_f42,
  def_f41, def_f44, def_f35, def_f45, def_f0
]

def Shape (ds : List Def) : Prop :=
  ∀ d ∈ expectedDefs, findDef ds d.name = some d

instance (ds : List Def) : Decidable (Shape ds) := by
  unfold Shape; infer_instance

/-- Pure-Lean mirror of `f10` (`s126_add_w`). -/
def s126AddW (x y w : Nat) : Nat :=
  if w = 0 then s126Add x y / W64 else s126Add x y % W64

def asBytesList : List Val → Option (List Nat)
  | [] => some []
  | .int k :: rest =>
      if 0 ≤ k then (asBytesList rest).map (k.toNat :: ·) else none
  | _ :: _ => none

/-- Helper: extract a list of `Nat`s from `Val.bytes`. -/
def asBytes : Val → Option (List Nat)
  | .list l => asBytesList l
  | _ => none

theorem asBytesList_map (xs : List Nat) : asBytesList (xs.map fun (b : Nat) => Val.int b) = some xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [asBytesList, ih]

theorem asBytes_bytes (xs : List Nat) : asBytes (.bytes xs) = some xs :=
  asBytesList_map xs

/-- Helper: extract a nonnegative `Nat` from `Val.int`. -/
def asNat : Val → Option Nat
  | .int k => if 0 ≤ k then some k.toNat else none
  | _ => none

theorem asNat_nat (k : Nat) : asNat (.int k) = some k := by
  simp [asNat]

def onNat (v : Val) (k : Nat → Option Val) : Option Val :=
  match v with
  | .int m => if 0 ≤ m then k m.toNat else none
  | _ => none

def onBytes (v : Val) (k : List Nat → Option Val) : Option Val :=
  match v with
  | .list l => match asBytesList l with | some xs => k xs | none => none
  | _ => none

theorem onNat_nat (a : Nat) (k : Nat → Option Val) : onNat (.int a) k = k a := by
  simp [onNat]

theorem onBytes_bytes (xs : List Nat) (k : List Nat → Option Val) : onBytes (.bytes xs) k = k xs := by
  simp [onBytes, Val.bytes, asBytesList_map]

/-- Per-function pure-Lean oracles for `f0 .. f45` (separate defs avoid 46×46 pattern-match blowup). -/
def g_f6  : List Val → Option Val | [v0,v1,v2,v3,v4,v5] => onNat v0 fun x => onNat v1 fun d => onNat v2 fun q => onNat v3 fun r => onNat v4 fun k => onNat v5 fun w => some (.int (div126Loop x d q r k w)) | _ => none
def g_f5  : List Val → Option Val | [v0,v1] => onNat v0 fun n => onNat v1 fun d => some (.int ((div126Loop n d 0 0 126 0 % W64 : Nat) : Int)) | _ => none
def g_f7  : List Val → Option Val | [v0,v1] => onNat v0 fun n => onNat v1 fun d => some (.int ((div126Loop n d 0 0 126 0 / W64 : Nat) : Int)) | _ => none
def g_f8  : List Val → Option Val | [v0,v1] => onNat v0 fun n => onNat v1 fun d => some (.int ((div126Loop n d 0 0 126 1 / W64 : Nat) : Int)) | _ => none
def g_f9  : List Val → Option Val | [v0,v1] => onNat v0 fun n => onNat v1 fun d => some (.int ((div126Loop n d 0 0 126 1 % W64 : Nat) : Int)) | _ => none
def g_f4  : List Val → Option Val | [v0,v1,v2,v3] => onNat v0 fun m => onNat v1 fun d => onNat v2 fun fm => onNat v3 fun w => some (.int (s126DivNegW m d fm w)) | _ => none
def g_f3  : List Val → Option Val | [v0,v1,v2,v3] => onNat v0 fun x => onNat v1 fun d => onNat v2 fun fm => onNat v3 fun w => some (.int (s126DivW x d fm w)) | _ => none
def g_f11 : List Val → Option Val | [v0,v1] => onNat v0 fun x => onNat v1 fun y => some (.int (s126Add x y)) | _ => none
def g_f10 : List Val → Option Val | [v0,v1,v2] => onNat v0 fun x => onNat v1 fun y => onNat v2 fun w => some (.int (s126AddW x y w)) | _ => none
def g_f14 : List Val → Option Val | [v0,v1,v2,v3] => onNat v0 fun a => onNat v1 fun b => onNat v2 fun acc => onNat v3 fun k => some (.int (mul126Loop a b acc k)) | _ => none
def g_f13 : List Val → Option Val | [v0,v1] => onNat v0 fun a => onNat v1 fun b => some (.int ((mul126Loop a b 0 126 % W64 : Nat) : Int)) | _ => none
def g_f15 : List Val → Option Val | [v0,v1] => onNat v0 fun a => onNat v1 fun b => some (.int ((mul126Loop a b 0 126 / W64 : Nat) : Int)) | _ => none
def g_f12 : List Val → Option Val | [v0,v1,v2] => onNat v0 fun a => onNat v1 fun x => onNat v2 fun w => some (.int (s126MulW a x w)) | _ => none
def g_f17 : List Val → Option Val | [v0,v1,v2] => onBytes v0 fun s => onNat v1 fun p => onNat v2 fun ed => some (.int (tokEnd s p ed)) | _ => none
def g_f18 : List Val → Option Val | [v0,v1,v2] => onBytes v0 fun s => onNat v1 fun p => onNat v2 fun ed => some (.int (skipSp s p ed)) | _ => none
def g_f22 : List Val → Option Val | [v0] => onNat v0 fun c => some (.int (decDigit c)) | _ => none
def g_f21 : List Val → Option Val | [v0,v1,v2,v3] => onBytes v0 fun s => onNat v1 fun p => onNat v2 fun ed => onNat v3 fun acc => some (.int (decMag s p ed acc)) | _ => none
def g_f20 : List Val → Option Val | [v0,v1,v2] => onBytes v0 fun s => onNat v1 fun p => onNat v2 fun ed => some (.int (parseNat126 s p ed)) | _ => none
def g_f19 : List Val → Option Val | [v0,v1,v2,v3] => onBytes v0 fun s => onNat v1 fun p => onNat v2 fun ce => onNat v3 fun k => some (.int (sFieldScan s p ce k)) | _ => none
def g_f16 : List Val → Option Val | [v0,v1,v2,v3] => onBytes v0 fun s => onNat v1 fun p => onNat v2 fun ce => onNat v3 fun k => some (.int (sLineField s p ce k)) | _ => none
def g_f25 : List Val → Option Val | [v0,v1] => onBytes v0 fun s => onNat v1 fun p => some (.int (lfAt s p)) | _ => none
def g_f24 : List Val → Option Val | [v0,v1] => onBytes v0 fun s => onNat v1 fun p => some (.int (lineNext s p)) | _ => none
def g_f26 : List Val → Option Val | [v0,v1] => onBytes v0 fun s => onNat v1 fun p => some (.int (lineCend s p)) | _ => none
def g_f23 : List Val → Option Val | [v0,v1,v2] => onBytes v0 fun s => onNat v1 fun p => onNat v2 fun k => some (.int (nthNbLine s p k)) | _ => none
def g_f32 : List Val → Option Val | [v0] => onNat v0 fun c => some (.int (hexDigitVal c)) | _ => none
def g_f31 : List Val → Option Val | [v0,v1,v2,v3] => onBytes v0 fun s => onNat v1 fun p => onNat v2 fun ed => onNat v3 fun acc => some (.int (hexMag s p ed acc)) | _ => none
def g_f30 : List Val → Option Val | [v0,v1,v2] => onBytes v0 fun s => onNat v1 fun p => onNat v2 fun ed => some (.int (parseRmag s p ed)) | _ => none
def g_f29 : List Val → Option Val | [v0,v1,v2] => onBytes v0 fun s => onNat v1 fun p => onNat v2 fun ed => some (.int (parseS126 s p ed)) | _ => none
def g_f28 : List Val → Option Val | [v0,v1,v2,v3] => onBytes v0 fun s => onNat v1 fun p => onNat v2 fun ce => onNat v3 fun col => some (.int (rFieldScan s p ce col)) | _ => none
def g_f27 : List Val → Option Val | [v0,v1,v2,v3] => onBytes v0 fun s => onNat v1 fun p => onNat v2 fun ce => onNat v3 fun col => some (.int (rLineCol s p ce col)) | _ => none
def g_f2  : List Val → Option Val | [v0,v1,v2,v3,v4] => onBytes v0 fun s => onNat v1 fun ns => onNat v2 fun col => onNat v3 fun row => onNat v4 fun w => some (.int (evalColW s ns col row w)) | _ => none
def g_f34 : List Val → Option Val | [v0,v1,v2,v3] => onBytes v0 fun s => onNat v1 fun tgt => onNat v2 fun sr => onNat v3 fun tot => some (.int (rowUsedAfter s tgt sr tot)) | _ => none
def g_f33 : List Val → Option Val | [v0,v1,v2,v3,v4] => onBytes v0 fun s => onNat v1 fun ns => onNat v2 fun col => onNat v3 fun r => onNat v4 fun tot => some (.int (checkSinksCol s ns col r tot)) | _ => none
def g_f1  : List Val → Option Val | [v0,v1,v2,v3,v4] => onBytes v0 fun s => onNat v1 fun ns => onNat v2 fun tot => onNat v3 fun col => onNat v4 fun mc => some (.int (checkCols s ns tot col mc)) | _ => none
def g_f36 : List Val → Option Val | [v0,v1,v2] => onBytes v0 fun s => onNat v1 fun p => onNat v2 fun ce => some (.int (qLineValid s p ce)) | _ => none
def g_f38 : List Val → Option Val | [v0,v1,v2,v3] => onBytes v0 fun s => onNat v1 fun p => onNat v2 fun ce => onNat v3 fun seen => some (.int (sFieldsCount s p ce seen)) | _ => none
def g_f37 : List Val → Option Val | [v0,v1,v2,v3] => onBytes v0 fun s => onNat v1 fun p => onNat v2 fun ce => onNat v3 fun rl => some (.int (sLineValid s p ce rl)) | _ => none
def g_f40 : List Val → Option Val | [v0,v1,v2,v3,v4] => onBytes v0 fun s => onNat v1 fun p => onNat v2 fun ce => onNat v3 fun seen => onNat v4 fun lz => some (.int (rFieldsCount s p ce seen lz)) | _ => none
def g_f39 : List Val → Option Val | [v0,v1,v2] => onBytes v0 fun s => onNat v1 fun p => onNat v2 fun ce => some (.int (rLineCols s p ce)) | _ => none
def g_f43 : List Val → Option Val | [v0,v1,v2,v3,v4,v5] => onBytes v0 fun a => onNat v1 fun pa => onNat v2 fun ca => onBytes v3 fun b => onNat v4 fun pb => onNat v5 fun cb => some (.int (rFieldsEq a pa ca b pb cb)) | _ => none
def g_f42 : List Val → Option Val | [v0,v1,v2,v3,v4,v5] => onBytes v0 fun a => onNat v1 fun pa => onNat v2 fun ca => onBytes v3 fun b => onNat v4 fun pb => onNat v5 fun cb => some (.int (rLinesEq a pa ca b pb cb)) | _ => none
def g_f41 : List Val → Option Val | [v0,v1,v2,v3,v4] => onBytes v0 fun g => onNat v1 fun gp => onBytes v2 fun pr => onNat v3 fun rp => onNat v4 fun re => some (.int (rowInGiven g gp pr rp re)) | _ => none
def g_f44 : List Val → Option Val | [v0,v1,v2] => onBytes v0 fun s => onNat v1 fun p => onNat v2 fun ce => some (.int (lineAsciiOk s p ce)) | _ => none
def g_f35 : List Val → Option Val | [v0,v1,v2,v3,v4,v5,v6,v7] => onBytes v0 fun g => onBytes v1 fun s => onNat v2 fun p => onNat v3 fun ph => onNat v4 fun ns => onNat v5 fun nt => onNat v6 fun mc => onNat v7 fun w => some (.int (proofScan g s p ph ns nt mc w)) | _ => none
def g_f45 : List Val → Option Val | [v0,v1] => onBytes v0 fun g => onNat v1 fun p => some (.int (givenValid g p)) | _ => none
def g_f0  : List Val → Option Val | [v0,v1] => onBytes v0 fun g => onBytes v1 fun s => some (.int (refutesBytes g s)) | _ => none

def specTable : List (String × (List Val → Option Val)) := [
  ("f6", g_f6), ("f5", g_f5), ("f7", g_f7), ("f8", g_f8), ("f9", g_f9), ("f4", g_f4), ("f3", g_f3),
  ("f11", g_f11), ("f10", g_f10), ("f14", g_f14), ("f13", g_f13), ("f15", g_f15), ("f12", g_f12),
  ("f17", g_f17), ("f18", g_f18), ("f22", g_f22), ("f21", g_f21), ("f20", g_f20), ("f19", g_f19), ("f16", g_f16),
  ("f25", g_f25), ("f24", g_f24), ("f26", g_f26), ("f23", g_f23),
  ("f32", g_f32), ("f31", g_f31), ("f30", g_f30), ("f29", g_f29), ("f28", g_f28), ("f27", g_f27),
  ("f2", g_f2), ("f34", g_f34), ("f33", g_f33), ("f1", g_f1),
  ("f36", g_f36), ("f38", g_f38), ("f37", g_f37), ("f40", g_f40), ("f39", g_f39), ("f43", g_f43), ("f42", g_f42),
  ("f41", g_f41), ("f44", g_f44), ("f35", g_f35), ("f45", g_f45), ("f0", g_f0)
]

def specFn (f : String) (vs : List Val) : Option Val :=
  match specTable.lookup f with
  | some g => g vs
  | none => none

def ValidCall (ds : List Def) (name : String) : Prop :=
  ∀ vs val, specFn name vs = some val →
    ∀ env args, Values ds env args vs → Value ds env (.call name args) val

def only (names : List String) : Oracle :=
  fun f vs => if names.contains f then specFn f vs else none

theorem only_ok {ds : List Def} {names : List String}
    (hall : ∀ f ∈ names, ValidCall ds f) :
    OracleOk ds (only names) := by
  intro f vs val _ h env args hargs
  unfold only at h
  by_cases hm : names.contains f = true
  · rw [ite_eq_left_iff.mpr fun h0 => absurd hm h0] at h
    exact hall f (List.mem_of_elem_eq_true hm) vs val h env args hargs
  · rw [ite_eq_right_iff.mpr fun h0 => absurd h0 hm] at h; contradiction

private theorem asBytesList_eq : ∀ l xs, asBytesList l = some xs → l = xs.map fun (b : Nat) => Val.int b
  | [], xs, h => by unfold asBytesList at h; injection h with h; subst h; rfl
  | .int k :: rest, xs, h => by
    unfold asBytesList at h
    by_cases hk : 0 ≤ k
    · rw [ite_eq_left_iff.mpr fun h0 => absurd hk h0] at h
      cases hr : asBytesList rest with
      | none => rw [hr] at h; contradiction
      | some rxs =>
        rw [hr] at h; injection h with h; subst h
        simp [asBytesList_eq rest rxs hr, Int.toNat_of_nonneg hk]
    · rw [ite_eq_right_iff.mpr fun h0 => absurd h0 hk] at h; contradiction
  | .bool _ :: _, _, h | .word _ :: _, _, h | .counter _ :: _, _, h | .list _ :: _, _, h | .record _ :: _, _, h => by
    unfold asBytesList at h; contradiction

theorem onNat_elim {v : Val} {k : Nat → Option Val} {val : Val} (h : onNat v k = some val) :
    ∃ a : Nat, v = .int a ∧ k a = some val := by
  cases v with
  | int m =>
    dsimp only [onNat] at h
    by_cases hm : 0 ≤ m
    · rw [ite_eq_left_iff.mpr fun h0 => absurd hm h0] at h
      exact ⟨m.toNat, congrArg Val.int (Int.toNat_of_nonneg hm).symm, h⟩
    · rw [ite_eq_right_iff.mpr fun h0 => absurd h0 hm] at h; contradiction
  | _ => dsimp only [onNat] at h; contradiction

theorem onBytes_elim {v : Val} {k : List Nat → Option Val} {val : Val} (h : onBytes v k = some val) :
    ∃ xs : List Nat, v = .bytes xs ∧ k xs = some val := by
  cases v with
  | list l =>
    dsimp only [onBytes] at h
    cases hr : asBytesList l with
    | none => rw [hr] at h; contradiction
    | some xs =>
      rw [hr] at h
      exact ⟨xs, congrArg Val.list (asBytesList_eq l xs hr), h⟩
  | _ => dsimp only [onBytes] at h; contradiction

theorem eb_lookup {name : String} {g : List Val → Option Val}
    (hl : specTable.lookup name = some g) {vs : List Val} :
    specFn name vs = g vs := by
  unfold specFn; rw [hl]


/-! ## Generic `Value` transport removing `.letx` and renaming definitions -/

def renameExpr (ren : String → String) : SExpr → SExpr
  | .num n => .num n
  | .name x => .name x
  | .bin op a b => .bin op (renameExpr ren a) (renameExpr ren b)
  | .ifx c a b => .ifx (renameExpr ren c) (renameExpr ren a) (renameExpr ren b)
  | .index a i => .index (renameExpr ren a) (renameExpr ren i)
  | .call f args =>
    let f' := if f == "len" || own.contains f then f else ren f
    .call f' (renameExpr ren args)
  | .list items => .list (renameExpr ren items)
  | .nil => .nil
  | .cons a rest => .cons (renameExpr ren a) (renameExpr ren rest)
  | .letx x e rest => .letx x (renameExpr ren e) (renameExpr ren rest)
  | .each e x a b => .each (renameExpr ren e) x (renameExpr ren a) (renameExpr ren b)
  | .slice a lo hi => .slice (renameExpr ren a) (renameExpr ren lo) (renameExpr ren hi)
  | .withx a puts => .withx (renameExpr ren a) (renameExpr ren puts)
  | .record names items => .record names (renameExpr ren items)
  | .field e nm => .field (renameExpr ren e) nm
  | .theNumber g x a b cond =>
    .theNumber g x (renameExpr ren a) (renameExpr ren b) (renameExpr ren cond)
  | .thePower g x cond => .thePower g x (renameExpr ren cond)

def freeVars : SExpr → List String
  | .num _ | .nil => []
  | .name x => [x]
  | .bin _ a b | .index a b | .cons a b => freeVars a ++ freeVars b
  | .ifx c a b | .slice c a b => freeVars c ++ freeVars a ++ freeVars b
  | .call _ args | .list args => freeVars args
  | .letx x e rest => freeVars e ++ (freeVars rest).filter (· != x)
  | .each b x lo hi => freeVars lo ++ freeVars hi ++ (freeVars b).filter (· != x)
  | _ => []

def noCapture (fv : List String) : SExpr → Bool
  | .num _ | .name _ | .nil => true
  | .bin _ a b | .index a b | .cons a b => noCapture fv a && noCapture fv b
  | .ifx c a b | .slice c a b => noCapture fv c && noCapture fv a && noCapture fv b
  | .call _ args | .list args => noCapture fv args
  | .letx x e rest => !fv.contains x && noCapture fv e && noCapture fv rest
  | .each b x lo hi => !fv.contains x && noCapture fv lo && noCapture fv hi && noCapture fv b
  | _ => false

def isCoreExpr : SExpr → Bool
  | .num _ | .name _ | .nil => true
  | .bin _ a b | .index a b | .cons a b => isCoreExpr a && isCoreExpr b
  | .ifx c a b | .slice c a b => isCoreExpr c && isCoreExpr a && isCoreExpr b
  | .call _ args | .list args => isCoreExpr args
  | .letx _ e rest => isCoreExpr e && isCoreExpr rest
  | .each b _ lo hi => isCoreExpr lo && isCoreExpr hi && isCoreExpr b
  | _ => false

def callsIn (names : List String) : SExpr → Bool
  | .num _ | .name _ | .nil => true
  | .bin _ a b | .index a b | .cons a b => callsIn names a && callsIn names b
  | .ifx c a b | .slice c a b => callsIn names c && callsIn names a && callsIn names b
  | .call f args => (f == "len" || own.contains f || names.contains f) && callsIn names args
  | .list args => callsIn names args
  | .letx _ e rest => callsIn names e && callsIn names rest
  | .each b _ lo hi => callsIn names lo && callsIn names hi && callsIn names b
  | _ => false

def substExpr (x : String) (e' : SExpr) : SExpr → SExpr
  | .num n => .num n
  | .name y => if y == x then e' else .name y
  | .bin op a b => .bin op (substExpr x e' a) (substExpr x e' b)
  | .ifx c a b => .ifx (substExpr x e' c) (substExpr x e' a) (substExpr x e' b)
  | .slice a lo hi => .slice (substExpr x e' a) (substExpr x e' lo) (substExpr x e' hi)
  | .index a i => .index (substExpr x e' a) (substExpr x e' i)
  | .call f args => .call f (substExpr x e' args)
  | .list items => .list (substExpr x e' items)
  | .nil => .nil
  | .cons a rest => .cons (substExpr x e' a) (substExpr x e' rest)
  | .letx y a b => .letx y (substExpr x e' a) (if y == x then b else substExpr x e' b)
  | .each b y lo hi => .each (if y == x then b else substExpr x e' b) y (substExpr x e' lo) (substExpr x e' hi)
  | other => other

def unletExpr : SExpr → SExpr
  | .num n => .num n
  | .name y => .name y
  | .bin op a b => .bin op (unletExpr a) (unletExpr b)
  | .ifx c a b => .ifx (unletExpr c) (unletExpr a) (unletExpr b)
  | .slice a lo hi => .slice (unletExpr a) (unletExpr lo) (unletExpr hi)
  | .index a i => .index (unletExpr a) (unletExpr i)
  | .call f args => .call f (unletExpr args)
  | .list items => .list (unletExpr items)
  | .nil => .nil
  | .cons a rest => .cons (unletExpr a) (unletExpr rest)
  | .letx x e rest => substExpr x (unletExpr e) (unletExpr rest)
  | .each b y lo hi => .each (unletExpr b) y (unletExpr lo) (unletExpr hi)
  | other => other

def noLetShadow : SExpr → Bool
  | .num _ | .name _ | .nil => true
  | .bin _ a b | .index a b | .cons a b => noLetShadow a && noLetShadow b
  | .ifx c a b | .slice c a b => noLetShadow c && noLetShadow a && noLetShadow b
  | .call _ args | .list args => noLetShadow args
  | .letx _ e rest =>
    noLetShadow e && noLetShadow rest && noCapture (freeVars (unletExpr e)) (unletExpr rest)
  | .each b _ lo hi => noLetShadow lo && noLetShadow hi && noLetShadow b
  | _ => false

private theorem freeVars_rename (ren : String → String) :
    ∀ (e : SExpr), freeVars (renameExpr ren e) = freeVars e
  | .num _ | .nil => rfl
  | .name _ => rfl
  | .bin _ a b | .index a b | .cons a b => by simp [renameExpr, freeVars, freeVars_rename ren a, freeVars_rename ren b]
  | .ifx c a b | .slice c a b => by simp [renameExpr, freeVars, freeVars_rename ren c, freeVars_rename ren a, freeVars_rename ren b]
  | .call _ args | .list args => by simp [renameExpr, freeVars, freeVars_rename ren args]
  | .letx _ e rest => by simp [renameExpr, freeVars, freeVars_rename ren e, freeVars_rename ren rest]
  | .each b _ lo hi => by simp [renameExpr, freeVars, freeVars_rename ren b, freeVars_rename ren lo, freeVars_rename ren hi]
  | .withx .. | .record .. | .field .. | .theNumber .. | .thePower .. => rfl

private theorem noCapture_rename (ren : String → String) (fv : List String) :
    ∀ (e : SExpr), noCapture fv (renameExpr ren e) = noCapture fv e
  | .num _ | .name _ | .nil => rfl
  | .bin _ a b | .index a b | .cons a b => by simp [renameExpr, noCapture, noCapture_rename ren fv a, noCapture_rename ren fv b]
  | .ifx c a b | .slice c a b => by simp [renameExpr, noCapture, noCapture_rename ren fv c, noCapture_rename ren fv a, noCapture_rename ren fv b]
  | .call _ args | .list args => by simp [renameExpr, noCapture, noCapture_rename ren fv args]
  | .letx _ e rest => by simp [renameExpr, noCapture, noCapture_rename ren fv e, noCapture_rename ren fv rest]
  | .each b _ lo hi => by simp [renameExpr, noCapture, noCapture_rename ren fv b, noCapture_rename ren fv lo, noCapture_rename ren fv hi]
  | .withx .. | .record .. | .field .. | .theNumber .. | .thePower .. => rfl

private theorem renameExpr_subst (ren : String → String) (x : String) (e' : SExpr) :
    ∀ (t : SExpr), renameExpr ren (substExpr x e' t) = substExpr x (renameExpr ren e') (renameExpr ren t)
  | .num _ | .nil => rfl
  | .name y => by dsimp only [substExpr, renameExpr]; split <;> rfl
  | .bin _ a b | .index a b | .cons a b => by simp [substExpr, renameExpr, renameExpr_subst ren x e' a, renameExpr_subst ren x e' b]
  | .ifx c a b | .slice c a b => by simp [substExpr, renameExpr, renameExpr_subst ren x e' c, renameExpr_subst ren x e' a, renameExpr_subst ren x e' b]
  | .call _ args | .list args => by simp [substExpr, renameExpr, renameExpr_subst ren x e' args]
  | .letx y a b => by
    dsimp only [substExpr, renameExpr]
    rw [renameExpr_subst ren x e' a]
    split
    · rfl
    · rw [renameExpr_subst ren x e' b]
  | .each b y lo hi => by
    dsimp only [substExpr, renameExpr]
    rw [renameExpr_subst ren x e' lo, renameExpr_subst ren x e' hi]
    split
    · rfl
    · rw [renameExpr_subst ren x e' b]
  | .withx .. | .record .. | .field .. | .theNumber .. | .thePower .. => rfl

private theorem isCoreExpr_rename (ren : String → String) :
    ∀ (e : SExpr), isCoreExpr (renameExpr ren e) = isCoreExpr e
  | .num _ | .name _ | .nil => rfl
  | .bin _ a b | .index a b | .cons a b => by simp [renameExpr, isCoreExpr, isCoreExpr_rename ren a, isCoreExpr_rename ren b]
  | .ifx c a b | .slice c a b => by simp [renameExpr, isCoreExpr, isCoreExpr_rename ren c, isCoreExpr_rename ren a, isCoreExpr_rename ren b]
  | .call _ args | .list args => by simp [renameExpr, isCoreExpr, isCoreExpr_rename ren args]
  | .letx _ e rest => by simp [renameExpr, isCoreExpr, isCoreExpr_rename ren e, isCoreExpr_rename ren rest]
  | .each b _ lo hi => by simp [renameExpr, isCoreExpr, isCoreExpr_rename ren b, isCoreExpr_rename ren lo, isCoreExpr_rename ren hi]
  | .withx .. | .record .. | .field .. | .theNumber .. | .thePower .. => rfl

private theorem isCoreExpr_subst (x : String) {e' : SExpr} (he' : isCoreExpr e' = true) :
    ∀ (t : SExpr), isCoreExpr t = true → isCoreExpr (substExpr x e' t) = true
  | .num _, _ | .nil, _ => rfl
  | .name y, _ => by dsimp only [substExpr]; split; exact he'; rfl
  | .bin _ a b, h | .index a b, h | .cons a b, h => by
    simp only [substExpr, isCoreExpr, Bool.and_eq_true] at h ⊢
    exact ⟨isCoreExpr_subst x he' a h.1, isCoreExpr_subst x he' b h.2⟩
  | .ifx c a b, h | .slice c a b, h => by
    simp only [substExpr, isCoreExpr, Bool.and_eq_true] at h ⊢
    exact ⟨⟨isCoreExpr_subst x he' c h.1.1, isCoreExpr_subst x he' a h.1.2⟩, isCoreExpr_subst x he' b h.2⟩
  | .call _ args, h | .list args, h => by
    simp only [substExpr, isCoreExpr] at h ⊢; exact isCoreExpr_subst x he' args h
  | .letx y a b, h => by
    simp only [substExpr, isCoreExpr, Bool.and_eq_true] at h ⊢
    refine ⟨isCoreExpr_subst x he' a h.1, ?_⟩
    split; exact h.2; exact isCoreExpr_subst x he' b h.2
  | .each b y lo hi, h => by
    simp only [substExpr, isCoreExpr, Bool.and_eq_true] at h ⊢
    refine ⟨⟨isCoreExpr_subst x he' lo h.1.1, isCoreExpr_subst x he' hi h.1.2⟩, ?_⟩
    split; exact h.2; exact isCoreExpr_subst x he' b h.2
  | .withx .., h | .record .., h | .field .., h | .theNumber .., h | .thePower .., h => by
    simp [isCoreExpr] at h

private theorem isCoreExpr_unlet :
    ∀ (e : SExpr), isCoreExpr e = true → isCoreExpr (unletExpr e) = true
  | .num _, _ | .name _, _ | .nil, _ => rfl
  | .bin _ a b, h | .index a b, h | .cons a b, h => by
    simp only [isCoreExpr, unletExpr, Bool.and_eq_true] at h ⊢
    exact ⟨isCoreExpr_unlet a h.1, isCoreExpr_unlet b h.2⟩
  | .ifx c a b, h | .slice c a b, h => by
    simp only [isCoreExpr, unletExpr, Bool.and_eq_true] at h ⊢
    exact ⟨⟨isCoreExpr_unlet c h.1.1, isCoreExpr_unlet a h.1.2⟩, isCoreExpr_unlet b h.2⟩
  | .call _ args, h | .list args, h => by
    simp only [isCoreExpr, unletExpr] at h ⊢; exact isCoreExpr_unlet args h
  | .letx x e rest, h => by
    simp only [isCoreExpr, unletExpr, Bool.and_eq_true] at h ⊢
    exact isCoreExpr_subst x (isCoreExpr_unlet e h.1) (unletExpr rest) (isCoreExpr_unlet rest h.2)
  | .each b _ lo hi, h => by
    simp only [isCoreExpr, unletExpr, Bool.and_eq_true] at h ⊢
    exact ⟨⟨isCoreExpr_unlet lo h.1.1, isCoreExpr_unlet hi h.1.2⟩, isCoreExpr_unlet b h.2⟩
  | .withx .., h | .record .., h | .field .., h | .theNumber .., h | .thePower .., h => by
    simp [isCoreExpr] at h

private theorem evalList_env_agree {ev1 ev2 : SExpr → Option Val} {env1 env2 : List (String × Val)}
    (h : ∀ e, isCoreExpr e = true → (∀ z ∈ freeVars e, env1.lookup z = env2.lookup z) → ev1 e = ev2 e) :
    ∀ args, isCoreExpr args = true → (∀ z ∈ freeVars args, env1.lookup z = env2.lookup z) →
      evalList ev1 args = evalList ev2 args
  | .nil, _, _ => rfl
  | .cons a rest, hc, hag => by
    simp only [isCoreExpr, Bool.and_eq_true] at hc
    have ha := h a hc.1 (fun z hz => hag z (by simp [freeVars, hz]))
    have hr := evalList_env_agree h rest hc.2 (fun z hz => hag z (by simp [freeVars, hz]))
    simp only [evalList, ha, hr]
  | .num _, _, _ | .name _, _, _ | .bin _ _ _, _, _ | .ifx _ _ _, _, _ | .index _ _, _, _ | .call _ _, _, _
  | .list _, _, _ | .letx _ _ _, _, _ | .each _ _ _ _, _, _ | .slice _ _ _, _, _ | .withx _ _, _, _
  | .record _ _, _, _ | .field _ _, _, _ | .theNumber _ _ _ _ _, _, _ | .thePower _ _ _, _, _ => rfl

private theorem evalEach_env_agree {f1 f2 : Int → Option Val} (h : ∀ i, f1 i = f2 i) :
    ∀ k lo, evalEach f1 k lo = evalEach f2 k lo
  | 0, _ => rfl
  | k + 1, lo => by simp only [evalEach, h lo, evalEach_env_agree h k (lo + 1)]

private theorem evalSpec_env_agree (ds : List Def) :
    ∀ (fuel : Nat) (env1 env2 : List (String × Val)) (e : SExpr),
      isCoreExpr e = true →
      (∀ z ∈ freeVars e, env1.lookup z = env2.lookup z) →
      evalSpec ds fuel env1 e = evalSpec ds fuel env2 e
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, env1, env2, e, hc, hag => by
    have ih := evalSpec_env_agree ds fuel
    cases e with
    | num n => rfl
    | name x => exact hag x (by simp [freeVars])
    | bin op a b =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      have ha := ih env1 env2 a hc.1 (fun z hz => hag z (by simp [freeVars, hz]))
      have hb := ih env1 env2 b hc.2 (fun z hz => hag z (by simp [freeVars, hz]))
      simp only [evalSpec, ha, hb]
    | ifx c a b =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      have h1 := ih env1 env2 c hc.1.1 (fun z hz => hag z (by simp [freeVars, hz]))
      have h2 := ih env1 env2 a hc.1.2 (fun z hz => hag z (by simp [freeVars, hz]))
      have h3 := ih env1 env2 b hc.2 (fun z hz => hag z (by simp [freeVars, hz]))
      simp only [evalSpec, h1, h2, h3]
    | index a i =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      have ha := ih env1 env2 a hc.1 (fun z hz => hag z (by simp [freeVars, hz]))
      have hi := ih env1 env2 i hc.2 (fun z hz => hag z (by simp [freeVars, hz]))
      simp only [evalSpec, ha, hi]
    | call f args =>
      simp only [isCoreExpr] at hc
      have hargs := evalList_env_agree (ih env1 env2) args hc (fun z hz => hag z (by simpa [freeVars] using hz))
      simp only [evalSpec, hargs]
    | list items =>
      simp only [isCoreExpr] at hc
      have hargs := evalList_env_agree (ih env1 env2) items hc (fun z hz => hag z (by simpa [freeVars] using hz))
      simp only [evalSpec, hargs]
    | nil => rfl
    | cons _ _ => rfl
    | letx x a b =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      have ha := ih env1 env2 a hc.1 (fun z hz => hag z (by simp [freeVars, hz]))
      simp only [evalSpec, ha]
      cases evalSpec ds fuel env2 a with
      | none => rfl
      | some va =>
        refine ih ((x, va) :: env1) ((x, va) :: env2) b hc.2 ?_
        intro z hz
        by_cases hzx : z = x
        · subst hzx; simp [List.lookup]
        · have hne : (z == x) = false := beq_false_of_ne hzx
          have hne' : (z != x) = true := by simp [bne, hne]
          simp only [List.lookup, hne]
          exact hag z (by simp [freeVars, hz, hne'])
    | each b x lo hi =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      have hlo := ih env1 env2 lo hc.1.1 (fun z hz => hag z (by simp [freeVars, hz]))
      have hhi := ih env1 env2 hi hc.1.2 (fun z hz => hag z (by simp [freeVars, hz]))
      simp only [evalSpec, hlo, hhi]
      cases evalSpec ds fuel env2 lo with
      | none => rfl
      | some vlo =>
        cases evalSpec ds fuel env2 hi with
        | none => cases vlo <;> rfl
        | some vhi =>
          cases vlo with
          | int li =>
            cases vhi with
            | int hi' =>
              dsimp only
              congr 1
              refine evalEach_env_agree (fun i => ?_) _ _
              refine ih ((x, .int i) :: env1) ((x, .int i) :: env2) b hc.2 ?_
              intro z hz
              by_cases hzx : z = x
              · subst hzx; simp [List.lookup]
              · have hne : (z == x) = false := beq_false_of_ne hzx
                have hne' : (z != x) = true := by simp [bne, hne]
                simp only [List.lookup, hne]
                exact hag z (by simp [freeVars, hz, hne'])
            | _ => rfl
          | _ => rfl
    | slice a lo hi =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      have h1 := ih env1 env2 a hc.1.1 (fun z hz => hag z (by simp [freeVars, hz]))
      have h2 := ih env1 env2 lo hc.1.2 (fun z hz => hag z (by simp [freeVars, hz]))
      have h3 := ih env1 env2 hi hc.2 (fun z hz => hag z (by simp [freeVars, hz]))
      simp only [evalSpec, h1, h2, h3]
    | withx _ _ | record _ _ | field _ _ | theNumber _ _ _ _ _ | thePower _ _ _ =>
      simp [isCoreExpr] at hc

private theorem evalList_mono_all (ds : List Def) (env : List (String × Val)) {f1 f2 : Nat} (hle : f1 ≤ f2) :
    ∀ {args vs}, evalList (evalSpec ds f1 env) args = some vs → evalList (evalSpec ds f2 env) args = some vs
  | .nil, _, h => h
  | .cons a rest, _, h => by
    simp only [evalList] at h ⊢
    cases ha : evalSpec ds f1 env a with
    | none => rw [ha] at h; contradiction
    | some va =>
      rw [ha] at h
      cases hr : evalList (evalSpec ds f1 env) rest with
      | none => rw [hr] at h; contradiction
      | some vr =>
        rw [hr] at h
        rw [evalSpec_mono ds f1 ha f2 hle, evalList_mono_all ds env hle hr]
        exact h
  | .num _, _, h | .name _, _, h | .bin _ _ _, _, h | .ifx _ _ _, _, h | .index _ _, _, h | .call _ _, _, h
  | .list _, _, h | .letx _ _ _, _, h | .each _ _ _ _, _, h | .slice _ _ _, _, h | .withx _ _, _, h
  | .record _ _, _, h | .field _ _, _, h | .theNumber _ _ _ _ _, _, h | .thePower _ _ _, _, h => by
    simp [evalList] at h

private theorem evalEach_mono_all (ds : List Def) (env : List (String × Val)) (x : String) (b : SExpr)
    {f1 f2 : Nat} (hle : f1 ≤ f2) :
    ∀ k lo vs, evalEach (fun i => evalSpec ds f1 ((x, .int i) :: env) b) k lo = some vs →
      evalEach (fun i => evalSpec ds f2 ((x, .int i) :: env) b) k lo = some vs
  | 0, _, _, h => h
  | k + 1, lo, _, h => by
    simp only [evalEach] at h ⊢
    cases h1 : evalSpec ds f1 ((x, .int lo) :: env) b with
    | none => rw [h1] at h; contradiction
    | some v =>
      rw [h1] at h
      cases h2 : evalEach (fun i => evalSpec ds f1 ((x, .int i) :: env) b) k (lo + 1) with
      | none => rw [h2] at h; contradiction
      | some vr =>
        rw [h2] at h
        rw [evalSpec_mono ds f1 h1 f2 hle, evalEach_mono_all ds env x b hle k (lo + 1) vr h2]
        exact h

private theorem evalEach_lift_Value {ds : List Def} {env : List (String × Val)} {x : String} {b' : SExpr}
    {ev1 : Int → Option Val}
    (h : ∀ i vi, ev1 i = some vi → Value ds ((x, .int i) :: env) b' vi) :
    ∀ k lo vs, evalEach ev1 k lo = some vs →
      ∃ f, evalEach (fun i => evalSpec ds f ((x, .int i) :: env) b') k lo = some vs
  | 0, _, _, hs => ⟨0, hs⟩
  | k + 1, lo, _, hs => by
    simp only [evalEach] at hs
    cases h1 : ev1 lo with
    | none => rw [h1] at hs; contradiction
    | some v =>
      rw [h1] at hs
      cases h2 : evalEach ev1 k (lo + 1) with
      | none => rw [h2] at hs; contradiction
      | some vr =>
        rw [h2] at hs
        obtain ⟨f1, hf1⟩ := h lo v h1
        obtain ⟨f2, hf2⟩ := evalEach_lift_Value h k (lo + 1) vr h2
        refine ⟨max f1 f2, ?_⟩
        simp only [evalEach]
        rw [evalSpec_mono ds f1 hf1 (max f1 f2) (Nat.le_max_left _ _),
            evalEach_mono_all ds env x b' (Nat.le_max_right _ _) k (lo + 1) vr hf2]
        exact hs

private theorem evalSpec_subst_env (ds : List Def) (x : String) (e' : SExpr) (heCore : isCoreExpr e' = true) :
    ∀ (fuel : Nat) (env : List (String × Val)) (ve : Val) (t : SExpr) (v : Val),
      Value ds env e' ve →
      isCoreExpr t = true →
      noCapture (freeVars e') t = true →
      evalSpec ds fuel ((x, ve) :: env) t = some v →
      Value ds env (substExpr x e' t) v
  | 0, _, _, _, _, _, _, _, hs => by simp [evalSpec] at hs
  | fuel + 1, env, ve, t, v, he, hc, hnc, hs => by
    have ih := evalSpec_subst_env ds x e' heCore fuel
    cases t with
    | num n => exact ⟨1, by simpa [substExpr, evalSpec] using hs⟩
    | name y =>
      dsimp only [substExpr]
      by_cases hyx : y = x
      · subst hyx
        simp only [beq_self_eq_true, ↓reduceIte]
        simp only [evalSpec, List.lookup, beq_self_eq_true] at hs
        injection hs with hv; subst hv; exact he
      · have hne : (y == x) = false := beq_false_of_ne hyx
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        simp only [evalSpec, List.lookup, hne] at hs
        exact ⟨1, by simpa [evalSpec] using hs⟩
    | bin op a b =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noCapture, Bool.and_eq_true] at hnc
      simp only [evalSpec] at hs
      cases ha : evalSpec ds fuel ((x, ve) :: env) a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        cases hb : evalSpec ds fuel ((x, ve) :: env) b with
        | none => rw [hb] at hs; simp at hs
        | some vb =>
          rw [hb] at hs
          obtain ⟨fa, hfa⟩ := ih env ve a va he hc.1 hnc.1 ha
          obtain ⟨fb, hfb⟩ := ih env ve b vb he hc.2 hnc.2 hb
          refine ⟨max fa fb + 1, ?_⟩
          simp only [substExpr, evalSpec,
            evalSpec_mono ds fa hfa (max fa fb) (Nat.le_max_left _ _),
            evalSpec_mono ds fb hfb (max fa fb) (Nat.le_max_right _ _)]
          exact hs
    | ifx c a b =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noCapture, Bool.and_eq_true] at hnc
      simp only [evalSpec] at hs
      cases hcv : evalSpec ds fuel ((x, ve) :: env) c with
      | none => rw [hcv] at hs; simp at hs
      | some vc =>
        rw [hcv] at hs
        obtain ⟨fc, hfc⟩ := ih env ve c vc he hc.1.1 hnc.1.1 hcv
        cases vc with
        | bool bv =>
          cases bv with
          | true =>
            obtain ⟨fa, hfa⟩ := ih env ve a v he hc.1.2 hnc.1.2 hs
            refine ⟨max fc fa + 1, ?_⟩
            simp only [substExpr, evalSpec,
              evalSpec_mono ds fc hfc (max fc fa) (Nat.le_max_left _ _),
              evalSpec_mono ds fa hfa (max fc fa) (Nat.le_max_right _ _)]
          | false =>
            obtain ⟨fb, hfb⟩ := ih env ve b v he hc.2 hnc.2 hs
            refine ⟨max fc fb + 1, ?_⟩
            simp only [substExpr, evalSpec,
              evalSpec_mono ds fc hfc (max fc fb) (Nat.le_max_left _ _),
              evalSpec_mono ds fb hfb (max fc fb) (Nat.le_max_right _ _)]
        | _ => simp at hs
    | index a i =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noCapture, Bool.and_eq_true] at hnc
      simp only [evalSpec] at hs
      cases ha : evalSpec ds fuel ((x, ve) :: env) a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        cases hi : evalSpec ds fuel ((x, ve) :: env) i with
        | none => rw [hi] at hs; simp at hs
        | some vi =>
          rw [hi] at hs
          obtain ⟨fa, hfa⟩ := ih env ve a va he hc.1 hnc.1 ha
          obtain ⟨fi, hfi⟩ := ih env ve i vi he hc.2 hnc.2 hi
          refine ⟨max fa fi + 1, ?_⟩
          simp only [substExpr, evalSpec,
            evalSpec_mono ds fa hfa (max fa fi) (Nat.le_max_left _ _),
            evalSpec_mono ds fi hfi (max fa fi) (Nat.le_max_right _ _)]
          exact hs
    | call f args =>
      simp only [isCoreExpr] at hc
      simp only [noCapture] at hnc
      simp only [evalSpec] at hs
      cases hargs : evalList (evalSpec ds fuel ((x, ve) :: env)) args with
      | none => rw [hargs] at hs; simp at hs
      | some vs =>
        rw [hargs] at hs
        have hlift : ∃ fa, evalList (evalSpec ds fa env) (substExpr x e' args) = some vs := by
          clear hs
          induction args generalizing vs with
          | nil => simp only [evalList] at hargs; exact ⟨0, by simpa [substExpr, evalList] using hargs⟩
          | cons a rest iha ihr =>
            simp only [isCoreExpr, Bool.and_eq_true] at hc
            simp only [noCapture, Bool.and_eq_true] at hnc
            simp only [evalList] at hargs
            cases ha : evalSpec ds fuel ((x, ve) :: env) a with
            | none => rw [ha] at hargs; contradiction
            | some va =>
              rw [ha] at hargs
              cases hr : evalList (evalSpec ds fuel ((x, ve) :: env)) rest with
              | none => rw [hr] at hargs; contradiction
              | some vr =>
                rw [hr] at hargs
                obtain ⟨fa, hfa⟩ := ih env ve a va he hc.1 hnc.1 ha
                obtain ⟨fr, hfr⟩ := ihr hc.2 hnc.2 vr hr
                refine ⟨max fa fr, ?_⟩
                simp only [substExpr, evalList,
                  evalSpec_mono ds fa hfa (max fa fr) (Nat.le_max_left _ _),
                  evalList_mono_all ds env (Nat.le_max_right _ _) hfr]
                exact hargs
          | _ => simp [evalList] at hargs
        obtain ⟨fa, hfa⟩ := hlift
        refine ⟨max fa fuel + 1, ?_⟩
        simp only [substExpr, evalSpec, evalList_mono_all ds env (Nat.le_max_left _ _) hfa]
        by_cases hlen : f == "len"
        · simp only [hlen, ↓reduceIte] at hs ⊢; exact hs
        · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hs ⊢
          by_cases hown : own.contains f
          · simp only [hown, ↓reduceIte] at hs ⊢; exact hs
          · simp only [hown, Bool.false_eq_true, ↓reduceIte] at hs ⊢
            cases hfd : findDef ds f with
            | none => rw [hfd] at hs; simp at hs
            | some d =>
              rw [hfd] at hs
              by_cases hplen : d.params.length == vs.length
              · simp only [hplen, ↓reduceIte] at hs ⊢
                exact evalSpec_mono ds fuel hs (max fa fuel) (Nat.le_max_right _ _)
              · simp only [hplen, Bool.false_eq_true, ↓reduceIte] at hs; simp at hs
    | list items =>
      simp only [isCoreExpr] at hc
      simp only [noCapture] at hnc
      simp only [evalSpec] at hs
      cases hargs : evalList (evalSpec ds fuel ((x, ve) :: env)) items with
      | none => rw [hargs] at hs; simp at hs
      | some vs =>
        rw [hargs] at hs
        have hlift : ∃ fa, evalList (evalSpec ds fa env) (substExpr x e' items) = some vs := by
          clear hs
          induction items generalizing vs with
          | nil => simp only [evalList] at hargs; exact ⟨0, by simpa [substExpr, evalList] using hargs⟩
          | cons a rest iha ihr =>
            simp only [isCoreExpr, Bool.and_eq_true] at hc
            simp only [noCapture, Bool.and_eq_true] at hnc
            simp only [evalList] at hargs
            cases ha : evalSpec ds fuel ((x, ve) :: env) a with
            | none => rw [ha] at hargs; contradiction
            | some va =>
              rw [ha] at hargs
              cases hr : evalList (evalSpec ds fuel ((x, ve) :: env)) rest with
              | none => rw [hr] at hargs; contradiction
              | some vr =>
                rw [hr] at hargs
                obtain ⟨fa, hfa⟩ := ih env ve a va he hc.1 hnc.1 ha
                obtain ⟨fr, hfr⟩ := ihr hc.2 hnc.2 vr hr
                refine ⟨max fa fr, ?_⟩
                simp only [substExpr, evalList,
                  evalSpec_mono ds fa hfa (max fa fr) (Nat.le_max_left _ _),
                  evalList_mono_all ds env (Nat.le_max_right _ _) hfr]
                exact hargs
          | _ => simp [evalList] at hargs
        obtain ⟨fa, hfa⟩ := hlift
        exact ⟨fa + 1, by simp only [substExpr, evalSpec, hfa]; exact hs⟩
    | nil => simp [evalSpec] at hs
    | cons _ _ => simp [evalSpec] at hs
    | letx y a b =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noCapture, Bool.and_eq_true, Bool.not_eq_true'] at hnc
      simp only [evalSpec] at hs
      cases ha : evalSpec ds fuel ((x, ve) :: env) a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        obtain ⟨fa, hfa⟩ := ih env ve a va he hc.1 hnc.1.2 ha
        by_cases hyx : y = x
        · subst hyx
          have hb_ag : evalSpec ds fuel ((y, va) :: env) b = some v := by
            rw [← hs]
            refine evalSpec_env_agree ds fuel _ _ b hc.2 ?_
            intro z _; by_cases hzy : z = y
            · subst hzy; simp [List.lookup]
            · simp [List.lookup, beq_false_of_ne hzy]
          refine ⟨max fa fuel + 1, ?_⟩
          simp only [substExpr, beq_self_eq_true, ↓reduceIte, evalSpec,
            evalSpec_mono ds fa hfa (max fa fuel) (Nat.le_max_left _ _),
            evalSpec_mono ds fuel hb_ag (max fa fuel) (Nat.le_max_right _ _)]
        · have hne : (y == x) = false := beq_false_of_ne hyx
          have he' : Value ds ((y, va) :: env) e' ve := by
            obtain ⟨fe, hfe⟩ := he
            refine ⟨fe, ?_⟩
            rw [← hfe]
            refine evalSpec_env_agree ds fe _ _ e' heCore ?_
            intro z hz
            have hzy : z ≠ y := fun hEq => by
              subst hEq; have : (freeVars e').contains z = true := List.contains_iff_mem.mpr hz
              rw [this] at hnc; exact Bool.noConfusion hnc.1.1
            simp [List.lookup, beq_false_of_ne hzy]
          have hs' : evalSpec ds fuel ((x, ve) :: (y, va) :: env) b = some v := by
            rw [← hs]
            refine evalSpec_env_agree ds fuel _ _ b hc.2 ?_
            intro z _
            by_cases hzx : z = x
            · subst hzx
              simp [List.lookup, beq_false_of_ne (Ne.symm hyx)]
            · have hzx' : (z == x) = false := beq_false_of_ne hzx
              by_cases hzy : z = y
              · subst hzy; simp [List.lookup, hzx']
              · simp [List.lookup, hzx', beq_false_of_ne hzy]
          obtain ⟨fb, hfb⟩ := ih ((y, va) :: env) ve b v he' hc.2 hnc.2 hs'
          refine ⟨max fa fb + 1, ?_⟩
          simp only [substExpr, hne, Bool.false_eq_true, ↓reduceIte, evalSpec,
            evalSpec_mono ds fa hfa (max fa fb) (Nat.le_max_left _ _),
            evalSpec_mono ds fb hfb (max fa fb) (Nat.le_max_right _ _)]
    | each b y lo hi =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noCapture, Bool.and_eq_true, Bool.not_eq_true'] at hnc
      simp only [evalSpec] at hs
      cases hlo : evalSpec ds fuel ((x, ve) :: env) lo with
      | none => rw [hlo] at hs; simp at hs
      | some vlo =>
        rw [hlo] at hs
        cases hhi : evalSpec ds fuel ((x, ve) :: env) hi with
        | none => rw [hhi] at hs; simp at hs
        | some vhi =>
          rw [hhi] at hs
          cases vlo with
          | int li =>
            cases vhi with
            | int hi' =>
              dsimp only at hs
              obtain ⟨flo, hflo⟩ := ih env ve lo (.int li) he hc.1.1 hnc.1.1.2 hlo
              obtain ⟨fhi, hfhi⟩ := ih env ve hi (.int hi') he hc.1.2 hnc.1.2 hhi
              cases hev : evalEach (fun i => evalSpec ds fuel ((y, .int i) :: (x, ve) :: env) b) (hi' - li).toNat li with
              | none => rw [hev] at hs; simp at hs
              | some vs =>
                rw [hev] at hs
                have hbody : ∀ i vi, evalSpec ds fuel ((y, .int i) :: (x, ve) :: env) b = some vi →
                    Value ds ((y, .int i) :: env) (if y == x then b else substExpr x e' b) vi := by
                  intro i vi hbi
                  by_cases hyx : y = x
                  · subst hyx
                    simp only [beq_self_eq_true, ↓reduceIte]
                    refine ⟨fuel, ?_⟩
                    rw [← hbi]
                    refine evalSpec_env_agree ds fuel _ _ b hc.2 ?_
                    intro z _; by_cases hzy : z = y
                    · subst hzy; simp [List.lookup]
                    · simp [List.lookup, beq_false_of_ne hzy]
                  · have hne : (y == x) = false := beq_false_of_ne hyx
                    simp only [hne, Bool.false_eq_true, ↓reduceIte]
                    have he' : Value ds ((y, .int i) :: env) e' ve := by
                      obtain ⟨fe, hfe⟩ := he
                      refine ⟨fe, ?_⟩
                      rw [← hfe]
                      refine evalSpec_env_agree ds fe _ _ e' heCore ?_
                      intro z hz
                      have hzy : z ≠ y := fun hEq => by
                        subst hEq; have : (freeVars e').contains z = true := List.contains_iff_mem.mpr hz
                        rw [this] at hnc; exact Bool.noConfusion hnc.1.1.1
                      simp [List.lookup, beq_false_of_ne hzy]
                    have hbi' : evalSpec ds fuel ((x, ve) :: (y, .int i) :: env) b = some vi := by
                      rw [← hbi]
                      refine evalSpec_env_agree ds fuel _ _ b hc.2 ?_
                      intro z _
                      by_cases hzx : z = x
                      · subst hzx; simp [List.lookup, beq_false_of_ne (Ne.symm hyx)]
                      · have hzx' : (z == x) = false := beq_false_of_ne hzx
                        by_cases hzy : z = y
                        · subst hzy; simp [List.lookup, hzx']
                        · simp [List.lookup, hzx', beq_false_of_ne hzy]
                    exact ih ((y, .int i) :: env) ve b vi he' hc.2 hnc.2 hbi'
                obtain ⟨fb, hfb⟩ := evalEach_lift_Value hbody (hi' - li).toNat li vs hev
                let F := max (max flo fhi) fb
                refine ⟨F + 1, ?_⟩
                simp only [substExpr, evalSpec,
                  evalSpec_mono ds flo hflo F (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)),
                  evalSpec_mono ds fhi hfhi F (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))]
                have hEm := evalEach_mono_all ds env y (if y == x then b else substExpr x e' b) (Nat.le_max_right (max flo fhi) fb) (hi' - li).toNat li vs hfb
                rw [hEm]; exact hs
            | _ => simp at hs
          | _ => simp at hs
    | slice a lo hi =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noCapture, Bool.and_eq_true] at hnc
      simp only [evalSpec] at hs
      cases ha : evalSpec ds fuel ((x, ve) :: env) a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        cases hlo : evalSpec ds fuel ((x, ve) :: env) lo with
        | none => rw [hlo] at hs; simp at hs
        | some vlo =>
          rw [hlo] at hs
          cases hhi : evalSpec ds fuel ((x, ve) :: env) hi with
          | none => rw [hhi] at hs; simp at hs
          | some vhi =>
            rw [hhi] at hs
            obtain ⟨fa, hfa⟩ := ih env ve a va he hc.1.1 hnc.1.1 ha
            obtain ⟨flo, hflo⟩ := ih env ve lo vlo he hc.1.2 hnc.1.2 hlo
            obtain ⟨fhi, hfhi⟩ := ih env ve hi vhi he hc.2 hnc.2 hhi
            let F := max (max fa flo) fhi
            refine ⟨F + 1, ?_⟩
            simp only [substExpr, evalSpec,
              evalSpec_mono ds fa hfa F (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)),
              evalSpec_mono ds flo hflo F (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)),
              evalSpec_mono ds fhi hfhi F (Nat.le_max_right _ _)]
            exact hs
    | withx _ _ | record _ _ | field _ _ | theNumber _ _ _ _ _ | thePower _ _ _ =>
      simp [isCoreExpr] at hc

private theorem evalSpec_unlet_rename {dsNew dsOld : List Def} {names : List String} {ren : String → String}
    (hsafe : ∀ f, f ≠ "len" → !own.contains f → ren f ≠ "len" ∧ !own.contains (ren f))
    (hsub : ∀ f, names.contains f = true → f ≠ "len" → !own.contains f →
      ∃ dNew dOld, findDef dsNew f = some dNew ∧ findDef dsOld (ren f) = some dOld ∧
        dOld.params = dNew.params ∧
        dOld.body = renameExpr ren (unletExpr dNew.body) ∧
        isCoreExpr dNew.body = true ∧ noLetShadow dNew.body = true ∧ callsIn names dNew.body = true) :
    ∀ (fuel : Nat) (env : List (String × Val)) (e : SExpr) (v : Val),
      isCoreExpr e = true → noLetShadow e = true → callsIn names e = true →
      evalSpec dsNew fuel env e = some v →
      Value dsOld env (renameExpr ren (unletExpr e)) v
  | 0, _, _, _, _, _, _, hs => by simp [evalSpec] at hs
  | fuel + 1, env, e, v, hc, hnl, hci, hs => by
    have ih := evalSpec_unlet_rename hsafe hsub fuel
    cases e with
    | num n => exact ⟨1, by simpa [unletExpr, renameExpr, evalSpec] using hs⟩
    | name x => exact ⟨1, by simpa [unletExpr, renameExpr, evalSpec] using hs⟩
    | bin op a b =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noLetShadow, Bool.and_eq_true] at hnl
      simp only [callsIn, Bool.and_eq_true] at hci
      simp only [evalSpec] at hs
      cases ha : evalSpec dsNew fuel env a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        cases hb : evalSpec dsNew fuel env b with
        | none => rw [hb] at hs; simp at hs
        | some vb =>
          rw [hb] at hs
          obtain ⟨fa, hfa⟩ := ih env a va hc.1 hnl.1 hci.1 ha
          obtain ⟨fb, hfb⟩ := ih env b vb hc.2 hnl.2 hci.2 hb
          refine ⟨max fa fb + 1, ?_⟩
          simp only [unletExpr, renameExpr, evalSpec,
            evalSpec_mono dsOld fa hfa (max fa fb) (Nat.le_max_left _ _),
            evalSpec_mono dsOld fb hfb (max fa fb) (Nat.le_max_right _ _)]
          exact hs
    | ifx c a b =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noLetShadow, Bool.and_eq_true] at hnl
      simp only [callsIn, Bool.and_eq_true] at hci
      simp only [evalSpec] at hs
      cases hcv : evalSpec dsNew fuel env c with
      | none => rw [hcv] at hs; simp at hs
      | some vc =>
        rw [hcv] at hs
        obtain ⟨fc, hfc⟩ := ih env c vc hc.1.1 hnl.1.1 hci.1.1 hcv
        cases vc with
        | bool bv =>
          cases bv with
          | true =>
            obtain ⟨fa, hfa⟩ := ih env a v hc.1.2 hnl.1.2 hci.1.2 hs
            refine ⟨max fc fa + 1, ?_⟩
            simp only [unletExpr, renameExpr, evalSpec,
              evalSpec_mono dsOld fc hfc (max fc fa) (Nat.le_max_left _ _),
              evalSpec_mono dsOld fa hfa (max fc fa) (Nat.le_max_right _ _)]
          | false =>
            obtain ⟨fb, hfb⟩ := ih env b v hc.2 hnl.2 hci.2 hs
            refine ⟨max fc fb + 1, ?_⟩
            simp only [unletExpr, renameExpr, evalSpec,
              evalSpec_mono dsOld fc hfc (max fc fb) (Nat.le_max_left _ _),
              evalSpec_mono dsOld fb hfb (max fc fb) (Nat.le_max_right _ _)]
        | _ => simp at hs
    | index a i =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noLetShadow, Bool.and_eq_true] at hnl
      simp only [callsIn, Bool.and_eq_true] at hci
      simp only [evalSpec] at hs
      cases ha : evalSpec dsNew fuel env a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        cases hi : evalSpec dsNew fuel env i with
        | none => rw [hi] at hs; simp at hs
        | some vi =>
          rw [hi] at hs
          obtain ⟨fa, hfa⟩ := ih env a va hc.1 hnl.1 hci.1 ha
          obtain ⟨fi, hfi⟩ := ih env i vi hc.2 hnl.2 hci.2 hi
          refine ⟨max fa fi + 1, ?_⟩
          simp only [unletExpr, renameExpr, evalSpec,
            evalSpec_mono dsOld fa hfa (max fa fi) (Nat.le_max_left _ _),
            evalSpec_mono dsOld fi hfi (max fa fi) (Nat.le_max_right _ _)]
          exact hs
    | call f args =>
      simp only [isCoreExpr] at hc
      simp only [noLetShadow] at hnl
      simp only [callsIn, Bool.and_eq_true, Bool.or_eq_true] at hci
      simp only [evalSpec] at hs
      cases hargs : evalList (evalSpec dsNew fuel env) args with
      | none => rw [hargs] at hs; simp at hs
      | some vs =>
        rw [hargs] at hs
        have hlift : ∃ fa, evalList (evalSpec dsOld fa env) (renameExpr ren (unletExpr args)) = some vs := by
          have hcia := hci.2
          clear hs hci
          induction args generalizing vs with
          | nil => simp only [evalList] at hargs; exact ⟨0, by simpa [unletExpr, renameExpr, evalList] using hargs⟩
          | cons a rest iha ihr =>
            simp only [isCoreExpr, Bool.and_eq_true] at hc
            simp only [noLetShadow, Bool.and_eq_true] at hnl
            simp only [callsIn, Bool.and_eq_true] at hcia
            simp only [evalList] at hargs
            cases ha : evalSpec dsNew fuel env a with
            | none => rw [ha] at hargs; contradiction
            | some va =>
              rw [ha] at hargs
              cases hr : evalList (evalSpec dsNew fuel env) rest with
              | none => rw [hr] at hargs; contradiction
              | some vr =>
                rw [hr] at hargs
                obtain ⟨fa, hfa⟩ := ih env a va hc.1 hnl.1 hcia.1 ha
                obtain ⟨fr, hfr⟩ := ihr hc.2 hnl.2 vr hr hcia.2
                refine ⟨max fa fr, ?_⟩
                simp only [unletExpr, renameExpr, evalList,
                  evalSpec_mono dsOld fa hfa (max fa fr) (Nat.le_max_left _ _),
                  evalList_mono_all dsOld env (Nat.le_max_right _ _) hfr]
                exact hargs
          | _ => simp [evalList] at hargs
        obtain ⟨fa, hfa⟩ := hlift
        cases hlen : (f == "len") with
        | true =>
          refine ⟨fa + 1, ?_⟩
          simp only [unletExpr, renameExpr, hlen, Bool.true_or, ↓reduceIte, evalSpec, hfa]
          simp only [hlen, ↓reduceIte] at hs; exact hs
        | false =>
          cases hown : own.contains f with
          | true =>
            refine ⟨fa + 1, ?_⟩
            simp only [unletExpr, renameExpr, hlen, hown, Bool.or_true, ↓reduceIte, evalSpec, hfa]
            simp only [hlen, hown, Bool.false_eq_true, ↓reduceIte] at hs; exact hs
          | false =>
            have hfnm : names.contains f = true := by
              rcases hci.1 with (h1 | h2) | h3
              · rw [hlen] at h1; exact Bool.noConfusion h1
              · rw [hown] at h2; exact Bool.noConfusion h2
              · exact h3
            have hneLen : f ≠ "len" := fun hEq => by rw [hEq] at hlen; exact Bool.noConfusion hlen
            have hnotOwn : (!own.contains f) = true := by rw [hown]; rfl
            obtain ⟨dNew, dOld, hfdNew, hfdOld, hpEq, hbEq, hdC, hdNL, hdCI⟩ := hsub f hfnm hneLen hnotOwn
            have ⟨hrLen, hrOwn⟩ := hsafe f hneLen hnotOwn
            simp only [hlen, hown, Bool.false_eq_true, ↓reduceIte, hfdNew] at hs
            by_cases hplen : dNew.params.length == vs.length
            · simp only [hplen, ↓reduceIte] at hs
              obtain ⟨fb, hfb⟩ := ih (dNew.params.zip vs) dNew.body v hdC hdNL hdCI hs
              refine ⟨max fa fb + 1, ?_⟩
              have hlenR : (ren f == "len") = false := beq_false_of_ne hrLen
              have hownR : own.contains (ren f) = false := by cases h : own.contains (ren f) <;> simp_all
              simp only [unletExpr, renameExpr, hlen, hown, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                evalSpec, evalList_mono_all dsOld env (Nat.le_max_left _ _) hfa, hlenR, hownR, hfdOld, hpEq,
                hplen, hbEq]
              exact evalSpec_mono dsOld fb hfb (max fa fb) (Nat.le_max_right _ _)
            · simp only [hplen, Bool.false_eq_true, ↓reduceIte] at hs; simp at hs
    | list items =>
      simp only [isCoreExpr] at hc
      simp only [noLetShadow] at hnl
      simp only [callsIn] at hci
      simp only [evalSpec] at hs
      cases hargs : evalList (evalSpec dsNew fuel env) items with
      | none => rw [hargs] at hs; simp at hs
      | some vs =>
        rw [hargs] at hs
        have hlift : ∃ fa, evalList (evalSpec dsOld fa env) (renameExpr ren (unletExpr items)) = some vs := by
          clear hs
          induction items generalizing vs with
          | nil => simp only [evalList] at hargs; exact ⟨0, by simpa [unletExpr, renameExpr, evalList] using hargs⟩
          | cons a rest iha ihr =>
            simp only [isCoreExpr, Bool.and_eq_true] at hc
            simp only [noLetShadow, Bool.and_eq_true] at hnl
            simp only [callsIn, Bool.and_eq_true] at hci
            simp only [evalList] at hargs
            cases ha : evalSpec dsNew fuel env a with
            | none => rw [ha] at hargs; contradiction
            | some va =>
              rw [ha] at hargs
              cases hr : evalList (evalSpec dsNew fuel env) rest with
              | none => rw [hr] at hargs; contradiction
              | some vr =>
                rw [hr] at hargs
                obtain ⟨fa, hfa⟩ := ih env a va hc.1 hnl.1 hci.1 ha
                obtain ⟨fr, hfr⟩ := ihr hc.2 hnl.2 hci.2 vr hr
                refine ⟨max fa fr, ?_⟩
                simp only [unletExpr, renameExpr, evalList,
                  evalSpec_mono dsOld fa hfa (max fa fr) (Nat.le_max_left _ _),
                  evalList_mono_all dsOld env (Nat.le_max_right _ _) hfr]
                exact hargs
          | _ => simp [evalList] at hargs
        obtain ⟨fa, hfa⟩ := hlift
        exact ⟨fa + 1, by simp only [unletExpr, renameExpr, evalSpec, hfa]; exact hs⟩
    | nil => simp [evalSpec] at hs
    | cons _ _ => simp [evalSpec] at hs
    | letx x a b =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noLetShadow, Bool.and_eq_true] at hnl
      simp only [callsIn, Bool.and_eq_true] at hci
      simp only [evalSpec] at hs
      cases ha : evalSpec dsNew fuel env a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        have hva := ih env a va hc.1 hnl.1.1 hci.1 ha
        obtain ⟨fb, hfb⟩ := ih ((x, va) :: env) b v hc.2 hnl.1.2 hci.2 hs
        have heCore : isCoreExpr (renameExpr ren (unletExpr a)) = true := by
          rw [isCoreExpr_rename]; exact isCoreExpr_unlet a hc.1
        have htCore : isCoreExpr (renameExpr ren (unletExpr b)) = true := by
          rw [isCoreExpr_rename]; exact isCoreExpr_unlet b hc.2
        have hnc : noCapture (freeVars (renameExpr ren (unletExpr a))) (renameExpr ren (unletExpr b)) = true := by
          rw [freeVars_rename, noCapture_rename]; exact hnl.2
        have hsubV := evalSpec_subst_env dsOld x (renameExpr ren (unletExpr a)) heCore fb env va
          (renameExpr ren (unletExpr b)) v hva htCore hnc hfb
        simpa [unletExpr, renameExpr_subst] using hsubV
    | each b x lo hi =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noLetShadow, Bool.and_eq_true] at hnl
      simp only [callsIn, Bool.and_eq_true] at hci
      simp only [evalSpec] at hs
      cases hlo : evalSpec dsNew fuel env lo with
      | none => rw [hlo] at hs; simp at hs
      | some vlo =>
        rw [hlo] at hs
        cases hhi : evalSpec dsNew fuel env hi with
        | none => rw [hhi] at hs; simp at hs
        | some vhi =>
          rw [hhi] at hs
          cases vlo with
          | int li =>
            cases vhi with
            | int hi' =>
              dsimp only at hs
              obtain ⟨flo, hflo⟩ := ih env lo (.int li) hc.1.1 hnl.1.1 hci.1.1 hlo
              obtain ⟨fhi, hfhi⟩ := ih env hi (.int hi') hc.1.2 hnl.1.2 hci.1.2 hhi
              cases hev : evalEach (fun i => evalSpec dsNew fuel ((x, .int i) :: env) b) (hi' - li).toNat li with
              | none => rw [hev] at hs; simp at hs
              | some vs =>
                rw [hev] at hs
                have hbody : ∀ i vi, evalSpec dsNew fuel ((x, .int i) :: env) b = some vi →
                    Value dsOld ((x, .int i) :: env) (renameExpr ren (unletExpr b)) vi :=
                  fun i vi hbi => ih ((x, .int i) :: env) b vi hc.2 hnl.2 hci.2 hbi
                obtain ⟨fb, hfb⟩ := evalEach_lift_Value hbody (hi' - li).toNat li vs hev
                let F := max (max flo fhi) fb
                refine ⟨F + 1, ?_⟩
                simp only [unletExpr, renameExpr, evalSpec,
                  evalSpec_mono dsOld flo hflo F (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)),
                  evalSpec_mono dsOld fhi hfhi F (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))]
                have hEm := evalEach_mono_all dsOld env x (renameExpr ren (unletExpr b)) (Nat.le_max_right (max flo fhi) fb) (hi' - li).toNat li vs hfb
                rw [hEm]; exact hs
            | _ => simp at hs
          | _ => simp at hs
    | slice a lo hi =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noLetShadow, Bool.and_eq_true] at hnl
      simp only [callsIn, Bool.and_eq_true] at hci
      simp only [evalSpec] at hs
      cases ha : evalSpec dsNew fuel env a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        cases hlo : evalSpec dsNew fuel env lo with
        | none => rw [hlo] at hs; simp at hs
        | some vlo =>
          rw [hlo] at hs
          cases hhi : evalSpec dsNew fuel env hi with
          | none => rw [hhi] at hs; simp at hs
          | some vhi =>
            rw [hhi] at hs
            obtain ⟨fa, hfa⟩ := ih env a va hc.1.1 hnl.1.1 hci.1.1 ha
            obtain ⟨flo, hflo⟩ := ih env lo vlo hc.1.2 hnl.1.2 hci.1.2 hlo
            obtain ⟨fhi, hfhi⟩ := ih env hi vhi hc.2 hnl.2 hci.2 hhi
            let F := max (max fa flo) fhi
            refine ⟨F + 1, ?_⟩
            simp only [unletExpr, renameExpr, evalSpec,
              evalSpec_mono dsOld fa hfa F (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)),
              evalSpec_mono dsOld flo hflo F (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)),
              evalSpec_mono dsOld fhi hfhi F (Nat.le_max_right _ _)]
            exact hs
    | withx _ _ | record _ _ | field _ _ | theNumber _ _ _ _ _ | thePower _ _ _ =>
      simp [isCoreExpr] at hc

/-- Lift `Value dsNew env e v` to `Value dsOld env (renameExpr ren (unletExpr e)) v`,
checked against finite expected-definition tables via decidable structural equivalence. -/
theorem Value_unlet_rename {dsNew dsOld expectedNew : List Def} {ren : String → String}
    (hShapeNew : ∀ d ∈ expectedNew, findDef dsNew d.name = some d)
    (hsafe : ∀ f, f ≠ "len" → !own.contains f → ren f ≠ "len" ∧ !own.contains (ren f))
    (hCheck : expectedNew.all (fun dNew =>
      match findDef dsOld (ren dNew.name) with
      | some dOld =>
        decide (dOld.params = dNew.params) &&
        decide (dOld.body = renameExpr ren (unletExpr dNew.body)) &&
        isCoreExpr dNew.body && noLetShadow dNew.body &&
        callsIn (expectedNew.map Def.name) dNew.body
      | none => false) = true)
    {env : List (String × Val)} {e : SExpr} {v : Val}
    (hc : isCoreExpr e = true) (hnl : noLetShadow e = true)
    (hci : callsIn (expectedNew.map Def.name) e = true)
    (hv : Value dsNew env e v) :
    Value dsOld env (renameExpr ren (unletExpr e)) v := by
  have hall := List.all_eq_true.mp hCheck
  have hsub : ∀ f, (expectedNew.map Def.name).contains f = true → f ≠ "len" → !own.contains f →
      ∃ dNew dOld, findDef dsNew f = some dNew ∧ findDef dsOld (ren f) = some dOld ∧
        dOld.params = dNew.params ∧
        dOld.body = renameExpr ren (unletExpr dNew.body) ∧
        isCoreExpr dNew.body = true ∧ noLetShadow dNew.body = true ∧
        callsIn (expectedNew.map Def.name) dNew.body = true := by
    intro f hmem _ _
    have hm : f ∈ expectedNew.map Def.name := List.contains_iff_mem.mp hmem
    obtain ⟨dNew, hdMem, hdNm⟩ := List.mem_map.mp hm
    subst hdNm
    have hc1 := hall dNew hdMem
    cases hfdOld : findDef dsOld (ren dNew.name) with
    | none => simp only [hfdOld] at hc1; exact absurd hc1 (by decide)
    | some dOld =>
      simp only [hfdOld, Bool.and_eq_true, decide_eq_true_eq] at hc1
      exact ⟨dNew, dOld, hShapeNew dNew hdMem, rfl, hc1.1.1.1.1, hc1.1.1.1.2, hc1.1.1.2, hc1.1.2, hc1.2⟩
  obtain ⟨fuel, hf⟩ := hv
  exact evalSpec_unlet_rename hsafe hsub fuel env e v hc hnl hci hf

/-! ## Retained-`let` canonical definitions (`Step B`) + kernel-checked `Value_unlet_rename` lift -/

def dNew_f3 : Def := ⟨"f3", ["a0", "a1"], (.ifx (.bin ">=" (.name "a1") (.call "len" (.cons (.name "a0") (.nil)))) (.call "len" (.cons (.name "a0") (.nil))) (.ifx (.bin "==" (.index (.name "a0") (.name "a1")) (.num (10))) (.name "a1") (.call "f3" (.cons (.name "a0") (.cons (.bin "+" (.name "a1") (.num (1))) (.nil))))))⟩
def dNew_f2 : Def := ⟨"f2", ["a0", "a1"], (.letx "v0" (.call "f3" (.cons (.name "a0") (.cons (.name "a1") (.nil)))) (.ifx (.ifx (.ifx (.bin "<" (.name "v0") (.call "len" (.cons (.name "a0") (.nil)))) (.bin ">" (.name "v0") (.name "a1")) (.bin "==" (.num (0)) (.num (1)))) (.bin "==" (.index (.name "a0") (.bin "-" (.name "v0") (.num (1)))) (.num (13))) (.bin "==" (.num (0)) (.num (1)))) (.bin "-" (.name "v0") (.num (1))) (.name "v0")))⟩
def dNew_f4 : Def := ⟨"f4", ["a0", "a1"], (.letx "v0" (.call "f3" (.cons (.name "a0") (.cons (.name "a1") (.nil)))) (.ifx (.bin "<" (.name "v0") (.call "len" (.cons (.name "a0") (.nil)))) (.bin "+" (.name "v0") (.num (1))) (.call "len" (.cons (.name "a0") (.nil)))))⟩
def dNew_f5 : Def := ⟨"f5", ["a0", "a1", "a2"], (.ifx (.ifx (.bin ">=" (.name "a1") (.name "a2")) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "a1") (.call "len" (.cons (.name "a0") (.nil))))) (.name "a2") (.ifx (.bin "==" (.index (.name "a0") (.name "a1")) (.num (32))) (.call "f5" (.cons (.name "a0") (.cons (.bin "+" (.name "a1") (.num (1))) (.cons (.name "a2") (.nil))))) (.name "a1")))⟩
def dNew_f6 : Def := ⟨"f6", ["a0", "a1", "a2"], (.ifx (.ifx (.bin ">=" (.name "a1") (.name "a2")) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "a1") (.call "len" (.cons (.name "a0") (.nil))))) (.name "a2") (.ifx (.bin "==" (.index (.name "a0") (.name "a1")) (.num (32))) (.name "a1") (.call "f6" (.cons (.name "a0") (.cons (.bin "+" (.name "a1") (.num (1))) (.cons (.name "a2") (.nil)))))))⟩
def dNew_f7 : Def := ⟨"f7", ["a0", "a1", "a2"], (.letx "v0" (.call "f5" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.nil))))) (.ifx (.ifx (.ifx (.bin "<" (.name "v0") (.name "a1")) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.name "a2"))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.call "len" (.cons (.name "a0") (.nil))))) (.num (0)) (.letx "v1" (.call "f6" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "a2") (.nil))))) (.ifx (.ifx (.bin "==" (.name "v1") (.bin "+" (.name "v0") (.num (1)))) (.bin "==" (.index (.name "a0") (.name "v0")) (.num (113))) (.bin "==" (.num (0)) (.num (1)))) (.letx "v2" (.call "f5" (.cons (.name "a0") (.cons (.name "v1") (.cons (.name "a2") (.nil))))) (.ifx (.bin ">=" (.name "v2") (.name "a2")) (.num (1)) (.num (0)))) (.num (0))))))⟩
def dNew_f12 : Def := ⟨"f12", ["a0"], (.ifx (.ifx (.bin ">=" (.name "a0") (.num (48))) (.bin "<=" (.name "a0") (.num (57))) (.bin "==" (.num (0)) (.num (1)))) (.bin "-" (.name "a0") (.num (48))) (.num (10)))⟩
def dNew_f11 : Def := ⟨"f11", ["a0", "a1", "a2", "a3"], (.ifx (.ifx (.bin ">=" (.name "a1") (.name "a2")) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "a1") (.call "len" (.cons (.name "a0") (.nil))))) (.name "a3") (.ifx (.bin ">=" (.call "f12" (.cons (.index (.name "a0") (.name "a1")) (.nil))) (.num (10))) (.num (85070591730234615865843651857942052864)) (.ifx (.bin ">=" (.bin "+" (.bin "*" (.num (10)) (.name "a3")) (.call "f12" (.cons (.index (.name "a0") (.name "a1")) (.nil)))) (.num (85070591730234615865843651857942052864))) (.num (85070591730234615865843651857942052864)) (.call "f11" (.cons (.name "a0") (.cons (.bin "+" (.name "a1") (.num (1))) (.cons (.name "a2") (.cons (.bin "+" (.bin "*" (.num (10)) (.name "a3")) (.call "f12" (.cons (.index (.name "a0") (.name "a1")) (.nil)))) (.nil)))))))))⟩
def dNew_f10 : Def := ⟨"f10", ["a0", "a1", "a2"], (.ifx (.ifx (.bin ">=" (.name "a1") (.name "a2")) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "a2") (.call "len" (.cons (.name "a0") (.nil))))) (.num (85070591730234615865843651857942052864)) (.call "f11" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.num (0)) (.nil)))))))⟩
def dNew_f9 : Def := ⟨"f9", ["a0", "a1", "a2", "a3"], (.letx "v0" (.call "f5" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.nil))))) (.ifx (.ifx (.ifx (.bin "<" (.name "v0") (.name "a1")) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.name "a2"))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.call "len" (.cons (.name "a0") (.nil))))) (.num (85070591730234615865843651857942052864)) (.letx "v1" (.call "f6" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "a2") (.nil))))) (.ifx (.ifx (.bin "<=" (.name "v1") (.name "v0")) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "v1") (.name "a2"))) (.num (85070591730234615865843651857942052864)) (.ifx (.bin "==" (.name "a3") (.num (0))) (.call "f10" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "v1") (.nil))))) (.call "f9" (.cons (.name "a0") (.cons (.name "v1") (.cons (.name "a2") (.cons (.bin "-" (.name "a3") (.num (1))) (.nil)))))))))))⟩
def dNew_f13 : Def := ⟨"f13", ["a0", "a1", "a2", "a3"], (.letx "v0" (.call "f5" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.nil))))) (.ifx (.ifx (.ifx (.bin "<" (.name "v0") (.name "a1")) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.name "a2"))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.call "len" (.cons (.name "a0") (.nil))))) (.name "a3") (.letx "v1" (.call "f6" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "a2") (.nil))))) (.ifx (.ifx (.bin "<=" (.name "v1") (.name "v0")) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "v1") (.name "a2"))) (.num (0)) (.ifx (.bin ">=" (.call "f10" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "v1") (.nil))))) (.num (85070591730234615865843651857942052864))) (.num (0)) (.call "f13" (.cons (.name "a0") (.cons (.name "v1") (.cons (.name "a2") (.cons (.bin "+" (.name "a3") (.num (1))) (.nil)))))))))))⟩
def dNew_f8 : Def := ⟨"f8", ["a0", "a1", "a2", "a3"], (.letx "v0" (.call "f5" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.nil))))) (.ifx (.ifx (.ifx (.bin "<" (.name "v0") (.name "a1")) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.name "a2"))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.call "len" (.cons (.name "a0") (.nil))))) (.num (0)) (.letx "v1" (.call "f6" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "a2") (.nil))))) (.ifx (.ifx (.bin "!=" (.name "v1") (.bin "+" (.name "v0") (.num (1)))) (.bin "==" (.num (0)) (.num (0))) (.bin "!=" (.index (.name "a0") (.name "v0")) (.num (115)))) (.num (0)) (.ifx (.bin "!=" (.call "f13" (.cons (.name "a0") (.cons (.name "v1") (.cons (.name "a2") (.cons (.num (0)) (.nil)))))) (.num (5))) (.num (0)) (.letx "v2" (.call "f9" (.cons (.name "a0") (.cons (.name "v1") (.cons (.name "a2") (.cons (.num (0)) (.nil)))))) (.ifx (.bin ">=" (.name "v2") (.name "a3")) (.num (0)) (.letx "v3" (.call "f9" (.cons (.name "a0") (.cons (.name "v1") (.cons (.name "a2") (.cons (.num (1)) (.nil)))))) (.ifx (.bin "==" (.name "v3") (.num (0))) (.num (0)) (.letx "v4" (.call "f9" (.cons (.name "a0") (.cons (.name "v1") (.cons (.name "a2") (.cons (.num (2)) (.nil)))))) (.ifx (.bin ">=" (.name "v4") (.name "a3")) (.num (0)) (.letx "v5" (.call "f9" (.cons (.name "a0") (.cons (.name "v1") (.cons (.name "a2") (.cons (.num (3)) (.nil)))))) (.ifx (.bin "==" (.name "v5") (.num (0))) (.num (0)) (.letx "v6" (.call "f9" (.cons (.name "a0") (.cons (.name "v1") (.cons (.name "a2") (.cons (.num (4)) (.nil)))))) (.ifx (.bin "==" (.name "v6") (.num (0))) (.num (0)) (.num (1)))))))))))))))))⟩
def dNew_f19 : Def := ⟨"f19", ["a0"], (.ifx (.ifx (.bin ">=" (.name "a0") (.num (48))) (.bin "<=" (.name "a0") (.num (57))) (.bin "==" (.num (0)) (.num (1)))) (.bin "-" (.name "a0") (.num (48))) (.ifx (.ifx (.bin ">=" (.name "a0") (.num (65))) (.bin "<=" (.name "a0") (.num (70))) (.bin "==" (.num (0)) (.num (1)))) (.bin "-" (.name "a0") (.num (55))) (.ifx (.ifx (.bin ">=" (.name "a0") (.num (97))) (.bin "<=" (.name "a0") (.num (102))) (.bin "==" (.num (0)) (.num (1)))) (.bin "-" (.name "a0") (.num (87))) (.num (16)))))⟩
def dNew_f18 : Def := ⟨"f18", ["a0", "a1", "a2", "a3"], (.ifx (.ifx (.bin ">=" (.name "a1") (.name "a2")) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "a1") (.call "len" (.cons (.name "a0") (.nil))))) (.name "a3") (.ifx (.bin ">=" (.call "f19" (.cons (.index (.name "a0") (.name "a1")) (.nil))) (.num (16))) (.num (85070591730234615865843651857942052864)) (.ifx (.bin ">=" (.bin "+" (.bin "*" (.num (16)) (.name "a3")) (.call "f19" (.cons (.index (.name "a0") (.name "a1")) (.nil)))) (.num (85070591730234615865843651857942052864))) (.num (85070591730234615865843651857942052864)) (.call "f18" (.cons (.name "a0") (.cons (.bin "+" (.name "a1") (.num (1))) (.cons (.name "a2") (.cons (.bin "+" (.bin "*" (.num (16)) (.name "a3")) (.call "f19" (.cons (.index (.name "a0") (.name "a1")) (.nil)))) (.nil)))))))))⟩
def dNew_f17 : Def := ⟨"f17", ["a0", "a1", "a2"], (.ifx (.ifx (.bin ">=" (.name "a1") (.name "a2")) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "a2") (.call "len" (.cons (.name "a0") (.nil))))) (.num (85070591730234615865843651857942052864)) (.ifx (.ifx (.ifx (.bin "<" (.bin "+" (.name "a1") (.num (2))) (.name "a2")) (.bin "==" (.index (.name "a0") (.name "a1")) (.num (48))) (.bin "==" (.num (0)) (.num (1)))) (.bin "==" (.index (.name "a0") (.bin "+" (.name "a1") (.num (1)))) (.num (120))) (.bin "==" (.num (0)) (.num (1)))) (.call "f18" (.cons (.name "a0") (.cons (.bin "+" (.name "a1") (.num (2))) (.cons (.name "a2") (.cons (.num (0)) (.nil)))))) (.call "f11" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.num (0)) (.nil))))))))⟩
def dNew_f16 : Def := ⟨"f16", ["a0", "a1", "a2"], (.ifx (.ifx (.bin ">=" (.name "a1") (.name "a2")) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "a2") (.call "len" (.cons (.name "a0") (.nil))))) (.num (0)) (.ifx (.bin "==" (.index (.name "a0") (.name "a1")) (.num (45))) (.letx "v1" (.call "f17" (.cons (.name "a0") (.cons (.bin "+" (.name "a1") (.num (1))) (.cons (.name "a2") (.nil))))) (.ifx (.bin ">=" (.name "v1") (.num (85070591730234615865843651857942052864))) (.num (0)) (.bin "-" (.num (85070591730234615865843651857942052864)) (.name "v1")))) (.letx "v0" (.call "f17" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.nil))))) (.ifx (.bin ">=" (.name "v0") (.num (85070591730234615865843651857942052864))) (.num (0)) (.bin "+" (.num (85070591730234615865843651857942052864)) (.name "v0"))))))⟩
def dNew_f15 : Def := ⟨"f15", ["a0", "a1", "a2", "a3", "a4"], (.letx "v0" (.call "f5" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.nil))))) (.ifx (.ifx (.ifx (.bin "<" (.name "v0") (.name "a1")) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.name "a2"))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.call "len" (.cons (.name "a0") (.nil))))) (.ifx (.bin "==" (.name "a3") (.num (0))) (.num (0)) (.ifx (.ifx (.bin ">=" (.name "a3") (.num (2))) (.bin "==" (.name "a4") (.num (1))) (.bin "==" (.num (0)) (.num (1)))) (.num (0)) (.name "a3"))) (.letx "v1" (.call "f6" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "a2") (.nil))))) (.ifx (.ifx (.bin "<=" (.name "v1") (.name "v0")) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "v1") (.name "a2"))) (.num (0)) (.letx "v2" (.call "f16" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "v1") (.nil))))) (.ifx (.bin "==" (.name "v2") (.num (0))) (.num (0)) (.letx "v3" (.ifx (.bin "==" (.name "v2") (.num (85070591730234615865843651857942052864))) (.num (1)) (.num (0))) (.call "f15" (.cons (.name "a0") (.cons (.name "v1") (.cons (.name "a2") (.cons (.bin "+" (.name "a3") (.num (1))) (.cons (.name "v3") (.nil))))))))))))))⟩
def dNew_f14 : Def := ⟨"f14", ["a0", "a1", "a2"], (.letx "v0" (.call "f5" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.nil))))) (.ifx (.ifx (.ifx (.bin "<" (.name "v0") (.name "a1")) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.name "a2"))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.call "len" (.cons (.name "a0") (.nil))))) (.num (0)) (.letx "v1" (.call "f6" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "a2") (.nil))))) (.ifx (.ifx (.bin "==" (.name "v1") (.bin "+" (.name "v0") (.num (1)))) (.bin "==" (.index (.name "a0") (.name "v0")) (.num (114))) (.bin "==" (.num (0)) (.num (1)))) (.call "f15" (.cons (.name "a0") (.cons (.name "v1") (.cons (.name "a2") (.cons (.num (0)) (.cons (.num (0)) (.nil))))))) (.num (0))))))⟩
def dNew_f22 : Def := ⟨"f22", ["a0", "a1", "a2", "a3", "a4", "a5"], (.letx "v0" (.call "f5" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.nil))))) (.letx "v1" (.call "f5" (.cons (.name "a3") (.cons (.name "a4") (.cons (.name "a5") (.nil))))) (.ifx (.ifx (.ifx (.bin "<" (.name "v0") (.name "a1")) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.name "a2"))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.call "len" (.cons (.name "a0") (.nil))))) (.ifx (.ifx (.ifx (.bin "<" (.name "v1") (.name "a4")) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v1") (.name "a5"))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v1") (.call "len" (.cons (.name "a3") (.nil))))) (.num (1)) (.num (0))) (.ifx (.ifx (.ifx (.bin "<" (.name "v1") (.name "a4")) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v1") (.name "a5"))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v1") (.call "len" (.cons (.name "a3") (.nil))))) (.num (0)) (.letx "v2" (.call "f6" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "a2") (.nil))))) (.letx "v3" (.call "f6" (.cons (.name "a3") (.cons (.name "v1") (.cons (.name "a5") (.nil))))) (.ifx (.ifx (.ifx (.ifx (.bin "<=" (.name "v2") (.name "v0")) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "v2") (.name "a2"))) (.bin "==" (.num (0)) (.num (0))) (.bin "<=" (.name "v3") (.name "v1"))) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "v3") (.name "a5"))) (.num (0)) (.letx "v4" (.call "f16" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "v2") (.nil))))) (.letx "v5" (.call "f16" (.cons (.name "a3") (.cons (.name "v1") (.cons (.name "v3") (.nil))))) (.ifx (.ifx (.bin "==" (.name "v4") (.num (0))) (.bin "==" (.num (0)) (.num (0))) (.bin "!=" (.name "v4") (.name "v5"))) (.num (0)) (.call "f22" (.cons (.name "a0") (.cons (.name "v2") (.cons (.name "a2") (.cons (.name "a3") (.cons (.name "v3") (.cons (.name "a5") (.nil))))))))))))))))))⟩
def dNew_f21 : Def := ⟨"f21", ["a0", "a1", "a2", "a3", "a4", "a5"], (.letx "v0" (.call "f5" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.nil))))) (.letx "v1" (.call "f5" (.cons (.name "a3") (.cons (.name "a4") (.cons (.name "a5") (.nil))))) (.ifx (.ifx (.ifx (.ifx (.ifx (.ifx (.bin "<" (.name "v0") (.name "a1")) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.name "a2"))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.call "len" (.cons (.name "a0") (.nil))))) (.bin "==" (.num (0)) (.num (0))) (.bin "<" (.name "v1") (.name "a4"))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v1") (.name "a5"))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v1") (.call "len" (.cons (.name "a3") (.nil))))) (.num (0)) (.letx "v2" (.call "f6" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "a2") (.nil))))) (.letx "v3" (.call "f6" (.cons (.name "a3") (.cons (.name "v1") (.cons (.name "a5") (.nil))))) (.ifx (.ifx (.ifx (.ifx (.bin "==" (.name "v2") (.bin "+" (.name "v0") (.num (1)))) (.bin "==" (.index (.name "a0") (.name "v0")) (.num (114))) (.bin "==" (.num (0)) (.num (1)))) (.bin "==" (.name "v3") (.bin "+" (.name "v1") (.num (1)))) (.bin "==" (.num (0)) (.num (1)))) (.bin "==" (.index (.name "a3") (.name "v1")) (.num (114))) (.bin "==" (.num (0)) (.num (1)))) (.call "f22" (.cons (.name "a0") (.cons (.name "v2") (.cons (.name "a2") (.cons (.name "a3") (.cons (.name "v3") (.cons (.name "a5") (.nil)))))))) (.num (0))))))))⟩
def dNew_f20 : Def := ⟨"f20", ["a0", "a1", "a2", "a3", "a4"], (.ifx (.bin ">=" (.name "a1") (.call "len" (.cons (.name "a0") (.nil)))) (.num (0)) (.letx "v0" (.call "f2" (.cons (.name "a0") (.cons (.name "a1") (.nil)))) (.letx "v1" (.call "f4" (.cons (.name "a0") (.cons (.name "a1") (.nil)))) (.ifx (.ifx (.ifx (.ifx (.bin "<=" (.name "v1") (.name "a1")) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "v1") (.call "len" (.cons (.name "a0") (.nil))))) (.bin "==" (.num (0)) (.num (0))) (.bin "<" (.name "v0") (.name "a1"))) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "v0") (.name "v1"))) (.num (0)) (.letx "v2" (.call "f5" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "v0") (.nil))))) (.ifx (.ifx (.bin "<" (.name "v2") (.name "v0")) (.bin "==" (.call "f21" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "v0") (.cons (.name "a2") (.cons (.name "a3") (.cons (.name "a4") (.nil)))))))) (.num (1))) (.bin "==" (.num (0)) (.num (1)))) (.num (1)) (.call "f20" (.cons (.name "a0") (.cons (.name "v1") (.cons (.name "a2") (.cons (.name "a3") (.cons (.name "a4") (.nil)))))))))))))⟩
def dNew_f23 : Def := ⟨"f23", ["a0", "a1", "a2"], (.ifx (.ifx (.bin ">=" (.name "a1") (.name "a2")) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "a1") (.call "len" (.cons (.name "a0") (.nil))))) (.num (1)) (.ifx (.ifx (.bin "<" (.index (.name "a0") (.name "a1")) (.num (32))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.index (.name "a0") (.name "a1")) (.num (127)))) (.num (0)) (.call "f23" (.cons (.name "a0") (.cons (.bin "+" (.name "a1") (.num (1))) (.cons (.name "a2") (.nil)))))))⟩
def dNew_f1 : Def := ⟨"f1", ["a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7"], (.ifx (.bin ">=" (.name "a2") (.call "len" (.cons (.name "a1") (.nil)))) (.ifx (.ifx (.ifx (.bin "==" (.name "a3") (.num (2))) (.bin ">=" (.name "a4") (.num (1))) (.bin "==" (.num (0)) (.num (1)))) (.bin "<=" (.bin "+" (.name "a4") (.name "a5")) (.num (256))) (.bin "==" (.num (0)) (.num (1)))) (.ifx (.bin "==" (.name "a7") (.num (0))) (.num (1)) (.ifx (.bin "==" (.name "a7") (.num (1))) (.name "a4") (.ifx (.bin "==" (.name "a7") (.num (2))) (.name "a5") (.name "a6")))) (.num (0))) (.letx "v0" (.call "f2" (.cons (.name "a1") (.cons (.name "a2") (.nil)))) (.letx "v1" (.call "f4" (.cons (.name "a1") (.cons (.name "a2") (.nil)))) (.ifx (.ifx (.ifx (.ifx (.bin "<=" (.name "v1") (.name "a2")) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "v1") (.call "len" (.cons (.name "a1") (.nil))))) (.bin "==" (.num (0)) (.num (0))) (.bin "<" (.name "v0") (.name "a2"))) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "v0") (.name "v1"))) (.num (0)) (.ifx (.bin "==" (.call "f23" (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "v0") (.nil))))) (.num (0))) (.num (0)) (.letx "v2" (.call "f5" (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "v0") (.nil))))) (.ifx (.ifx (.bin "<" (.name "v2") (.name "a2")) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v2") (.name "v0"))) (.call "f1" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "v1") (.cons (.name "a3") (.cons (.name "a4") (.cons (.name "a5") (.cons (.name "a6") (.cons (.name "a7") (.nil)))))))))) (.ifx (.bin "==" (.name "a3") (.num (2))) (.num (0)) (.letx "v3" (.call "f6" (.cons (.name "a1") (.cons (.name "v2") (.cons (.name "v0") (.nil))))) (.ifx (.bin "!=" (.name "v3") (.bin "+" (.name "v2") (.num (1)))) (.num (0)) (.ifx (.bin "==" (.index (.name "a1") (.name "v2")) (.num (114))) (.ifx (.ifx (.bin "!=" (.name "a3") (.num (0))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.bin "+" (.name "a4") (.name "a5")) (.num (256)))) (.num (0)) (.letx "v4" (.call "f14" (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "v0") (.nil))))) (.ifx (.bin "==" (.name "v4") (.num (0))) (.num (0)) (.ifx (.bin "==" (.call "f20" (.cons (.name "a0") (.cons (.num (0)) (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "v0") (.nil))))))) (.num (0))) (.num (0)) (.letx "v5" (.ifx (.bin ">" (.name "v4") (.name "a6")) (.name "v4") (.name "a6")) (.call "f1" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "v1") (.cons (.num (0)) (.cons (.bin "+" (.name "a4") (.num (1))) (.cons (.name "a5") (.cons (.name "v5") (.cons (.name "a7") (.nil))))))))))))))) (.ifx (.bin "==" (.index (.name "a1") (.name "v2")) (.num (115))) (.ifx (.ifx (.bin "==" (.name "a4") (.num (0))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.bin "+" (.name "a4") (.name "a5")) (.num (256)))) (.num (0)) (.ifx (.bin "==" (.call "f8" (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "v0") (.cons (.bin "+" (.name "a4") (.name "a5")) (.nil)))))) (.num (0))) (.num (0)) (.call "f1" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "v1") (.cons (.num (1)) (.cons (.name "a4") (.cons (.bin "+" (.name "a5") (.num (1))) (.cons (.name "a6") (.cons (.name "a7") (.nil)))))))))))) (.ifx (.bin "==" (.index (.name "a1") (.name "v2")) (.num (113))) (.ifx (.ifx (.bin "==" (.name "a4") (.num (0))) (.bin "==" (.num (0)) (.num (0))) (.bin "==" (.call "f7" (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "v0") (.nil))))) (.num (0)))) (.num (0)) (.call "f1" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "v1") (.cons (.num (2)) (.cons (.name "a4") (.cons (.name "a5") (.cons (.name "a6") (.cons (.name "a7") (.nil))))))))))) (.num (0)))))))))))))))⟩
def dNew_f26 : Def := ⟨"f26", ["a0", "a1", "a2"], (.ifx (.bin ">=" (.name "a1") (.call "len" (.cons (.name "a0") (.nil)))) (.call "len" (.cons (.name "a0") (.nil))) (.letx "v0" (.call "f2" (.cons (.name "a0") (.cons (.name "a1") (.nil)))) (.letx "v1" (.call "f4" (.cons (.name "a0") (.cons (.name "a1") (.nil)))) (.ifx (.ifx (.ifx (.ifx (.bin "<=" (.name "v1") (.name "a1")) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "v1") (.call "len" (.cons (.name "a0") (.nil))))) (.bin "==" (.num (0)) (.num (0))) (.bin "<" (.name "v0") (.name "a1"))) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "v0") (.name "v1"))) (.call "len" (.cons (.name "a0") (.nil))) (.letx "v2" (.call "f5" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "v0") (.nil))))) (.ifx (.ifx (.bin "<" (.name "v2") (.name "a1")) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v2") (.name "v0"))) (.call "f26" (.cons (.name "a0") (.cons (.name "v1") (.cons (.name "a2") (.nil))))) (.ifx (.bin "==" (.name "a2") (.num (0))) (.name "a1") (.call "f26" (.cons (.name "a0") (.cons (.name "v1") (.cons (.bin "-" (.name "a2") (.num (1))) (.nil))))))))))))⟩
def dNew_f27 : Def := ⟨"f27", ["a0", "a1", "a2", "a3"], (.letx "v0" (.call "f5" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.nil))))) (.ifx (.ifx (.ifx (.bin "<" (.name "v0") (.name "a1")) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.name "a2"))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.call "len" (.cons (.name "a0") (.nil))))) (.num (85070591730234615865843651857942052864)) (.letx "v1" (.call "f6" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "a2") (.nil))))) (.ifx (.ifx (.bin "==" (.name "v1") (.bin "+" (.name "v0") (.num (1)))) (.bin "==" (.index (.name "a0") (.name "v0")) (.num (115))) (.bin "==" (.num (0)) (.num (1)))) (.call "f9" (.cons (.name "a0") (.cons (.name "v1") (.cons (.name "a2") (.cons (.name "a3") (.nil)))))) (.num (85070591730234615865843651857942052864))))))⟩
def dNew_f30 : Def := ⟨"f30", ["a0", "a1", "a2", "a3"], (.ifx (.bin "==" (.name "a3") (.num (0))) (.name "a2") (.letx "v0" (.bin "/" (.name "a1") (.num (42535295865117307932921825928971026432))) (.letx "v1" (.bin "*" (.num (2)) (.bin "%" (.name "a1") (.num (42535295865117307932921825928971026432)))) (.ifx (.bin ">=" (.name "a2") (.num (42535295865117307932921825928971026432))) (.num (85070591730234615865843651857942052864)) (.letx "v2" (.bin "*" (.num (2)) (.name "a2")) (.ifx (.bin "==" (.name "v0") (.num (1))) (.ifx (.bin ">=" (.bin "+" (.name "v2") (.name "a0")) (.num (85070591730234615865843651857942052864))) (.num (85070591730234615865843651857942052864)) (.call "f30" (.cons (.name "a0") (.cons (.name "v1") (.cons (.bin "+" (.name "v2") (.name "a0")) (.cons (.bin "-" (.name "a3") (.num (1))) (.nil))))))) (.call "f30" (.cons (.name "a0") (.cons (.name "v1") (.cons (.name "v2") (.cons (.bin "-" (.name "a3") (.num (1))) (.nil))))))))))))⟩
def dNew_f29 : Def := ⟨"f29", ["a0", "a1"], (.bin "/" (.call "f30" (.cons (.name "a0") (.cons (.name "a1") (.cons (.num (0)) (.cons (.num (126)) (.nil)))))) (.num (18446744073709551616)))⟩
def dNew_f31 : Def := ⟨"f31", ["a0", "a1"], (.bin "%" (.call "f30" (.cons (.name "a0") (.cons (.name "a1") (.cons (.num (0)) (.cons (.num (126)) (.nil)))))) (.num (18446744073709551616)))⟩
def dNew_f28 : Def := ⟨"f28", ["a0", "a1", "a2"], (.ifx (.ifx (.ifx (.ifx (.bin "==" (.name "a0") (.num (0))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "a0") (.num (85070591730234615865843651857942052864)))) (.bin "==" (.num (0)) (.num (0))) (.bin "==" (.name "a1") (.num (0)))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "a1") (.num (170141183460469231731687303715884105728)))) (.num (0)) (.ifx (.bin ">=" (.name "a1") (.num (85070591730234615865843651857942052864))) (.letx "v2" (.call "f29" (.cons (.name "a0") (.cons (.bin "-" (.name "a1") (.num (85070591730234615865843651857942052864))) (.nil)))) (.letx "v3" (.call "f31" (.cons (.name "a0") (.cons (.bin "-" (.name "a1") (.num (85070591730234615865843651857942052864))) (.nil)))) (.ifx (.bin ">=" (.name "v2") (.num (4611686018427387904))) (.num (0)) (.ifx (.bin "==" (.name "a2") (.num (0))) (.bin "+" (.num (4611686018427387904)) (.name "v2")) (.name "v3"))))) (.letx "v0" (.call "f29" (.cons (.name "a0") (.cons (.bin "-" (.num (85070591730234615865843651857942052864)) (.name "a1")) (.nil)))) (.letx "v1" (.call "f31" (.cons (.name "a0") (.cons (.bin "-" (.num (85070591730234615865843651857942052864)) (.name "a1")) (.nil)))) (.ifx (.bin ">=" (.name "v0") (.num (4611686018427387904))) (.num (0)) (.ifx (.bin "==" (.name "v1") (.num (0))) (.ifx (.bin "==" (.name "a2") (.num (0))) (.bin "-" (.num (4611686018427387904)) (.name "v0")) (.num (0))) (.ifx (.bin "==" (.name "a2") (.num (0))) (.bin "-" (.num (4611686018427387903)) (.name "v0")) (.bin "-" (.num (18446744073709551616)) (.name "v1")))))))))⟩
def dNew_f33 : Def := ⟨"f33", ["a0", "a1"], (.ifx (.ifx (.ifx (.ifx (.bin "==" (.name "a0") (.num (0))) (.bin "==" (.num (0)) (.num (0))) (.bin "==" (.name "a1") (.num (0)))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "a0") (.num (170141183460469231731687303715884105728)))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "a1") (.num (170141183460469231731687303715884105728)))) (.num (0)) (.ifx (.bin "<=" (.bin "+" (.name "a0") (.name "a1")) (.num (85070591730234615865843651857942052864))) (.num (0)) (.ifx (.bin ">=" (.bin "+" (.name "a0") (.name "a1")) (.num (255211775190703847597530955573826158592))) (.num (0)) (.bin "-" (.bin "+" (.name "a0") (.name "a1")) (.num (85070591730234615865843651857942052864))))))⟩
def dNew_f32 : Def := ⟨"f32", ["a0", "a1", "a2"], (.ifx (.bin "==" (.name "a2") (.num (0))) (.bin "/" (.call "f33" (.cons (.name "a0") (.cons (.name "a1") (.nil)))) (.num (18446744073709551616))) (.bin "%" (.call "f33" (.cons (.name "a0") (.cons (.name "a1") (.nil)))) (.num (18446744073709551616))))⟩
def dNew_f37 : Def := ⟨"f37", ["a0", "a1", "a2", "a3", "a4", "a5"], (.ifx (.bin "==" (.name "a4") (.num (0))) (.ifx (.bin "==" (.name "a5") (.num (0))) (.name "a2") (.name "a3")) (.letx "v0" (.bin "/" (.name "a0") (.num (42535295865117307932921825928971026432))) (.letx "v1" (.bin "*" (.num (2)) (.bin "%" (.name "a0") (.num (42535295865117307932921825928971026432)))) (.letx "v2" (.bin "+" (.bin "*" (.num (2)) (.name "a3")) (.name "v0")) (.letx "v3" (.bin "%" (.bin "*" (.num (2)) (.name "a2")) (.num (85070591730234615865843651857942052864))) (.ifx (.bin ">=" (.name "v2") (.name "a1")) (.call "f37" (.cons (.name "v1") (.cons (.name "a1") (.cons (.bin "+" (.name "v3") (.num (1))) (.cons (.bin "-" (.name "v2") (.name "a1")) (.cons (.bin "-" (.name "a4") (.num (1))) (.cons (.name "a5") (.nil)))))))) (.call "f37" (.cons (.name "v1") (.cons (.name "a1") (.cons (.name "v3") (.cons (.name "v2") (.cons (.bin "-" (.name "a4") (.num (1))) (.cons (.name "a5") (.nil))))))))))))))⟩
def dNew_f36 : Def := ⟨"f36", ["a0", "a1"], (.bin "/" (.call "f37" (.cons (.name "a0") (.cons (.name "a1") (.cons (.num (0)) (.cons (.num (0)) (.cons (.num (126)) (.cons (.num (0)) (.nil)))))))) (.num (18446744073709551616)))⟩
def dNew_f38 : Def := ⟨"f38", ["a0", "a1"], (.bin "%" (.call "f37" (.cons (.name "a0") (.cons (.name "a1") (.cons (.num (0)) (.cons (.num (0)) (.cons (.num (126)) (.cons (.num (0)) (.nil)))))))) (.num (18446744073709551616)))⟩
def dNew_f39 : Def := ⟨"f39", ["a0", "a1"], (.bin "/" (.call "f37" (.cons (.name "a0") (.cons (.name "a1") (.cons (.num (0)) (.cons (.num (0)) (.cons (.num (126)) (.cons (.num (1)) (.nil)))))))) (.num (18446744073709551616)))⟩
def dNew_f40 : Def := ⟨"f40", ["a0", "a1"], (.bin "%" (.call "f37" (.cons (.name "a0") (.cons (.name "a1") (.cons (.num (0)) (.cons (.num (0)) (.cons (.num (126)) (.cons (.num (1)) (.nil)))))))) (.num (18446744073709551616)))⟩
def dNew_f35 : Def := ⟨"f35", ["a0", "a1", "a2", "a3"], (.letx "v0" (.call "f36" (.cons (.name "a0") (.cons (.name "a1") (.nil)))) (.letx "v1" (.call "f38" (.cons (.name "a0") (.cons (.name "a1") (.nil)))) (.letx "v2" (.call "f39" (.cons (.name "a0") (.cons (.name "a1") (.nil)))) (.letx "v3" (.call "f40" (.cons (.name "a0") (.cons (.name "a1") (.nil)))) (.ifx (.bin ">=" (.name "v0") (.num (4611686018427387904))) (.num (0)) (.ifx (.ifx (.bin "==" (.name "v2") (.num (0))) (.bin "==" (.name "v3") (.num (0))) (.bin "==" (.num (0)) (.num (1)))) (.ifx (.bin "==" (.name "v1") (.num (0))) (.ifx (.bin "==" (.name "a3") (.num (0))) (.bin "-" (.num (4611686018427387904)) (.name "v0")) (.num (0))) (.ifx (.bin "==" (.name "a3") (.num (0))) (.bin "-" (.num (4611686018427387903)) (.name "v0")) (.bin "-" (.num (18446744073709551616)) (.name "v1")))) (.ifx (.bin "==" (.name "a2") (.num (0))) (.num (0)) (.ifx (.ifx (.bin "==" (.name "v0") (.num (4611686018427387903))) (.bin "==" (.name "v1") (.num (18446744073709551615))) (.bin "==" (.num (0)) (.num (1)))) (.num (0)) (.ifx (.bin "==" (.name "a3") (.num (0))) (.bin "-" (.num (4611686018427387903)) (.name "v0")) (.bin "-" (.num (18446744073709551615)) (.name "v1")))))))))))⟩
def dNew_f34 : Def := ⟨"f34", ["a0", "a1", "a2", "a3"], (.ifx (.ifx (.ifx (.ifx (.bin "==" (.name "a0") (.num (0))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "a0") (.num (170141183460469231731687303715884105728)))) (.bin "==" (.num (0)) (.num (0))) (.bin "==" (.name "a1") (.num (0)))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "a1") (.num (85070591730234615865843651857942052864)))) (.num (0)) (.ifx (.bin ">=" (.name "a0") (.num (85070591730234615865843651857942052864))) (.letx "v0" (.bin "-" (.name "a0") (.num (85070591730234615865843651857942052864))) (.letx "v1" (.call "f36" (.cons (.name "v0") (.cons (.name "a1") (.nil)))) (.letx "v2" (.call "f38" (.cons (.name "v0") (.cons (.name "a1") (.nil)))) (.letx "v3" (.call "f39" (.cons (.name "v0") (.cons (.name "a1") (.nil)))) (.letx "v4" (.call "f40" (.cons (.name "v0") (.cons (.name "a1") (.nil)))) (.ifx (.bin ">=" (.name "v1") (.num (4611686018427387904))) (.num (0)) (.ifx (.ifx (.bin "==" (.name "a2") (.num (0))) (.ifx (.bin "!=" (.name "v3") (.num (0))) (.bin "==" (.num (0)) (.num (0))) (.bin "!=" (.name "v4") (.num (0)))) (.bin "==" (.num (0)) (.num (1)))) (.num (0)) (.ifx (.bin "==" (.name "a3") (.num (0))) (.bin "+" (.num (4611686018427387904)) (.name "v1")) (.name "v2"))))))))) (.call "f35" (.cons (.bin "-" (.num (85070591730234615865843651857942052864)) (.name "a0")) (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a3") (.nil))))))))⟩
def dNew_f42 : Def := ⟨"f42", ["a0", "a1", "a2", "a3"], (.letx "v0" (.call "f5" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.nil))))) (.ifx (.ifx (.ifx (.bin "<" (.name "v0") (.name "a1")) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.name "a2"))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.call "len" (.cons (.name "a0") (.nil))))) (.num (85070591730234615865843651857942052864)) (.letx "v1" (.call "f6" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "a2") (.nil))))) (.ifx (.ifx (.bin "<=" (.name "v1") (.name "v0")) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "v1") (.name "a2"))) (.num (0)) (.ifx (.bin "==" (.name "a3") (.num (0))) (.call "f16" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "v1") (.nil))))) (.call "f42" (.cons (.name "a0") (.cons (.name "v1") (.cons (.name "a2") (.cons (.bin "-" (.name "a3") (.num (1))) (.nil)))))))))))⟩
def dNew_f41 : Def := ⟨"f41", ["a0", "a1", "a2", "a3"], (.letx "v0" (.call "f5" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.nil))))) (.ifx (.ifx (.ifx (.bin "<" (.name "v0") (.name "a1")) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.name "a2"))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.call "len" (.cons (.name "a0") (.nil))))) (.num (0)) (.letx "v1" (.call "f6" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "a2") (.nil))))) (.ifx (.ifx (.bin "==" (.name "v1") (.bin "+" (.name "v0") (.num (1)))) (.bin "==" (.index (.name "a0") (.name "v0")) (.num (114))) (.bin "==" (.num (0)) (.num (1)))) (.call "f42" (.cons (.name "a0") (.cons (.name "v1") (.cons (.name "a2") (.cons (.name "a3") (.nil)))))) (.num (0))))))⟩
def dNew_f25 : Def := ⟨"f25", ["a0", "a1", "a2", "a3", "a4"], (.letx "v0" (.call "f26" (.cons (.name "a0") (.cons (.num (0)) (.cons (.name "a3") (.nil))))) (.ifx (.bin ">=" (.name "v0") (.call "len" (.cons (.name "a0") (.nil)))) (.num (0)) (.letx "v1" (.call "f2" (.cons (.name "a0") (.cons (.name "v0") (.nil)))) (.ifx (.ifx (.bin "<" (.name "v1") (.name "v0")) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "v1") (.call "len" (.cons (.name "a0") (.nil))))) (.num (0)) (.ifx (.bin "<" (.name "a3") (.name "a1")) (.ifx (.bin "==" (.name "a4") (.num (0))) (.bin "/" (.call "f41" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "v1") (.cons (.name "a2") (.nil)))))) (.num (18446744073709551616))) (.bin "%" (.call "f41" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "v1") (.cons (.name "a2") (.nil)))))) (.num (18446744073709551616)))) (.letx "v2" (.call "f27" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "v1") (.cons (.num (0)) (.nil)))))) (.ifx (.bin ">=" (.name "v2") (.name "a3")) (.num (0)) (.letx "v3" (.call "f27" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "v1") (.cons (.num (1)) (.nil)))))) (.ifx (.bin "==" (.name "v3") (.num (0))) (.num (0)) (.letx "v4" (.call "f27" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "v1") (.cons (.num (2)) (.nil)))))) (.ifx (.bin ">=" (.name "v4") (.name "a3")) (.num (0)) (.letx "v5" (.call "f27" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "v1") (.cons (.num (3)) (.nil)))))) (.ifx (.bin "==" (.name "v5") (.num (0))) (.num (0)) (.letx "v6" (.call "f27" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "v1") (.cons (.num (4)) (.nil)))))) (.ifx (.bin "==" (.name "v6") (.num (0))) (.num (0)) (.letx "v7" (.bin "+" (.bin "*" (.call "f25" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "v2") (.cons (.num (0)) (.nil))))))) (.num (18446744073709551616))) (.call "f25" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "v2") (.cons (.num (1)) (.nil)))))))) (.letx "v8" (.bin "+" (.bin "*" (.call "f25" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "v4") (.cons (.num (0)) (.nil))))))) (.num (18446744073709551616))) (.call "f25" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "v4") (.cons (.num (1)) (.nil)))))))) (.letx "v9" (.bin "+" (.bin "*" (.call "f28" (.cons (.name "v3") (.cons (.name "v7") (.cons (.num (0)) (.nil))))) (.num (18446744073709551616))) (.call "f28" (.cons (.name "v3") (.cons (.name "v7") (.cons (.num (1)) (.nil)))))) (.letx "v10" (.bin "+" (.bin "*" (.call "f28" (.cons (.name "v5") (.cons (.name "v8") (.cons (.num (0)) (.nil))))) (.num (18446744073709551616))) (.call "f28" (.cons (.name "v5") (.cons (.name "v8") (.cons (.num (1)) (.nil)))))) (.letx "v11" (.bin "+" (.bin "*" (.call "f32" (.cons (.name "v9") (.cons (.name "v10") (.cons (.num (0)) (.nil))))) (.num (18446744073709551616))) (.call "f32" (.cons (.name "v9") (.cons (.name "v10") (.cons (.num (1)) (.nil)))))) (.letx "v12" (.ifx (.bin "==" (.name "a2") (.num (0))) (.num (1)) (.num (0))) (.call "f34" (.cons (.name "v11") (.cons (.name "v6") (.cons (.name "v12") (.cons (.name "a4") (.nil)))))))))))))))))))))))))))⟩
def dNew_f44 : Def := ⟨"f44", ["a0", "a1", "a2", "a3"], (.ifx (.bin ">=" (.name "a2") (.name "a3")) (.num (0)) (.letx "v0" (.call "f26" (.cons (.name "a0") (.cons (.num (0)) (.cons (.name "a2") (.nil))))) (.ifx (.bin ">=" (.name "v0") (.call "len" (.cons (.name "a0") (.nil)))) (.num (0)) (.letx "v1" (.call "f2" (.cons (.name "a0") (.cons (.name "v0") (.nil)))) (.ifx (.ifx (.bin "<" (.name "v1") (.name "v0")) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "v1") (.call "len" (.cons (.name "a0") (.nil))))) (.num (0)) (.letx "v2" (.call "f27" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "v1") (.cons (.num (0)) (.nil)))))) (.ifx (.bin "==" (.name "v2") (.name "a1")) (.num (1)) (.letx "v3" (.call "f27" (.cons (.name "a0") (.cons (.name "v0") (.cons (.name "v1") (.cons (.num (2)) (.nil)))))) (.ifx (.bin "==" (.name "v3") (.name "a1")) (.num (1)) (.call "f44" (.cons (.name "a0") (.cons (.name "a1") (.cons (.bin "+" (.name "a2") (.num (1))) (.cons (.name "a3") (.nil)))))))))))))))⟩
def dNew_f43 : Def := ⟨"f43", ["a0", "a1", "a2", "a3", "a4"], (.ifx (.bin ">=" (.bin "+" (.name "a3") (.num (1))) (.name "a4")) (.num (1)) (.ifx (.bin "==" (.call "f44" (.cons (.name "a0") (.cons (.name "a3") (.cons (.bin "+" (.name "a3") (.num (1))) (.cons (.name "a4") (.nil)))))) (.num (1))) (.call "f43" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.bin "+" (.name "a3") (.num (1))) (.cons (.name "a4") (.nil))))))) (.ifx (.ifx (.bin "==" (.call "f25" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a3") (.cons (.num (0)) (.nil))))))) (.num (0))) (.bin "==" (.call "f25" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.name "a3") (.cons (.num (1)) (.nil))))))) (.num (0))) (.bin "==" (.num (0)) (.num (1)))) (.num (0)) (.call "f43" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.bin "+" (.name "a3") (.num (1))) (.cons (.name "a4") (.nil))))))))))⟩
def dNew_f24 : Def := ⟨"f24", ["a0", "a1", "a2", "a3", "a4"], (.ifx (.bin ">=" (.name "a3") (.name "a4")) (.num (1)) (.ifx (.bin "==" (.name "a2") (.num (0))) (.num (0)) (.ifx (.bin "==" (.call "f43" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a3") (.cons (.name "a1") (.cons (.name "a2") (.nil))))))) (.num (0))) (.num (0)) (.letx "v0" (.call "f25" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a3") (.cons (.bin "-" (.name "a2") (.num (1))) (.cons (.num (0)) (.nil))))))) (.letx "v1" (.call "f25" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a3") (.cons (.bin "-" (.name "a2") (.num (1))) (.cons (.num (1)) (.nil))))))) (.ifx (.bin "==" (.name "a3") (.num (0))) (.ifx (.ifx (.ifx (.bin "==" (.name "v0") (.num (0))) (.bin "==" (.name "v1") (.num (0))) (.bin "==" (.num (0)) (.num (1)))) (.bin "==" (.num (0)) (.num (0))) (.bin ">=" (.name "v0") (.num (4611686018427387904)))) (.num (0)) (.call "f24" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.bin "+" (.name "a3") (.num (1))) (.cons (.name "a4") (.nil)))))))) (.ifx (.ifx (.bin "!=" (.name "v0") (.num (4611686018427387904))) (.bin "==" (.num (0)) (.num (0))) (.bin "!=" (.name "v1") (.num (0)))) (.num (0)) (.call "f24" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") (.cons (.bin "+" (.name "a3") (.num (1))) (.cons (.name "a4") (.nil))))))))))))))⟩
def dNew_f45 : Def := ⟨"f45", ["a0", "a1"], (.ifx (.bin ">=" (.name "a1") (.call "len" (.cons (.name "a0") (.nil)))) (.num (1)) (.letx "v0" (.call "f2" (.cons (.name "a0") (.cons (.name "a1") (.nil)))) (.letx "v1" (.call "f4" (.cons (.name "a0") (.cons (.name "a1") (.nil)))) (.ifx (.ifx (.ifx (.ifx (.bin "<=" (.name "v1") (.name "a1")) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "v1") (.call "len" (.cons (.name "a0") (.nil))))) (.bin "==" (.num (0)) (.num (0))) (.bin "<" (.name "v0") (.name "a1"))) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "v0") (.name "v1"))) (.num (0)) (.ifx (.bin "==" (.call "f23" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "v0") (.nil))))) (.num (0))) (.num (0)) (.letx "v2" (.call "f5" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "v0") (.nil))))) (.ifx (.bin ">=" (.name "v2") (.name "v0")) (.call "f45" (.cons (.name "a0") (.cons (.name "v1") (.nil)))) (.ifx (.bin "==" (.call "f14" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "v0") (.nil))))) (.num (0))) (.num (0)) (.call "f45" (.cons (.name "a0") (.cons (.name "v1") (.nil))))))))))))⟩
def dNew_f0 : Def := ⟨"f0", ["a0", "a1"], (.ifx (.bin "==" (.call "f45" (.cons (.name "a0") (.cons (.num (0)) (.nil)))) (.num (0))) (.num (0)) (.ifx (.bin "==" (.call "f1" (.cons (.name "a0") (.cons (.name "a1") (.cons (.num (0)) (.cons (.num (0)) (.cons (.num (0)) (.cons (.num (0)) (.cons (.num (0)) (.cons (.num (0)) (.nil)))))))))) (.num (0))) (.num (0)) (.letx "v0" (.call "f1" (.cons (.name "a0") (.cons (.name "a1") (.cons (.num (0)) (.cons (.num (0)) (.cons (.num (0)) (.cons (.num (0)) (.cons (.num (0)) (.cons (.num (1)) (.nil)))))))))) (.letx "v1" (.call "f1" (.cons (.name "a0") (.cons (.name "a1") (.cons (.num (0)) (.cons (.num (0)) (.cons (.num (0)) (.cons (.num (0)) (.cons (.num (0)) (.cons (.num (2)) (.nil)))))))))) (.letx "v2" (.call "f1" (.cons (.name "a0") (.cons (.name "a1") (.cons (.num (0)) (.cons (.num (0)) (.cons (.num (0)) (.cons (.num (0)) (.cons (.num (0)) (.cons (.num (3)) (.nil)))))))))) (.ifx (.ifx (.ifx (.ifx (.bin ">" (.name "v0") (.num (256))) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "v1") (.num (256)))) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.bin "+" (.name "v0") (.name "v1")) (.num (256)))) (.bin "==" (.num (0)) (.num (0))) (.bin ">" (.name "v2") (.num (1048576)))) (.num (0)) (.call "f24" (.cons (.name "a1") (.cons (.name "v0") (.cons (.bin "+" (.name "v0") (.name "v1")) (.cons (.num (0)) (.cons (.name "v2") (.nil)))))))))))))⟩

def expectedDefsNew : List Def := [dNew_f3, dNew_f2, dNew_f4, dNew_f5, dNew_f6, dNew_f7, dNew_f12, dNew_f11, dNew_f10, dNew_f9, dNew_f13, dNew_f8, dNew_f19, dNew_f18, dNew_f17, dNew_f16, dNew_f15, dNew_f14, dNew_f22, dNew_f21, dNew_f20, dNew_f23, dNew_f1, dNew_f26, dNew_f27, dNew_f30, dNew_f29, dNew_f31, dNew_f28, dNew_f33, dNew_f32, dNew_f37, dNew_f36, dNew_f38, dNew_f39, dNew_f40, dNew_f35, dNew_f34, dNew_f42, dNew_f41, dNew_f25, dNew_f44, dNew_f43, dNew_f24, dNew_f45, dNew_f0]

def renNewToOld (f : String) : String :=
  match f with
  | "f1" => "f35"
  | "f10" => "f20"
  | "f11" => "f21"
  | "f12" => "f22"
  | "f13" => "f38"
  | "f14" => "f39"
  | "f15" => "f40"
  | "f16" => "f29"
  | "f17" => "f30"
  | "f18" => "f31"
  | "f19" => "f32"
  | "f2" => "f26"
  | "f20" => "f41"
  | "f21" => "f42"
  | "f22" => "f43"
  | "f23" => "f44"
  | "f24" => "f1"
  | "f25" => "f2"
  | "f26" => "f23"
  | "f27" => "f16"
  | "f28" => "f12"
  | "f29" => "f15"
  | "f3" => "f25"
  | "f30" => "f14"
  | "f31" => "f13"
  | "f32" => "f10"
  | "f33" => "f11"
  | "f34" => "f3"
  | "f35" => "f4"
  | "f36" => "f7"
  | "f37" => "f6"
  | "f38" => "f5"
  | "f39" => "f8"
  | "f4" => "f24"
  | "f40" => "f9"
  | "f41" => "f27"
  | "f42" => "f28"
  | "f43" => "f33"
  | "f44" => "f34"
  | "f5" => "f18"
  | "f6" => "f17"
  | "f7" => "f36"
  | "f8" => "f37"
  | "f9" => "f19"
  | s => s

theorem renNewToOld_safe : ∀ f, f ≠ "len" → !own.contains f →
    renNewToOld f ≠ "len" ∧ !own.contains (renNewToOld f) := by
  intro f h1 h2
  unfold renNewToOld
  split <;> first | exact ⟨h1, h2⟩ | exact ⟨by decide, by decide⟩

private def checkDefNew (dNew : Def) : Bool :=
  match findDef expectedDefs (renNewToOld dNew.name) with
  | some dOld =>
    decide (dOld.params = dNew.params) &&
    decide (dOld.body = renameExpr renNewToOld (unletExpr dNew.body)) &&
    isCoreExpr dNew.body && noLetShadow dNew.body &&
    callsIn (expectedDefsNew.map Def.name) dNew.body
  | none => false
private theorem check_chunk_0 : ([dNew_f3, dNew_f2, dNew_f4, dNew_f5, dNew_f6, dNew_f7, dNew_f12, dNew_f11, dNew_f10, dNew_f9, dNew_f13, dNew_f8] : List Def).all checkDefNew = true := by decide
private theorem check_chunk_1 : ([dNew_f19, dNew_f18, dNew_f17, dNew_f16, dNew_f15, dNew_f14, dNew_f22, dNew_f21, dNew_f20, dNew_f23, dNew_f1, dNew_f26] : List Def).all checkDefNew = true := by decide
private theorem check_chunk_2 : ([dNew_f27, dNew_f30, dNew_f29, dNew_f31, dNew_f28, dNew_f33, dNew_f32, dNew_f37, dNew_f36, dNew_f38, dNew_f39, dNew_f40] : List Def).all checkDefNew = true := by decide
private theorem check_chunk_3 : ([dNew_f35, dNew_f34, dNew_f42, dNew_f41, dNew_f25, dNew_f44, dNew_f43, dNew_f24, dNew_f45, dNew_f0] : List Def).all checkDefNew = true := by decide
theorem expectedDefsNew_ok : expectedDefsNew.all checkDefNew = true := by
  have heq : expectedDefsNew = ([dNew_f3, dNew_f2, dNew_f4, dNew_f5, dNew_f6, dNew_f7, dNew_f12, dNew_f11, dNew_f10, dNew_f9, dNew_f13, dNew_f8] : List Def) ++ ([dNew_f19, dNew_f18, dNew_f17, dNew_f16, dNew_f15, dNew_f14, dNew_f22, dNew_f21, dNew_f20, dNew_f23, dNew_f1, dNew_f26] : List Def) ++ ([dNew_f27, dNew_f30, dNew_f29, dNew_f31, dNew_f28, dNew_f33, dNew_f32, dNew_f37, dNew_f36, dNew_f38, dNew_f39, dNew_f40] : List Def) ++ ([dNew_f35, dNew_f34, dNew_f42, dNew_f41, dNew_f25, dNew_f44, dNew_f43, dNew_f24, dNew_f45, dNew_f0] : List Def) := rfl
  rw [heq]; simp only [List.all_append, check_chunk_0, check_chunk_1, check_chunk_2, check_chunk_3, Bool.and_self]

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

end RefuteBridge
