import SoundTop
import Reader
import RefuteVerify

/-!
# Decoded contract definitions and structural `SExpr` evaluator for `refute_check`

1. Defines `evalBody`, a fuel-free structural evaluator for straight-line `SExpr`
   bodies parameterized by an `Oracle` for callees, and proves `evalBody_sound`
   directly into `Ode.Value`.
2. Records the 46 canonical `Def` equations `def_f6 .. def_f0` of contract
   `kqsfb5mw5febtzvowlj3g55aicum4fsaf2ofienu3ing5ip4qaua` and the decidable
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
  ⟨"f34", ["a0", "a1", "a2", "a3"], (ite_ (b ">=" (v "a2") (v "a3")) (n 0) (ite_ (b ">=" e0 (lenx (v "a0"))) (n 0) (ite_ (orx (b "<" e1 e0) (b ">" e1 (lenx (v "a0")))) (n 0) (ite_ (orx (b "==" (c "f16" [(v "a0"), e0, e1, (n 0)]) (v "a1")) (b "==" (c "f16" [(v "a0"), e0, e1, (n 2)]) (v "a1"))) (n 1) (c "f34" [(v "a0"), (v "a1"), (b "+" (v "a2") (n 1)), (v "a3")])))))⟩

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

end RefuteBridge
