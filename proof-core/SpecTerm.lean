import Contract
/-!
# What the text of a definition says

To `accord-verify-lean`, a definition in a contract's text means what `evalSpec` finds: a value, or none (a difference below zero, a place outside a list). Here is, for each kind of expression, what the value can only be, as a term of Lean. `InLean.lean`
puts these together along a text.
-/

namespace InLean

open Ode

/-! ## Numbers, their bytes and words of four bytes: the lowest byte comes first. All else in the terms is Lean's own. -/

/-- The `w` bytes of a number. -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | w + 1, x => x % 256 :: leBytes w (x / 256)
def wordsOf : List Nat → List Nat
  | a :: b :: c :: d :: rest => (a + 256 * b + 65536 * c + 16777216 * d) :: wordsOf rest
  | _ => []
def bytesOf (l : List Nat) : List Nat := l.flatMap fun w => [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216 % 256]

/-! ## Values: numbers (each a `Nat` in Lean) and lists of them -/

def nat (k : Nat) : Val := .int k
/-- A list of things of one kind. (`vals nat` is `Val.bytes`.) -/
def vals {α : Type} (c : α → Val) (l : List α) : Val := .list (l.map c)

/-- With at most n steps nested, `e` has the value `w` or none. -/
def Is (defs : List Def) (n : Nat) (env : List (String × Val)) (e : SExpr) (w : Val) : Prop := ∀ k, k ≤ n → ∀ v, evalSpec defs k env e = some v → v = w
/-- The same of a list of expressions, one step further in. -/
def Are (defs : List Def) (n : Nat) (env : List (String × Val)) (e : SExpr) (ws : List Val) : Prop := ∀ k, k < n → ∀ vs, evalList (evalSpec defs k env) e = some vs → vs = ws

variable {defs : List Def} {n : Nat} {env : List (String × Val)} {a b c d e : SExpr} {w w' : Val} {x y z : Nat}

/-- One step, and what is under it. -/
theorem Is.of (h : ∀ k, k < n → ∀ v, evalSpec defs (k + 1) env e = some v → v = w) : Is defs n env e w := fun k hk v hv => by
  cases k with
  | zero => cases hv
  | succ k => exact h k (by omega) v hv
theorem Is.at (h : Is defs n env e w) {k : Nat} (hk : k < n) {v : Val} (hv : evalSpec defs k env e = some v) : v = w := h k (by omega) v hv

theorem num_ {i : Int} (h : i = x) : Is defs n env (.num i) (nat x) := .of fun k _ v hv => by
  subst h; rw [evalSpec, ite_eq_left (Int.natCast_nonneg x)] at hv; cases hv; rfl
theorem name_ {s : String} (h : env.lookup s = some w) : Is defs n env (.name s) w := .of fun k _ v hv => by
  rw [evalSpec, h] at hv; cases hv; rfl

/-! ## Operators -/

theorem bin_ {op : String} {u u' : Val} (ha : Is defs n env a u) (hb : Is defs n env b u') (h : ∀ v, binop op u u' = some v → v = w) : Is defs n env (.bin op a b) w := .of fun k hk v hv => by
  rw [evalSpec] at hv
  split at hv
  · rename_i e1 e2; rw [ha.at hk e1, hb.at hk e2] at hv; exact h v hv
  · cases hv

section
variable (ha : Is defs n env a (nat x)) (hb : Is defs n env b (nat y))
include ha hb
theorem add_ : Is defs n env (.bin "+" a b) (nat (x + y)) := bin_ ha hb fun v h => by cases h; rfl
theorem sub_ : Is defs n env (.bin "-" a b) (nat (x - y)) := bin_ ha hb fun v h => by
  change (if (y : Int) ≤ x then some (Val.int (x - y)) else none) = _ at h
  split at h <;> cases h; exact congrArg Val.int (by omega)
theorem mul_ : Is defs n env (.bin "*" a b) (nat (x * y)) := bin_ ha hb fun v h => by cases h; exact congrArg Val.int (Int.natCast_mul x y).symm
theorem div_ : Is defs n env (.bin "/" a b) (nat (x / y)) := bin_ ha hb fun v h => by
  change (if (0 : Int) < y then some (Val.int (x / y)) else none) = _ at h
  split at h <;> cases h; exact congrArg Val.int (Int.natCast_ediv x y).symm
theorem mod_ : Is defs n env (.bin "%" a b) (nat (x % y)) := bin_ ha hb fun v h => by
  change (if (0 : Int) < y then some (Val.int (x % y)) else none) = _ at h
  split at h <;> cases h; exact congrArg Val.int (Int.natCast_emod x y).symm
theorem xor_ : Is defs n env (.bin "^" a b) (nat (x ^^^ y)) := bin_ ha hb fun v h => by
  change (if (0 : Int) ≤ x ∧ (0 : Int) ≤ y then some (Val.int ((x : Int).toNat ^^^ (y : Int).toNat : Nat)) else none) = _ at h
  split at h <;> cases h; rfl
theorem or_ : Is defs n env (.bin "|" a b) (nat (x ||| y)) := bin_ ha hb fun v h => by
  change (if (0 : Int) ≤ x ∧ (0 : Int) ≤ y then some (Val.int ((x : Int).toNat ||| (y : Int).toNat : Nat)) else none) = _ at h
  split at h <;> cases h; rfl
theorem and_ : Is defs n env (.bin "&" a b) (nat (x &&& y)) := bin_ ha hb fun v h => by
  change (if (0 : Int) ≤ x ∧ (0 : Int) ≤ y then some (Val.int ((x : Int).toNat &&& (y : Int).toNat : Nat)) else none) = _ at h
  split at h <;> cases h; rfl
theorem add32_ : Is defs n env (.bin "+32" a b) (nat ((x + y) % 4294967296)) := bin_ ha hb fun v h => by
  change (if (0 : Int) ≤ x ∧ (0 : Int) ≤ y then some (Val.int (((x : Int).toNat + (y : Int).toNat) % W32 : Nat)) else none) = _ at h
  split at h <;> cases h; rfl
theorem sub32_ : Is defs n env (.bin "-32" a b) (nat ((x + 4294967295 * y) % 4294967296)) := bin_ ha hb fun v h => by
  change (if (0 : Int) ≤ x ∧ (0 : Int) ≤ y then some (Val.int (((x : Int).toNat + (W32 - 1) * (y : Int).toNat) % W32 : Nat)) else none) = _ at h
  split at h <;> cases h; rfl
theorem mul32_ : Is defs n env (.bin "*32" a b) (nat (x * y % 4294967296)) := bin_ ha hb fun v h => by
  change (if (0 : Int) ≤ x ∧ (0 : Int) ≤ y then some (Val.int ((x : Int).toNat * (y : Int).toNat % W32 : Nat)) else none) = _ at h
  split at h <;> cases h; rfl
theorem rotr32_ : Is defs n env (.bin ">>>32" a b) (nat (rotr x y)) := bin_ ha hb fun v h => by
  simp only [nat, binop, beq_iff_eq, String.reduceEq, ↓reduceIte] at h
  by_cases hc : (0 : Int) ≤ x ∧ (x : Int) < W32 ∧ (0 : Int) ≤ y ∧ (y : Int) ≤ 32
  · rw [ite_eq_left hc] at h; cases h; rfl
  · rw [ite_eq_right hc] at h; cases h
theorem shr32_ : Is defs n env (.bin ">>32" a b) (nat (x >>> y)) := bin_ ha hb fun v h => by
  simp only [nat, binop, beq_iff_eq, String.reduceEq, ↓reduceIte] at h
  by_cases hc : (0 : Int) ≤ x ∧ (0 : Int) ≤ y ∧ (y : Int) < 32
  · rw [ite_eq_left hc] at h; cases h; rfl
  · rw [ite_eq_right hc] at h; cases h
theorem add64_ : Is defs n env (.bin "+64" a b) (nat ((x + y) % 18446744073709551616)) := bin_ ha hb fun v h => by
  change (if (0 : Int) ≤ x ∧ (0 : Int) ≤ y then some (Val.int (((x : Int).toNat + (y : Int).toNat) % M64 : Nat)) else none) = _ at h
  split at h <;> cases h; rfl
theorem sub64_ : Is defs n env (.bin "-64" a b) (nat ((x + 18446744073709551615 * y) % 18446744073709551616)) := bin_ ha hb fun v h => by
  change (if (0 : Int) ≤ x ∧ (0 : Int) ≤ y then some (Val.int (((x : Int).toNat + (M64 - 1) * (y : Int).toNat) % M64 : Nat)) else none) = _ at h
  split at h <;> cases h; rfl
theorem mul64_ : Is defs n env (.bin "*%" a b) (nat (x * y % 18446744073709551616)) := bin_ ha hb fun v h => by
  change (if (0 : Int) ≤ x ∧ (0 : Int) ≤ y then some (Val.int (((x : Int).toNat * (y : Int).toNat % M64 : Nat) : Int)) else none) = _ at h
  split at h <;> cases h; rfl
theorem rotr64_ : Is defs n env (.bin ">>>" a b) (nat (rotr64 x y)) := bin_ ha hb fun v h => by
  simp only [nat, binop, beq_iff_eq, String.reduceEq, ↓reduceIte] at h
  by_cases hc : (0 : Int) ≤ x ∧ (x : Int) < M64 ∧ (0 : Int) ≤ y ∧ (y : Int) ≤ 64
  · rw [ite_eq_left hc] at h; cases h; rfl
  · rw [ite_eq_right hc] at h; cases h

theorem eq_ : Is defs n env (.bin "==" a b) (.bool (decide (x = y))) := bin_ ha hb fun v h => by cases h; exact congrArg Val.bool (by rw [Bool.eq_iff_iff]; simp [Int.natCast_inj])
theorem ne_ : Is defs n env (.bin "!=" a b) (.bool (decide (x ≠ y))) := bin_ ha hb fun v h => by cases h; exact congrArg Val.bool (by rw [Bool.eq_iff_iff]; simp [Int.natCast_inj])
theorem lt_ : Is defs n env (.bin "<" a b) (.bool (decide (x < y))) := bin_ ha hb fun v h => by cases h; exact congrArg Val.bool (by rw [Bool.eq_iff_iff]; simp)
theorem le_ : Is defs n env (.bin "<=" a b) (.bool (decide (x ≤ y))) := bin_ ha hb fun v h => by cases h; exact congrArg Val.bool (by rw [Bool.eq_iff_iff]; simp)
theorem gt_ : Is defs n env (.bin ">" a b) (.bool (decide (x > y))) := bin_ ha hb fun v h => by cases h; exact congrArg Val.bool (by rw [Bool.eq_iff_iff]; simp)
theorem ge_ : Is defs n env (.bin ">=" a b) (.bool (decide (x ≥ y))) := bin_ ha hb fun v h => by cases h; exact congrArg Val.bool (by rw [Bool.eq_iff_iff]; simp)
end

/-! ## `if` -/

theorem if_ {p : Prop} [Decidable p] (hc : Is defs n env c (.bool (decide p))) (ha : Is defs n env a w) (hb : Is defs n env b w') : Is defs n env (.ifx c a b) (if p then w else w') := .of fun k hk v hv => by
  rw [evalSpec] at hv
  split at hv
  · rename_i e; have e := hc.at hk e; have : decide p = true := by cases e' : decide p; rw [e'] at e; cases e; rfl
    rw [ite_eq_left (of_decide_eq_true this)]; exact ha.at hk hv
  · rename_i e; have e := hc.at hk e; have : decide p = false := by cases e' : decide p; rfl; rw [e'] at e; cases e
    rw [ite_eq_right (of_decide_eq_false this)]; exact hb.at hk hv
  · cases hv
/-- `v`: how a thing of Lean is a value. -/
theorem if_kind {α : Type} (v : α → Val) {p : Prop} [Decidable p] {s t : α} (hc : Is defs n env c (.bool (decide p))) (ha : Is defs n env a (v s)) (hb : Is defs n env b (v t)) : Is defs n env (.ifx c a b) (v (if p then s else t)) := by
  have := if_ hc ha hb; rwa [show v (if p then s else t) = if p then v s else v t by split <;> rfl]
/-- `&&` and `||`, as the reader writes them. -/
theorem both_ {p q : Prop} [Decidable p] [Decidable q] (hc : Is defs n env c (.bool (decide p))) (hd : Is defs n env d (.bool (decide q))) : Is defs n env (.ifx c d (.bin "==" (.num 0) (.num 1))) (.bool (decide (p ∧ q))) := by
  have := if_ hc hd (eq_ (x := 0) (y := 1) (num_ rfl) (num_ rfl))
  by_cases h : p <;> simpa [h] using this
theorem either_ {p q : Prop} [Decidable p] [Decidable q] (hc : Is defs n env c (.bool (decide p))) (hd : Is defs n env d (.bool (decide q))) : Is defs n env (.ifx c (.bin "==" (.num 0) (.num 0)) d) (.bool (decide (p ∨ q))) := by
  have := if_ hc (eq_ (x := 0) (y := 0) (num_ rfl) (num_ rfl)) hd
  by_cases h : p <;> simpa [h] using this
/-- The reader makes `(p && q) && r` of `p && q && r`. In Lean that is `p ∧ q ∧ r`. -/
theorem same_ {p q : Prop} [Decidable p] [Decidable q] (hp : Is defs n env e (.bool (decide p))) (h : p ↔ q) : Is defs n env e (.bool (decide q)) := by rwa [← decide_eq_decide.mpr h]
theorem and_right {p q r s : Prop} (h : q ∧ r ↔ s) : (p ∧ q) ∧ r ↔ p ∧ s := and_assoc.trans (and_congr_right fun _ => h)
theorem or_right {p q r s : Prop} (h : q ∨ r ↔ s) : (p ∨ q) ∨ r ↔ p ∨ s := or_assoc.trans (or_congr_right h)

/-! ## Lists -/

section
variable {α : Type} {l : List α} {o : α → Val}

theorem of_vals {k : List Val} (h : Val.list k = vals o l) : k = l.map o := by cases h; rfl

theorem index_ {d : α} (ha : Is defs n env a (vals o l)) (hb : Is defs n env b (nat x)) : Is defs n env (.index a b) (o (l.getD x d)) := .of fun k hk v hv => by
  rw [evalSpec] at hv
  split at hv <;> try cases hv
  rename_i e1 e2
  rw [of_vals (ha.at hk e1)] at hv; cases hb.at hk e2
  rw [ite_eq_left (Int.natCast_nonneg x), Int.toNat_natCast, List.getElem?_map] at hv
  rw [List.getD_eq_getElem?_getD]
  cases e : l[x]? with
  | none => rw [e] at hv; cases hv
  | some b => rw [e] at hv; cases hv; rfl
theorem slice_ (ha : Is defs n env a (vals o l)) (hb : Is defs n env b (nat x)) (hc : Is defs n env c (nat y)) : Is defs n env (.slice a b c) (vals o (l.extract x y)) := .of fun k hk v hv => by
  rw [evalSpec] at hv
  split at hv <;> try cases hv
  rename_i e1 e2 e3
  rw [of_vals (ha.at hk e1)] at hv; cases hb.at hk e2; cases hc.at hk e3
  split at hv <;> cases hv
  rename_i le
  rw [Int.toNat_natCast, show ((y : Int) - x).toNat = y - x by omega, ← List.map_drop, ← List.map_take]; rfl

/-- What a definition is used with. -/
theorem nil_ : Are defs n env .nil [] := fun k _ vs h => by cases h; rfl
theorem cons_ {ws : List Val} (ha : Is defs n env a w) (hb : Are defs n env b ws) : Are defs n env (.cons a b) (w :: ws) := fun k hk vs h => by
  rw [evalList] at h
  split at h <;> cases h
  rename_i e1 e2
  rw [ha.at hk e1, hb k hk _ e2]

theorem list_ (h : Are defs n env e (l.map o)) : Is defs n env (.list e) (vals o l) := .of fun k hk v hv => by
  rw [evalSpec] at hv
  cases e1 : evalList (evalSpec defs k env) e with
  | none => rw [e1] at hv; cases hv
  | some vs => rw [e1] at hv; cases hv; rw [h k hk vs e1]; rfl

theorem puts_ : ∀ (ps : List (Nat × α)) {l : List α} {k : List Val}, putAll (l.map o) (ps.flatMap fun p => [nat p.1, o p.2]) = some k → k = (ps.foldl (fun l p => l.set p.1 p.2) l).map o
  | [], l, k, h => by cases h; rfl
  | (i, x) :: ps, l, k, h => by
    change (if (0 : Int) ≤ i ∧ (i : Int).toNat < (l.map o).length then putAll ((l.map o).set (i : Int).toNat (o x)) (ps.flatMap fun p => [nat p.1, o p.2]) else none) = some k at h
    split at h <;> try cases h
    rw [Int.toNat_natCast, ← List.map_set] at h
    rw [puts_ ps h]; rfl
theorem with_ {ps : List (Nat × α)} (ha : Is defs n env a (vals o l)) (hb : Are defs n env b (ps.flatMap fun p => [nat p.1, o p.2])) : Is defs n env (.withx a b) (vals o (ps.foldl (fun l p => l.set p.1 p.2) l)) := .of fun k hk v hv => by
  rw [evalSpec] at hv
  split at hv <;> try cases hv
  rename_i e1 e2
  rw [of_vals (ha.at hk e1), hb k hk _ e2] at hv
  cases e : putAll (l.map o) (ps.flatMap fun p => [nat p.1, o p.2]) with
  | none => rw [e] at hv; cases hv
  | some k => rw [e] at hv; cases hv; rw [puts_ ps e]; rfl

theorem values_ {ev : Int → Option Val} {f : Nat → α} (h : ∀ (i : Nat) v, ev i = some v → v = o (f i)) : ∀ (count lo : Nat) {vs : List Val}, evalEach ev count lo = some vs → vs = ((List.range count).map fun i => f (lo + i)).map o
  | 0, _, _, e => by cases e; rfl
  | count + 1, lo, vs, e => by
    rw [evalEach] at e
    split at e <;> cases e
    rename_i v vs e1 e2
    rw [h lo v e1, values_ h count (lo + 1) e2, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    exact List.map_congr_left fun i _ => by simp only [Function.comp]; rw [show lo + 1 + i = lo + i.succ by omega]
theorem each_ {s : String} {f : Nat → α} (h : ∀ i, Is defs n ((s, nat i) :: env) e (o (f i))) (ha : Is defs n env a (nat x)) (hb : Is defs n env b (nat y)) : Is defs n env (.each e s a b) (vals o ((List.range (y - x)).map fun i => f (x + i))) := .of fun k hk v hv => by
  rw [evalSpec] at hv
  split at hv <;> try cases hv
  rename_i e1 e2
  cases ha.at hk e1; cases hb.at hk e2
  cases e3 : evalEach (fun i => evalSpec defs k ((s, .int i) :: env) e) ((y : Int) - x).toNat x with
  | none => rw [e3] at hv; cases hv
  | some vs =>
    rw [e3] at hv; cases hv
    rw [show ((y : Int) - x).toNat = y - x by omega] at e3
    rw [values_ (fun i v hv => (h i).at hk hv) _ _ e3]; rfl
/-- From 0 up. -/
theorem each_0 {s : String} {f : Nat → α} (h : ∀ i, Is defs n ((s, nat i) :: env) e (o (f i))) (ha : Is defs n env a (nat 0)) (hb : Is defs n env b (nat y)) : Is defs n env (.each e s a b) (vals o ((List.range y).map f)) := by
  have := each_ h ha hb; simpa only [Nat.sub_zero, Nat.zero_add] using this
end

/-! ## Names and calls -/

theorem let_ {s : String} (he : Is defs n env e w) (hr : Is defs n ((s, w) :: env) d w') : Is defs n env (.letx s e d) w' := .of fun k hk v hv => by
  rw [evalSpec] at hv
  split at hv <;> try cases hv
  rename_i e1
  rw [he.at hk e1] at hv; exact hr.at hk hv
theorem len_ {α : Type} {l : List α} {o : α → Val} (ha : Is defs n env a (vals o l)) : Is defs n env (.call "len" (.cons a .nil)) (nat l.length) := .of fun k hk v hv => by
  rw [evalSpec] at hv
  split at hv
  · cases hv
  rename_i vs e1
  rw [cons_ ha nil_ k hk vs e1] at hv
  cases hv; rw [List.length_map]; rfl
theorem bytesLE_ : ∀ w x, bytesLE w x = (leBytes w x).map nat
  | 0, _ => rfl
  | w + 1, x => by rw [bytesLE, leBytes, List.map_cons, bytesLE_ w]; rfl
theorem ofIntsLE_ (w : Nat) : ∀ (l : List Nat) {vs : List Val}, ofIntsLE w (l.map nat) = some vs → vs = (l.flatMap (leBytes w)).map nat
  | [], _, h => by cases h; rfl
  | x :: l, vs, h => by
    change (if (0 : Int) ≤ x ∧ (x : Int).toNat < 256 ^ w then (ofIntsLE w (l.map nat)).map (bytesLE w (x : Int).toNat ++ ·) else none) = some vs at h
    split at h <;> try cases h
    cases e : ofIntsLE w (l.map nat) with
    | none => rw [e] at h; cases h
    | some k => rw [e] at h; cases h; rw [ofIntsLE_ w l e, Int.toNat_natCast, bytesLE_]; exact List.map_append.symm
theorem toWords_ (l : List Nat) : ∀ {vs : List Val}, toWords (l.map nat) = some vs → vs = (wordsOf l).map nat := by
  induction l using wordsOf.induct with
  | case1 a b c d rest ih =>
    intro vs h
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, nat, nat, nat, nat, toWords] at h
    split at h <;> try cases h
    cases e : toWords (rest.map nat) with
    | none => rw [e] at h; cases h
    | some k => rw [e, Option.map_some, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast] at h; rw [← Option.some.inj h, ih e, wordsOf, List.map_cons]; rfl
  | case2 l short =>
    intro vs h
    cases l with
    | nil => cases h; rfl
    | cons a l => cases l with
      | nil => cases h
      | cons b l => cases l with
        | nil => cases h
        | cons c l => cases l with
          | nil => cases h
          | cons d l => exact absurd rfl (short a b c d l)
theorem leBytes_4 (w : Nat) : leBytes 4 w = [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216 % 256] := by
  simp only [leBytes, Nat.div_div_eq_div_mul]
/-- One of the language's own names, but `len`. -/
theorem own_ {f : String} {us : List Val} (h1 : (f == "len") = false) (h2 : own.contains f = true) (ha : Are defs n env a us) (h : ∀ v, builtin f us = some v → v = w) : Is defs n env (.call f a) w := .of fun k hk v hv => by
  rw [evalSpec] at hv
  split at hv
  · cases hv
  rename_i vs e1
  rw [ite_eq_right (by rw [h1]; exact Bool.false_ne_true), ite_eq_left h2, ha k hk vs e1] at hv
  exact h v hv

section
variable (ha : Is defs n env a (nat x)) {l : List Nat} (hl : Is defs n env a (vals nat l))
include ha in theorem word_ : Is defs n env (.call "word" (.cons a .nil)) (nat (x % 4294967296)) := own_ rfl rfl (cons_ ha nil_) fun v h => by
  change (if (0 : Int) ≤ x then some (Val.int ((x : Int).toNat % W32 : Nat)) else none) = some v at h
  split at h <;> cases h; rfl
include ha in theorem counter_ : Is defs n env (.call "counter" (.cons a .nil)) (nat (x % 18446744073709551616)) := own_ rfl rfl (cons_ ha nil_) fun v h => by
  change (if (0 : Int) ≤ x then some (Val.int ((x : Int).toNat % M64 : Nat)) else none) = some v at h
  split at h <;> cases h; rfl
include ha in theorem lo_ : Is defs n env (.call "lo" (.cons a .nil)) (nat (x % 4294967296)) := own_ rfl rfl (cons_ ha nil_) fun v h => by
  change (if (0 : Int) ≤ x then some (Val.int ((x : Int).toNat % W32 : Nat)) else none) = some v at h
  split at h <;> cases h; rfl
include ha in theorem hi_ : Is defs n env (.call "hi" (.cons a .nil)) (nat ((x / 4294967296) % 4294967296)) := own_ rfl rfl (cons_ ha nil_) fun v h => by
  change (if (0 : Int) ≤ x then some (Val.int (((x : Int).toNat / W32) % W32 : Nat)) else none) = some v at h
  split at h <;> cases h; rfl
include hl in theorem words_ : Is defs n env (.call "words" (.cons a .nil)) (vals nat (wordsOf l)) := own_ rfl rfl (cons_ hl nil_) fun v h => by
  change (toWords (l.map nat)).map .list = some v at h
  cases e : toWords (l.map nat) with
  | none => rw [e] at h; cases h
  | some k => rw [e] at h; cases h; rw [toWords_ l e]; rfl
include hl in theorem bytes_of_ : Is defs n env (.call "bytes_of" (.cons a .nil)) (vals nat (bytesOf l)) := own_ rfl rfl (cons_ hl nil_) fun v h => by
  change (ofIntsLE 4 (l.map nat)).map .list = some v at h
  cases e : ofIntsLE 4 (l.map nat) with
  | none => rw [e] at h; cases h
  | some k =>
    rw [e] at h; cases h
    rw [ofIntsLE_ 4 l e]
    show Val.list ((l.flatMap (leBytes 4)).map nat) = Val.list ((bytesOf l).map nat)
    rw [bytesOf, show (leBytes 4) = (fun w => [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216 % 256]) from funext leBytes_4]
end
theorem le_bytes_ {w : Nat} {l : List Nat} (hc : Is defs n env c (nat w)) (ha : Is defs n env a (vals nat l)) : Is defs n env (.call "le_bytes" (.cons c (.cons a .nil))) (vals nat (l.flatMap (leBytes w))) := own_ rfl rfl (cons_ hc (cons_ ha nil_)) fun v h => by
  change (if ("le_bytes" == "le_bytes" && ((w : Int) == 1 || (w : Int) == 2 || (w : Int) == 4 || (w : Int) == 8)) = true then (ofIntsLE (w : Int).toNat (l.map nat)).map Val.list else none) = some v at h
  split at h <;> try cases h
  rw [Int.toNat_natCast] at h
  cases e : ofIntsLE w (l.map nat) with
  | none => rw [e] at h; cases h
  | some k => rw [e] at h; cases h; rw [ofIntsLE_ w l e]; rfl

/-- The number that the `w` numbers of `l` from place `o` on make, the lowest first. -/
def readLE (l : List Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | w + 1, o => l.getD o 0 + 256 * readLE l w (o + 1)
theorem readLE_2 (l : List Nat) (o : Nat) : readLE l 2 o = l.getD o 0 + 256 * l.getD (o + 1) 0 := rfl
theorem readLE_4 (l : List Nat) (o : Nat) : readLE l 4 o = readLE l 2 o + 65536 * readLE l 2 (o + 2) := by simp only [readLE, Nat.add_assoc, Nat.reduceAdd]; omega
theorem readLE_8 (l : List Nat) (o : Nat) : readLE l 8 o = readLE l 4 o + 4294967296 * readLE l 4 (o + 4) := by simp only [readLE, Nat.add_assoc, Nat.reduceAdd]; omega
theorem digits_ {l : List Nat} : ∀ {w o : Nat} {v : Int}, digits (l.map nat) w o = some v → v = readLE l w o
  | 0, _, _, h => by cases h; rfl
  | w + 1, o, v, h => by
    simp only [digits, List.getElem?_map] at h
    cases e : l[o]? with
    | none => rw [e] at h; cases h
    | some x =>
      cases m : digits (l.map nat) w (o + 1) with
      | none => rw [e, m] at h; cases h
      | some y =>
        rw [e, m] at h; cases h
        rw [digits_ m, readLE, List.getD_eq_getElem?_getD, e]
        rfl
/-! A proof opens it by the three theorems above. (Left to itself, `whnf` goes through it again and again: it did not end on the word of a table.) -/
attribute [irreducible] readLE
theorem view_ {f : String} {l : List Nat} (ha : Is defs n env a (vals nat l)) (hb : Is defs n env b (nat x)) (len : (f == "len") = false) (ho : own.contains f = true) :
    Is defs n env (.call f (.cons a (.cons b .nil))) (nat (readLE l (viewWidth f) x)) := own_ len ho (cons_ ha (cons_ hb nil_)) fun v h => by
  change (if viewWidth f = 0 ∨ (x : Int) < 0 then none else (digits (l.map nat) (viewWidth f) (x : Int).toNat).map .int) = some v at h
  split at h
  · cases h
  · rw [Int.toNat_natCast] at h
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [digits_ e]; rfl
section
variable {l : List Nat} (ha : Is defs n env a (vals nat l)) (hb : Is defs n env b (nat x))
include ha hb
theorem u16_ : Is defs n env (.call ".u16" (.cons a (.cons b .nil))) (nat (readLE l 2 x)) := view_ ha hb rfl rfl
theorem u32_ : Is defs n env (.call ".u32" (.cons a (.cons b .nil))) (nat (readLE l 4 x)) := view_ ha hb rfl rfl
theorem u64_ : Is defs n env (.call ".u64" (.cons a (.cons b .nil))) (nat (readLE l 8 x)) := view_ ha hb rfl rfl
end

/-! ## Uses of definitions -/

theorem call_ {f : String} {g : Def} {ws : List Val} (hf : native f = false) (found : findDef defs f = some g) (ha : Are defs n env a ws) (hb : ∀ m, m < n → Is defs m (g.params.zip ws) g.body w) : Is defs n env (.call f a) w := .of fun k hk v hv => by
  unfold native at hf; rw [Bool.or_eq_false_iff] at hf
  rw [evalSpec] at hv
  split at hv
  · cases hv
  rename_i vs e1
  rw [ite_eq_right (by rw [hf.1]; exact Bool.false_ne_true), ite_eq_right (by rw [hf.2]; exact Bool.false_ne_true), found, ha k hk vs e1] at hv
  dsimp only at hv
  split at hv <;> try cases hv
  exact hb k hk k (Nat.le_refl k) v hv

/-! ## Definitions, which may use one another -/

/-- A definition is found by its name, if no two have the same. -/
theorem find_nth : ∀ {l : List Ode.Def} (_ : (l.map Ode.Def.name).Nodup) (i : Nat) {d : Ode.Def} (_ : l[i]? = some d), Ode.findDef l d.name = some d
  | [], _, _, _, h => by simp at h
  | a :: l, nd, i, d, h => by
    rw [List.map_cons, List.nodup_cons] at nd
    unfold Ode.findDef
    cases i with
    | zero => simp at h; subst h; simp [List.find?]
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      have ne : (a.name == d.name) = false := by simpa using fun (c : a.name = d.name) => nd.1 (c ▸ List.mem_map.mpr ⟨d, List.mem_of_getElem? h, rfl⟩)
      rw [List.find?_cons, ne]; exact find_nth nd.2 i h

/-- The letters of a name as one number: comparing two of those is one step for the kernel. -/
def letters (s : String) : Nat := s.toByteArray.data.toList.foldl (fun n b => n * 256 + b.toNat) 0
theorem distinct_of {l : List Def} (h : (l.map fun d => letters d.name).Nodup) : (l.map Def.name).Nodup :=
  List.pairwise_map.mpr ((List.pairwise_map.mp h).imp fun ne e => ne (congrArg letters e))

/-- What was shown for every number of steps is so of a value. -/
theorem Is.of_value (h : ∀ n, Is defs n env e w) {v : Val} (hv : Value defs env e v) : v = w := by
  obtain ⟨k, hv⟩ := hv; exact h k k (Nat.le_refl k) v hv

end InLean
