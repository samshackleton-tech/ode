import Definitions
import Contract
/-!
# What the text of a definition says

To `odeverify`, a definition in a contract's text means what `evalSpec` finds: a value, or none (a difference below zero, a place outside a list). Here is, for each kind of expression, what the value can only be, as a term of Lean. `FromText.lean` puts
these together along a text.
-/

namespace OdeVerify.Text

open Ode

def nat (k : Nat) : Val := .int k

/-- With at most n steps nested, `e` has the value `w` or none. -/
def Is (defs : List Def) (n : Nat) (env : List (String × Val)) (e : SExpr) (w : Val) : Prop := ∀ k, k ≤ n → ∀ v, evalSpec defs k env e = some v → v = w
/-- The same of a list of expressions, one step further in. -/
def Are (defs : List Def) (n : Nat) (env : List (String × Val)) (e : SExpr) (ws : List Val) : Prop := ∀ k, k < n → ∀ vs, evalList (evalSpec defs k env) e = some vs → vs = ws

variable {defs : List Def} {n : Nat} {env : List (String × Val)} {a b c d e : SExpr} {w w' : Val} {x y z : Nat} {l : List Nat}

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

theorem bin_ {op : String} (ha : Is defs n env a (nat x)) (hb : Is defs n env b (nat y)) (h : ∀ v, binop op (nat x) (nat y) = some v → v = w) : Is defs n env (.bin op a b) w := .of fun k hk v hv => by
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
theorem if_nat {p : Prop} [Decidable p] (hc : Is defs n env c (.bool (decide p))) (ha : Is defs n env a (nat x)) (hb : Is defs n env b (nat y)) : Is defs n env (.ifx c a b) (nat (if p then x else y)) := by
  have := if_ hc ha hb; rwa [show nat (if p then x else y) = if p then nat x else nat y by split <;> rfl]
theorem if_list {p : Prop} [Decidable p] {l' : List Nat} (hc : Is defs n env c (.bool (decide p))) (ha : Is defs n env a (.bytes l)) (hb : Is defs n env b (.bytes l')) : Is defs n env (.ifx c a b) (.bytes (if p then l else l')) := by
  have := if_ hc ha hb; rwa [show Val.bytes (if p then l else l') = if p then .bytes l else .bytes l' by split <;> rfl]
/-- `&&` and `||`, as the reader writes them. -/
theorem both_ {p q : Prop} [Decidable p] [Decidable q] (hc : Is defs n env c (.bool (decide p))) (hd : Is defs n env d (.bool (decide q))) : Is defs n env (.ifx c d (.bin "==" (.num 0) (.num 1))) (.bool (decide (p ∧ q))) := by
  have := if_ hc hd (eq_ (x := 0) (y := 1) (num_ rfl) (num_ rfl))
  by_cases h : p <;> simpa [h] using this
theorem either_ {p q : Prop} [Decidable p] [Decidable q] (hc : Is defs n env c (.bool (decide p))) (hd : Is defs n env d (.bool (decide q))) : Is defs n env (.ifx c (.bin "==" (.num 0) (.num 0)) d) (.bool (decide (p ∨ q))) := by
  have := if_ hc (eq_ (x := 0) (y := 0) (num_ rfl) (num_ rfl)) hd
  by_cases h : p <;> simpa [h] using this

/-! ## Lists -/

theorem of_bytes {k : List Val} (h : Val.list k = .bytes l) : k = l.map nat := by cases h; rfl

theorem index_ (ha : Is defs n env a (.bytes l)) (hb : Is defs n env b (nat x)) : Is defs n env (.index a b) (nat (odeGet l x)) := .of fun k hk v hv => by
  rw [evalSpec] at hv
  split at hv <;> try cases hv
  rename_i e1 e2
  rw [of_bytes (ha.at hk e1)] at hv; cases hb.at hk e2
  rw [ite_eq_left (Int.natCast_nonneg x), Int.toNat_natCast, List.getElem?_map] at hv
  unfold odeGet; rw [List.getD_eq_getElem?_getD]
  cases e : l[x]? with
  | none => rw [e] at hv; cases hv
  | some b => rw [e] at hv; cases hv; rfl
theorem slice_ (ha : Is defs n env a (.bytes l)) (hb : Is defs n env b (nat x)) (hc : Is defs n env c (nat y)) : Is defs n env (.slice a b c) (.bytes (odeSlice l x y)) := .of fun k hk v hv => by
  rw [evalSpec] at hv
  split at hv <;> try cases hv
  rename_i e1 e2 e3
  rw [of_bytes (ha.at hk e1)] at hv; cases hb.at hk e2; cases hc.at hk e3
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

theorem puts_ : ∀ (ps : List (Nat × Nat)) {l : List Nat} {k : List Val}, putAll (l.map nat) (ps.flatMap fun p => [nat p.1, nat p.2]) = some k → k = (odePuts l ps).map nat
  | [], l, k, h => by cases h; rfl
  | (i, x) :: ps, l, k, h => by
    change (if (0 : Int) ≤ i ∧ (i : Int).toNat < (l.map nat).length then putAll ((l.map nat).set (i : Int).toNat (nat x)) (ps.flatMap fun p => [nat p.1, nat p.2]) else none) = some k at h
    split at h <;> try cases h
    rename_i c
    rw [Int.toNat_natCast, List.length_map] at c
    rw [Int.toNat_natCast, ← List.map_set] at h
    rw [puts_ ps h]
    show _ = (ps.foldl _ (if i < l.length then l.set i x else l)).map nat
    rw [ite_eq_left c.2]; rfl
theorem with_ {ps : List (Nat × Nat)} (ha : Is defs n env a (.bytes l)) (hb : Are defs n env b (ps.flatMap fun p => [nat p.1, nat p.2])) : Is defs n env (.withx a b) (.bytes (odePuts l ps)) := .of fun k hk v hv => by
  rw [evalSpec] at hv
  split at hv <;> try cases hv
  rename_i e1 e2
  rw [of_bytes (ha.at hk e1), hb k hk _ e2] at hv
  cases e : putAll (l.map nat) (ps.flatMap fun p => [nat p.1, nat p.2]) with
  | none => rw [e] at hv; cases hv
  | some k => rw [e] at hv; cases hv; rw [puts_ ps e]; rfl

theorem values_ {ev : Int → Option Val} {f : Nat → Nat} (h : ∀ (i : Nat) v, ev i = some v → v = nat (f i)) : ∀ (count lo : Nat) {vs : List Val}, evalEach ev count lo = some vs → vs = (((List.range count).map (· + lo)).map f).map nat
  | 0, _, _, e => by cases e; rfl
  | count + 1, lo, vs, e => by
    rw [evalEach] at e
    split at e <;> cases e
    rename_i v vs e1 e2
    rw [h lo v e1, values_ h count (lo + 1) e2, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.zero_add]
    congr 1
    exact List.map_congr_left fun i _ => by simp only [Function.comp]; rw [show i + (lo + 1) = i.succ + lo by omega]
theorem each_ {s : String} {f : Nat → Nat} (h : ∀ i, Is defs n ((s, nat i) :: env) e (nat (f i))) (ha : Is defs n env a (nat x)) (hb : Is defs n env b (nat y)) : Is defs n env (.each e s a b) (.bytes ((odeRange x y).map f)) := .of fun k hk v hv => by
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

/-! ## Names and calls -/

theorem let_ {s : String} (he : Is defs n env e w) (hr : Is defs n ((s, w) :: env) d w') : Is defs n env (.letx s e d) w' := .of fun k hk v hv => by
  rw [evalSpec] at hv
  split at hv <;> try cases hv
  rename_i e1
  rw [he.at hk e1] at hv; exact hr.at hk hv
theorem len_ (ha : Is defs n env a (.bytes l)) : Is defs n env (.call "len" (.cons a .nil)) (nat l.length) := .of fun k hk v hv => by
  rw [evalSpec] at hv
  split at hv
  · cases hv
  rename_i vs e1
  rw [cons_ ha nil_ k hk vs e1] at hv
  cases hv; rw [List.length_map]; rfl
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

/-- Each holds for n, if all of them hold for less. -/
theorem all_of {l : List (Nat → Prop)} (h : ∀ s ∈ l, ∀ n, (∀ s ∈ l, ∀ m, m < n → s m) → s n) : ∀ n, ∀ s ∈ l, s n := fun n => by
  induction n using Nat.strongRecOn with
  | _ n ih => exact fun s hs => h s hs n fun s hs m hm => ih m hm s hs

end OdeVerify.Text
