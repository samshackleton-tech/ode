import SoundSpec

/-! A single expression in the name s. Substituting a computation
with a known value has exactly the effect of binding s to that value.
The computation can use names and definitions of its own. -/
namespace StateTerm
open Ode

def unary : SExpr → Bool
  | .num k => decide (0 ≤ k)
  | .name x => x == "s"
  | .bin op a b => ["+", "-", "*", "/", "%"].contains op && unary a && unary b
  | _ => false

/-- In a unary expression every name is s. Replace all those leaves. -/
def fill (t z : SExpr) : SExpr :=
  match t with
  | .name _ => z
  | .bin op a b => .bin op (fill a z) (fill b z)
  | _ => t

variable {d d' : List Def} {env env' : List (String × Val)}
variable {t z z' : SExpr} {v : Val}

theorem binary {op : String} {a b : SExpr} :
    Value d env (.bin op a b) v ↔
      ∃ x y, Value d env a x ∧ Value d env b y ∧ binop op x y = some v := by
  refine ⟨?_,fun ⟨_,_,l,r,e⟩ => Value.bin l r e⟩
  rintro ⟨_|k,h⟩
  · contradiction
  · simp only [evalSpec] at h
    cases l : evalSpec d k env a <;> cases r : evalSpec d k env b <;> simp [l,r] at h
    exact ⟨_,_,⟨k,l⟩,⟨k,r⟩,h⟩

theorem self (ok : unary t) : fill t (.name "s") = t := by
  induction t <;> simp_all [unary,fill]

/-- Replacing the input by one that gives at least the same results
preserves every actual result, even with several occurrences. -/
theorem lift (ok : unary t)
    (change : ∀ w, Value d env z w → Value d' env' z' w) :
    Value d env (fill t z) v → Value d' env' (fill t z') v := by
  induction t generalizing v with
  | name => exact change v
  | num k =>
    have a := of_decide_eq_true (show decide (0 ≤ k) = true from ok)
    intro h
    rw [Value.unique h (Value.num a)]
    exact Value.num a
  | bin op a b left right =>
    simp only [unary,Bool.and_eq_true] at ok
    simp only [fill,binary]
    exact fun ⟨x,y,l,r,h⟩ => ⟨x,y,left ok.1.2 l,right ok.2 r,h⟩
  | _ => contradiction

theorem replace (ok : unary t) (has : Value d env z v) (w : Val) :
    Value d env (fill t z) w ↔ Value d [("s",v)] t w := by
  have var : Value d [("s",v)] (.name "s") v := Value.name rfl
  calc
    _ ↔ Value d [("s",v)] (fill t (.name "s")) w := by
      refine ⟨lift ok ?_,lift ok ?_⟩
      · intro _ u; rwa [Value.unique u has]
      · intro _ u; rwa [Value.unique u var]
    _ ↔ _ := by rw [self ok]

/-- A constant may ignore a missing input. But if the expression
already has no result at one value of s, a missing input cannot help. -/
theorem missing (ok : unary t) (absent : ∀ w, ¬ Value d env z w)
    (noneAt : ∀ w, ¬ Value d [("s",v)] t w) : ∀ w, ¬ Value d env (fill t z) w := by
  intro w h
  apply noneAt w
  rw [← self ok]
  exact lift ok (fun u e => False.elim (absent u e)) h

/-! Tabulation. For a table with n entries, the ith indicator is
one at i and zero at every other input in range. -/
variable {n : Nat}

private def quotient (n k : Nat) := SExpr.bin "/" (.bin "+" (.name "s") (.num k)) (.num n)

private def indicator (i : Fin n) :=
  SExpr.bin "-" (quotient n (n - i.val)) (quotient n (n - 1 - i.val))

private def arg (s : Fin n) := [("s",Val.int s.val)]

private theorem divided (s : Fin n) (k : Nat) :
    Value d (arg s) (quotient n k) (.int ((s.val + k) / n : Nat)) := by
  have h : Value d (arg s) (.name "s") (.int s.val) := Value.name rfl
  have a : Value d (arg s) (.bin "+" (.name "s") (.num k)) (.int (s.val + k)) :=
    Value.bin h (Value.num (Int.natCast_nonneg k)) rfl
  have pos : 0 < n := Nat.zero_lt_of_lt s.isLt
  apply Value.bin a (Value.num (Int.natCast_nonneg n))
  simp [binop,Int.natCast_ediv,pos]

private theorem one (s i : Fin n) :
    Value d (arg s) (indicator i) (.int (if s = i then 1 else 0)) := by
  have h (k : Nat) (le : k ≤ n) :
      (s.val + k) / n = if s.val + k < n then 0 else 1 := by
    split
    · exact Nat.div_eq_of_lt ‹_›
    · apply Nat.div_eq_of_lt_le <;> omega
  apply Value.bin (divided s (n - i.val)) (divided s (n - 1 - i.val))
  rw [h _ (by omega),h _ (by omega)]
  simp [binop,Fin.ext_iff]
  split <;> split <;> split <;> omega

private def terms (c : Fin n → Nat) : List (Fin n) → SExpr
  | [] => .num 0
  | i :: is => .bin "+" (.bin "*" (.num (c i)) (indicator i)) (terms c is)

private theorem member (c : Fin n → Nat) (s : Fin n) {is : List (Fin n)} (nd : is.Nodup) :
    Value d (arg s) (terms c is) (.int (if s ∈ is then (c s : Int) else 0)) := by
  induction is with
  | nil =>
    simp only [terms,List.not_mem_nil,ite_false]
    exact Value.num (n := 0) (by decide)
  | cons i is ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have product := Value.bin (Value.num (Int.natCast_nonneg (c i))) (one (d := d) s i)
      (op := "*") (z := .int (c i * (if s = i then 1 else 0))) rfl
    rw [terms]
    apply Value.bin product (ih rest)
    by_cases eq : s = i
    · subst i; simp [binop,fresh]
    · simp [binop,eq]

private def code : Option Nat → Nat
  | none => 0
  | some k => k + 1

/-- Encode an arbitrary partial table by ordinary arithmetic. A zero
sum asks for 0 − 1, which has no value in this language. -/
def table (f : Fin n → Option Nat) :=
  SExpr.bin "-" (terms (fun i => code (f i)) (List.finRange n)) (.num 1)

theorem form (f : Fin n → Option Nat) : unary (table f) := by
  have ok (is : List (Fin n)) : unary (terms (fun i => code (f i)) is) := by
    induction is with
    | nil => simp [terms,unary]
    | cons i is ih => simp [terms,indicator,quotient,unary,ih]
  simp [table,unary,ok]

/-- Every result is accounted for, not just every defined entry. -/
theorem exactly (f : Fin n → Option Nat) (s : Fin n) :
    Value d [("s", .int s.val)] (table f) v ↔ ∃ k, f s = some k ∧ v = .int k := by
  have sum := member (d := d) (fun i => code (f i)) s (List.nodup_finRange n)
  rw [ite_eq_left (List.mem_finRange s)] at sum
  have unit : Value d (arg s) (.num 1) (.int 1) := Value.num (by decide)
  constructor
  · intro h
    obtain ⟨x,y,a,b,e⟩ := binary.mp h
    rw [Value.unique a sum,Value.unique b unit] at e
    cases p : f s with
    | none => simp [binop,code,p] at e
    | some k => simp [binop,code,p] at e ⊢; exact e.2.symm
  · rintro ⟨k,e,rfl⟩
    apply Value.bin sum unit
    simp [binop,e,code]; omega

end StateTerm

#print axioms StateTerm.binary
#print axioms StateTerm.self
#print axioms StateTerm.lift
#print axioms StateTerm.replace
#print axioms StateTerm.missing
#print axioms StateTerm.form
#print axioms StateTerm.exactly
