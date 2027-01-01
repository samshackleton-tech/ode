import Simulate
/-!
# The contract, as `accord-verify-lean` reads it

`fn_contract` records a contract as a table of numbers, and `Keeps` is about that. `asContract` is the same contract as `readFunction` of
`proof-core/FnRead.lean` gives it. At the function's entry `accord-verify-lean`'s conditions give those of `Keeps`, and at its return the other way round.
-/

namespace OdeVerify

open Ode (State Program Contract Def SExpr Val Value)

/-- What the parameters are called in a contract. -/
def called (k : Nat) : String := "a" ++ toString k

/-- Range assertions for one parameter in `asContract`. -/
def paramAsks (t : List Nat) (k : Nat) : List SExpr :=
  if words.at t (12 + 4 * k + 1) == 0 then []
  else
    let x := SExpr.name (called k)
    let lo := words.at t (12 + 4 * k + 2) % 1099511627776
    let hi := words.at t (12 + 4 * k + 3) % 1099511627776 + 1
    (if lo > 0 then [.bin ">=" x (.num lo)] else []) ++ [.bin "<" x (.num hi)]

/-- The contract that is recorded in the table t; `e` is what the result is said to be. -/
def asContract (arm : Bool) (t : List Nat) (e : SExpr) : Contract :=
  let ks := List.range (words.at t 6)
  { args := ks.map fun k => (called k, .number)
    returns := some e
    retRange := if words.at t 9 = 0 then {} else ⟨words.at t 10, some (words.at t 11 + 1)⟩
    stack := stack1 t - 1
    asks := ks.flatMap (paramAsks t)
    hidden := (ks.filter fun k => words.at t (12 + 4 * k) == 0).map called
    arm64 := arm }

/-- The table is that of a contract: at most four parameters, of which alone it says something; and what is returned is in the range that the result's type has. -/
structure Plain (t : List Nat) : Prop where
  few : words.at t 6 ≤ 4
  none : ∀ k, words.at t 6 ≤ k → k < 4 → words.at t (12 + 4 * k) = 0 ∧ words.at t (12 + 4 * k + 1) = 0
  which : words.at t 3 ≠ 0 → words.at t 4 % 4 < words.at t 6
  number : words.at t 9 ≠ 0 → words.at t 3 = 0 → words.at t 10 ≤ words.at t 4 % 1099511627776 ∧ words.at t 4 % 1099511627776 ≤ words.at t 11
  param : words.at t 9 ≠ 0 → words.at t 3 ≠ 0 → words.at t (12 + 4 * (words.at t 4 % 4) + 1) ≠ 0 ∧ words.at t 10 ≤ words.at t (12 + 4 * (words.at t 4 % 4) + 2) % 1099511627776 ∧
    words.at t (12 + 4 * (words.at t 4 % 4) + 3) % 1099511627776 ≤ words.at t 11
  stack : 0 < stack1 t

/-- The machine's number. -/
def machine (arm : Bool) : Nat := if arm then 183 else 62

/-- The general registers, the slots of N bytes of stack, as the state of the machine of `Meaning.lean`. -/
def view (arm : Bool) (N top sp : Nat) (fl : Option (Nat × Nat)) (old : M) (s : State) : M where
  g r := if num arm r = 4 then old.g r else s.reg (num arm r)
  sp := sp
  sl i := if i < 32 ∧ 8 * (32 - i) ≤ N then Ode.load s.mem (top - 8 * (32 - i)) 8 else old.sl i
  fl := fl

section
variable {arm : Bool} {t : List Nat} {e : SExpr} {s : State}

theorem param_num {k : Nat} (h : k < 4) : num arm (param (machine arm) k) = (if arm then Ode.argRegsArm else Ode.argRegsX86).getD k 0 := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  cases arm <;> rcases this with rfl | rfl | rfl | rfl <;> decide

theorem param_free {k : Nat} (h : k < 4) : num arm (param (machine arm) k) ≠ 4 := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  cases arm <;> rcases this with rfl | rfl | rfl | rfl <;> decide

theorem called_inj {j k : Nat} (hj : j < 4) (hk : k < 4) (h : called j = called k) : j = k := by
  have a : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  have b : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases a with rfl | rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl | rfl <;> first | rfl | (exact absurd h (by decide))

/-- The register of a parameter. -/
theorem regOf_called (T : Plain t) {k : Nat} (h : k < words.at t 6) : (asContract arm t e).regOf (called k) = some (num arm (param (machine arm) k)) := by
  have few := T.few
  rw [param_num (by omega)]
  have a : words.at t 6 = 1 ∨ words.at t 6 = 2 ∨ words.at t 6 = 3 ∨ words.at t 6 = 4 := by omega
  have b : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  show Ode.regOfIn (called k) ((List.range (words.at t 6)).map fun k => (called k, .number)) (if arm then Ode.argRegsArm else Ode.argRegsX86) = _
  cases arm <;> rcases a with a | a | a | a <;> rw [a] at h ⊢ <;> rcases b with rfl | rfl | rfl | rfl <;> first | omega | decide

/-- The names in a list that `asContract` makes. -/
theorem of_params {α : Type} {f : Nat → Bool} {g : Nat → α} {y : α} (h : y ∈ ((List.range (words.at t 6)).filter f).map g) : ∃ k, k < words.at t 6 ∧ f k = true ∧ g k = y := by
  obtain ⟨k, h1, h2⟩ := List.mem_map.mp h
  obtain ⟨h3, h4⟩ := List.mem_filter.mp h1
  exact ⟨k, List.mem_range.mp h3, h4, h2⟩
theorem to_params {α : Type} {f : Nat → Bool} (g : Nat → α) {k : Nat} (h : k < words.at t 6) (hf : f k = true) : g k ∈ ((List.range (words.at t 6)).filter f).map g :=
  List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr h, hf⟩, rfl⟩

/-- A contract of numbers alone: there is no memory in it. -/
theorem no_runs (T : Plain t) : (asContract arm t e).regions = [] ∧ (asContract arm t e).outs = [] ∧ (asContract arm t e).inouts = [] := by
  have few := T.few
  have a : words.at t 6 = 0 ∨ words.at t 6 = 1 ∨ words.at t 6 = 2 ∨ words.at t 6 = 3 ∨ words.at t 6 = 4 := by omega
  have none : (asContract arm t e).runs = [] := by
    show Ode.runsIn _ ((List.range (words.at t 6)).map fun k => (called k, .number)) (if arm then Ode.argRegsArm else Ode.argRegsX86) = []
    generalize asContract arm t e = c
    cases arm <;> rcases a with a | a | a | a | a <;> rw [a] <;> rfl
  unfold Contract.regions Contract.outs Contract.inouts
  rw [none]
  exact ⟨rfl, rfl, rfl⟩

/-- The value of a parameter's name. -/
theorem env_called (T : Plain t) {k : Nat} (h : k < words.at t 6) (s : State) :
    ((asContract arm t e).env s).lookup (called k) = some (.int (s.reg (num arm (param (machine arm) k)))) := by
  have few := T.few
  rw [param_num (by omega)]
  have a : words.at t 6 = 1 ∨ words.at t 6 = 2 ∨ words.at t 6 = 3 ∨ words.at t 6 = 4 := by omega
  have b : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  show (Ode.envIn _ s ((List.range (words.at t 6)).map fun k => (called k, .number)) (if arm then Ode.argRegsArm else Ode.argRegsX86)).lookup (called k) = _
  generalize asContract arm t e = c
  cases arm <;> rcases a with a | a | a | a <;> rw [a] at h ⊢ <;> rcases b with rfl | rfl | rfl | rfl <;> first | omega | rfl

/-! ## At the entry -/

/-- What `accord-verify-lean` asks of a caller is what `Keeps` asks of the state at the entry. -/
theorem entry_of {E : Fn} (hm : E.mach = machine arm) (T : Plain E.own) (reg : ∀ r, s.reg r < W64)
    (ha : ∀ a ∈ (asContract arm E.own e).asks, Ode.Asserts [] ((asContract arm E.own e).env s) a)
    (N top : Nat) (old : M) (small : (∀ r, old.g r < W64) ∧ ∀ i, old.sl i < W64) :
    Entry E (view arm N top 32 none old s) := by
  refine ⟨rfl, ⟨fun r => ?_, fun i => ?_⟩, fun k hk hr => ?_⟩
  · show (if num arm r = 4 then _ else _) < W64; split
    · exact small.1 r
    · exact reg _
  · show (if i < 32 ∧ _ then _ else _) < W64; split
    · exact load_lt8 _ _
    · exact small.2 i
  · have hn : k < words.at E.own 6 := by
      rcases Nat.lt_or_ge k (words.at E.own 6) with h | h
      · exact h
      · exact absurd (T.none k h hk).2 hr
    have g : (view arm N top 32 none old s).g (param E.mach k) = s.reg (num arm (param (machine arm) k)) := by
      rw [hm]; exact ite_eq_right (param_free hk)
    rw [g]
    have hlu := env_called (arm := arm) (e := e) T hn s
    have hmem : ∀ a ∈ paramAsks E.own k, a ∈ (asContract arm E.own e).asks := fun a ma =>
      List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hn, ma⟩
    have hf : (words.at E.own (12 + 4 * k + 1) == 0) = false := beq_false_of_ne hr
    constructor
    · by_cases z : words.at E.own (12 + 4 * k + 2) % 1099511627776 = 0
      · omega
      · let lo := words.at E.own (12 + 4 * k + 2) % 1099511627776
        have hlo : SExpr.bin ">=" (.name (called k)) (.num lo) ∈ paramAsks E.own k := by
          simp [paramAsks, hf, lo, Nat.pos_of_ne_zero z]
        obtain ⟨vx, vy, ⟨fx, hfx⟩, ⟨fy, hfy⟩, hcmp⟩ := ha _ (hmem _ hlo)
        cases fx with
        | zero => simp [Ode.evalSpec] at hfx
        | succ fx =>
          simp only [Ode.evalSpec, hlu, Option.some.injEq, Val.int.injEq] at hfx
          cases fy with
          | zero => simp [Ode.evalSpec] at hfy
          | succ fy =>
            simp only [Ode.evalSpec, Int.natCast_nonneg, ↓reduceIte, Option.some.injEq, Val.int.injEq] at hfy
            subst hfx hfy; simp [Ode.binop] at hcmp; omega
    · let hi := words.at E.own (12 + 4 * k + 3) % 1099511627776 + 1
      have hhi : SExpr.bin "<" (.name (called k)) (.num hi) ∈ paramAsks E.own k := by
        simp [paramAsks, hf, hi]
      obtain ⟨vx, vy, ⟨fx, hfx⟩, ⟨fy, hfy⟩, hcmp⟩ := ha _ (hmem _ hhi)
      cases fx with
      | zero => simp [Ode.evalSpec] at hfx
      | succ fx =>
        simp only [Ode.evalSpec, hlu, Option.some.injEq, Val.int.injEq] at hfx
        cases fy with
        | zero => simp [Ode.evalSpec] at hfy
        | succ fy =>
          simp only [Ode.evalSpec, Int.natCast_nonneg, ↓reduceIte, Option.some.injEq, Val.int.injEq] at hfy
          subst hfx hfy; simp [Ode.binop] at hcmp; omega

end

end OdeVerify
