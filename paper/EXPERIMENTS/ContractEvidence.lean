import SoundTop

/- Offline experiment. Use Ode's actual arithmetic rule and machine semantics.
   No grammar, certificate or verifier extension. -/
namespace Evidence
open Ode Ode.Arithmetic

/-- Only the pure exact scalar return and its upper bound, not the other
    obligations in Contract.post. -/
def Scalar (defs : List Def) (env : List (String × Val)) (e : SExpr) (b : Nat) : Prop :=
  ∃ n : Nat, Value defs env e (.int n) ∧ n < b

/-- To use the bound on a value one already has, prove the connection. -/
theorem useScalar {defs env e b} {v : Nat} (fact : Scalar defs env e b)
    (link : Value defs env e (.int v)) : v < b := by
  obtain ⟨n, hn, hb⟩ := fact
  have he := Value.unique hn link
  injection he with he
  omega

/-- Choose one admissible execution. In the call case, use the callee's
    result to enter the continuation. No function is executed by this proof. -/
theorem hasResult {world perm p Q s} (h : RunsPlain world perm p Q s) : ∃ t, Q t := by
  induction h with
  | step perm p Q s i _ safe _ ret next =>
    let u := fun _ : Nat => 0
    cases hx : exec perm p i u s with
    | none => exact (safe u hx).elim
    | some o => cases o with
      | next t => exact next u t hx
      | returned t => exact ⟨t, ret u t hx⟩
  | call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inner cont =>
    obtain ⟨t, ht⟩ := inner
    exact cont t ht
  | tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-- Machine evidence gives mathematical evidence at a represented entry.
    To quantify over all mathematical inputs, supply such an entry for each. -/
theorem project {world pieces c defs p e b s}
    (m : Meets world pieces c defs p) (he : c.returns = some e) (hb : c.retRange.hi = some b)
    (loaded : Loaded pieces s) (clear : c.clear world pieces s) (pre : c.pre p s) :
    Scalar defs (c.env s) e b := by
  obtain ⟨t, _, _, _, _, val, _, _, _, bound, _⟩ := hasResult (m s loaded clear pre)
  exact ⟨t.reg c.retReg, val e he, bound.2 b hb⟩

/-- A counterexample to dropping the entry requirement. No x86-64 stack
    can leave the required return slot above this frame. This is a model
    counterexample, not a claim that a verifier accepts any given object. -/
def vacuous : Contract :=
  { args := [], returns := some (.num 1), retRange := { hi := some 1 }, stack := M64 - 8 }

theorem vacuity (p : Program) :
    Meets [] [] vacuous [] p ∧ ¬ Scalar [] [] (.num 1) 1 := by
  constructor
  · intro s _ _ pre
    have high := pre.2.2.1
    have low := pre.2.2.2.1
    have hstack : vacuous.stack ≤ vacuous.stackAt s := Nat.le_add_right _ _
    simp only [vacuous, Contract.slot] at low hstack
    have h := Nat.le_trans hstack high
    change s.reg RSP + 8 < M64 at low
    omega
  · intro fact
    exact Nat.lt_irrefl 1 (useScalar fact (v := 1) (Value.num (by decide)))

/-- A real scalar fact with an admissible entry neither supplies code nor
    establishes that memory outside the frame is preserved. -/
def zero : Contract :=
  { args := [], returns := some (.num 0), retRange := { hi := some 1 }, stack := 0 }

def start : State :=
  { rip := 0, reg := fun _ => 0, mem := fun _ => 0, zf := false, cf := false,
    vec := fun _ _ => 0, data := fun _ => 0 }

def empty : Program := ⟨"empty", 0, []⟩

theorem separation :
    Scalar [] (zero.env start) (.num 0) 1 ∧ ¬ Meets [] [] zero [] empty ∧
    ¬ zero.post [] start { start with mem := fun _ => 1, reg := fun i => if i = RSP then 8 else 0 } := by
  refine ⟨⟨0, Value.num (by decide), by decide⟩, ?_, ?_⟩
  · intro m
    have pre : zero.pre empty start := by
      simp [Contract.pre, zero, empty, start, Program.fits, Contract.stackAt, Contract.slot,
            Contract.regions, Contract.outs, Contract.fixeds, regionsIn, outsIn, fixedsIn,
            Contract.tableAt, Contract.valArrays, M64]
    have h := m start (by simp [Loaded]) (by simp [Contract.clear, Fixed, inPieces]) pre
    cases h <;> simp [Program.fetch, empty] at *
  · intro post
    have h : (1 : Byte) = 0 := post.2.2.2.1 0 (by decide) (by decide)
    contradiction

/-- A proof of existence alone does not select a particular result. -/
example : (∃ y : Nat, y ≤ 1 ∧ y < 1) ∧ ¬ (∀ y : Nat, y ≤ 1 → y < 1) :=
  ⟨⟨0, by decide, by decide⟩, fun h => Nat.lt_irrefl 1 (h 1 (by decide))⟩

/-- A cycle of logical implications supplies no base case. -/
example : ¬ (∀ P Q : Prop, (P → Q) → (Q → P) → P) := fun h => h False False id id

-- Columns: x and c. Add the first upper bound to 19 copies of the
-- second, then add the negation of the desired conclusion to get -1 ≥ 0.
def B : Nat := 2^51
def rows : List Row := [⟨[-1], B - 1⟩, ⟨[0, -1], 7⟩, ⟨[1, 19], -((B : Int) + 133)⟩]
def steps : List Step := [⟨0, 1, 1, 19, 1⟩, ⟨2, 1, 3, 1, 1⟩]

theorem limb (x c : Nat) (hx : x < B) (hc : c < 8) : x + c*19 < B + 133 := by
  let v := fun i : Nat => if i == 0 then (x : Int) else (c : Int)
  have impossible := refutes_sound rows rows steps (by decide) v
  apply Nat.lt_of_not_ge
  intro h
  apply impossible
  intro r hr
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp [Row.holds, dot, v] <;> omega

def expr : SExpr := .bin "+" (.name "a0") (.bin "*" (.name "a1") (.num 19))

theorem pureLimb (x c : Nat) (hx : x < B) (hc : c < 8) :
    Scalar [] [("a0", .int x), ("a1", .int c)] expr (B + 133) := by
  refine ⟨x + c*19, ?_, limb x c hx hc⟩
  exact Value.bin (Value.name (v := .int x) (by rfl))
    (Value.bin (Value.name (v := .int c) (by rfl)) (Value.num (by decide))
      (z := .int (c * 19 : Nat)) (by simp [binop])) (by simp [binop])

example : ¬ (∀ x c : Nat, x < B → c < 8 → x + c*19 < B + 132) := by
  intro h
  exact (by decide : ¬ (B - 1 + 7*19 < B + 132)) (h (B - 1) 7 (by decide) (by decide))

#print axioms project
#print axioms useScalar
#print axioms vacuity
#print axioms pureLimb
#print axioms separation
end Evidence

/-- Emit the actual proof piece just checked, in mathematical column order.
    The experiment maps the columns to the entry registers of each target. -/
def main : IO Unit := do
  for r in Evidence.rows do
    IO.println ("r " ++ String.intercalate " " ((r.constant :: r.coeff).map toString))
  for t in Evidence.steps do
    IO.println s!"s {t.i} {t.a} {t.j} {t.b} {t.d}"
  IO.println "q"
