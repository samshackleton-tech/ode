import Reader
import SoundSpec

/-!
The four words of the reduction component. First do the arithmetic on natural
numbers. Then prove that the actual scalar definitions in a decoded job have
these values, using the same `Ode.Value` relation as the verifier.
-/
namespace Reduction
open Ode

def B : Nat := 2^51
def W : Nat := 2^64
def p : Nat := B^5 - 19

theorem modulus : p = 2^255 - 19 := by decide

structure Limbs where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def Limbs.number (x : Limbs) := x.a + B * (x.b + B * (x.c + B * (x.d + B * x.e)))
def Limbs.tight (x : Limbs) := x.a < B ∧ x.b < B ∧ x.c < B ∧ x.d < B ∧ x.e < B

structure Words where
  lo : Nat
  m₁ : Nat
  m₂ : Nat
  hi : Nat

def Words.number (x : Words) := x.lo + W * (x.m₁ + W * (x.m₂ + W * x.hi))
def Words.tight (x : Words) := x.lo < W ∧ x.m₁ < W ∧ x.m₂ < W ∧ x.hi < W

def Words.get (x : Words) (i : Nat) :=
  if i == 0 then x.lo else if i == 1 then x.m₁ else if i == 2 then x.m₂ else x.hi

def pack (x : Limbs) : Words :=
  ⟨x.a + x.b % 8192 * B,
   x.b / 8192 + x.c % 67108864 * 274877906944,
   x.c / 67108864 + x.d % 549755813888 * 33554432,
   x.d / 549755813888 + x.e * 4096⟩

/-- The carry out of the high limb and the five low digits of x + 19. -/
def split (x : Limbs) : Nat × Limbs :=
  let a := x.a + 19
  let b := x.b + a / B
  let c := x.c + b / B
  let d := x.d + c / B
  let e := x.e + d / B
  (e / B, ⟨a % B, b % B, c % B, d % B, e % B⟩)

def reduce (x : Limbs) := if (split x).1 == 1 then (split x).2 else x

theorem pack_number (x : Limbs) : (pack x).number = x.number := by
  simp only [Words.number, Limbs.number, pack, B, W]
  omega

theorem pack_tight (x : Limbs) (h : x.tight) : (pack x).tight := by
  simp only [Words.tight, Limbs.tight, pack, B, W] at *
  omega

theorem split_number (x : Limbs) :
    (split x).2.number + B^5 * (split x).1 = x.number + 19 := by
  simp only [Limbs.number, split, B]
  omega

theorem split_tight (x : Limbs) : (split x).2.tight := by
  exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
         Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

theorem below (x : Limbs) (h : x.tight) : x.number < B^5 := by
  simp only [Limbs.tight, Limbs.number, B] at *
  omega

theorem reduce_tight (x : Limbs) (h : x.tight) : (reduce x).tight := by
  unfold reduce
  split
  · exact split_tight x
  · exact h

theorem reduce_number (x : Limbs) (h : x.tight) : (reduce x).number = x.number % p := by
  have hx := below x h
  have hr := below _ (split_tight x)
  have he := split_number x
  unfold reduce
  simp only [p, B, beq_iff_eq] at *
  split <;> omega

def atModulus : Limbs := ⟨B-19, B-1, B-1, B-1, B-1⟩
def outside : Limbs := ⟨B-38, B-1, B-1, B-1, 2*B-1⟩

theorem boundaries : atModulus.tight ∧ atModulus.number = p ∧
    outside.a < B ∧ outside.b < B ∧ outside.c < B ∧ outside.d < B ∧ outside.e = 2*B-1 := by
  unfold Limbs.tight
  decide

theorem domain_matters : outside.number = 2*p ∧ ¬ outside.tight ∧
    (pack (reduce outside)).number = p ∧ outside.number % p = 0 ∧ p ≠ 0 := by
  unfold Limbs.tight
  decide

/-! Identify the scalar definitions by their complete resolved syntax trees.
The names below are from the canonical contract, not the source glossary. -/

deriving instance DecidableEq for Ode.Def

def lit (x : Nat) : SExpr := .num x

def six (a b c d e i : SExpr) : SExpr :=
  .cons a (.cons b (.cons c (.cons d (.cons e (.cons i .nil)))))

def params := ["a0", "a1", "a2", "a3", "a4", "a5"]
def args (x : Limbs) (i : Nat) : List Val :=
  [.int x.a, .int x.b, .int x.c, .int x.d, .int x.e, .int i]

def packDef : Def :=
  let a := SExpr.name "a0"
  let b := SExpr.name "a1"
  let c := SExpr.name "a2"
  let d := SExpr.name "a3"
  let e := SExpr.name "a4"
  let i := SExpr.name "a5"
  ⟨"f3", params,
   .ifx (.bin "==" i (lit 0))
     (.bin "+" a (.bin "*" (.bin "%" b (lit 8192)) (lit B)))
   (.ifx (.bin "==" i (lit 1))
     (.bin "+" (.bin "/" b (lit 8192)) (.bin "*" (.bin "%" c (lit 67108864)) (lit 274877906944)))
   (.ifx (.bin "==" i (lit 2))
     (.bin "+" (.bin "/" c (lit 67108864)) (.bin "*" (.bin "%" d (lit 549755813888)) (lit 33554432)))
     (.bin "+" (.bin "/" d (lit 549755813888)) (.bin "*" e (lit 4096)))))⟩

def carryDef : Def := ⟨"f4", ["a0"], .bin "/" (.name "a0") (lit B)⟩
def lowDef : Def := ⟨"f5", ["a0"], .bin "%" (.name "a0") (lit B)⟩
def carry (x : SExpr) : SExpr := .call "f4" (.cons x .nil)
def low (x : SExpr) : SExpr := .call "f5" (.cons x .nil)

def redDef : Def :=
  let a := SExpr.bin "+" (.name "a0") (lit 19)
  let b := SExpr.bin "+" (.name "a1") (carry a)
  let c := SExpr.bin "+" (.name "a2") (carry b)
  let d := SExpr.bin "+" (.name "a3") (carry c)
  let e := SExpr.bin "+" (.name "a4") (carry d)
  ⟨"f2", params, .ifx (.bin "==" (carry e) (lit 1))
    (.call "f3" (six (low a) (low b) (low c) (low d) (low e) (.name "a5")))
    (.call "f3" (six (.name "a0") (.name "a1") (.name "a2") (.name "a3") (.name "a4") (.name "a5")))⟩

abbrev Matches (ds : List Def) : Prop :=
  findDef ds "f2" = some redDef ∧ findDef ds "f3" = some packDef ∧
  findDef ds "f4" = some carryDef ∧ findDef ds "f5" = some lowDef

def applies (ds : List Def) : Bool := decide (Matches ds)

/-! Reason in `Value`, without guessing a common depth for evaluation. -/

abbrev Gives (ds : List Def) (env : List (String × Val)) (e : SExpr) (n : Nat) : Prop :=
  Value ds env e (.int n)

section
variable {ds : List Def} {env : List (String × Val)} {a b c : SExpr} {x y z : Nat}

theorem literal (n : Nat) : Gives ds env (lit n) n := Value.num (Int.natCast_nonneg n)

theorem add (ha : Gives ds env a x) (hb : Gives ds env b y) :
    Gives ds env (.bin "+" a b) (x+y) := Value.bin ha hb (by simp [binop])

theorem mul (ha : Gives ds env a x) (k : Nat) : Gives ds env (.bin "*" a (lit k)) (x*k) :=
  Value.bin ha (literal k) (by simp [binop])

theorem quot (ha : Gives ds env a x) (k : Nat) (hk : 0 < k) :
    Gives ds env (.bin "/" a (lit k)) (x/k) :=
  Value.bin ha (literal k) (by simp [binop, hk])

theorem rem (ha : Gives ds env a x) (k : Nat) (hk : 0 < k) :
    Gives ds env (.bin "%" a (lit k)) (x%k) :=
  Value.bin ha (literal k) (by simp [binop, hk])

theorem branch (ha : Gives ds env a x) (k : Nat) (hb : Gives ds env b y) (hc : Gives ds env c z) :
    Gives ds env (.ifx (.bin "==" a (lit k)) b c) (if x == k then y else z) := by
  have test : Value ds env (.bin "==" a (lit k)) (.bool (x == k)) := by
    apply Value.bin ha (literal k)
    simp [binop]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact Int.ofNat_inj)
  apply (Value.ifx test _).mpr
  split <;> assumption

theorem carry_value (h : Matches ds) (ha : Gives ds env a x) : Gives ds env (carry a) (x/B) := by
  apply (Value.call (by decide) (by decide) h.2.2.1 (by rfl) (Values.cons ha Values.nil) _).mpr
  exact quot (Value.name (by rfl)) B (by decide)

theorem low_value (h : Matches ds) (ha : Gives ds env a x) : Gives ds env (low a) (x%B) := by
  apply (Value.call (by decide) (by decide) h.2.2.2 (by rfl) (Values.cons ha Values.nil) _).mpr
  exact rem (Value.name (by rfl)) B (by decide)

end

section
variable {ds : List Def} {env : List (String × Val)} {es : SExpr}

theorem six_values (x : Limbs) (i : Nat) {a b c d e j : SExpr}
    (ha : Gives ds env a x.a) (hb : Gives ds env b x.b) (hc : Gives ds env c x.c)
    (hd : Gives ds env d x.d) (he : Gives ds env e x.e) (hi : Gives ds env j i) :
    Values ds env (six a b c d e j) (args x i) :=
  Values.cons ha (Values.cons hb (Values.cons hc (Values.cons hd
    (Values.cons he (Values.cons hi Values.nil)))))

theorem formals (ds : List Def) (x : Limbs) (i : Nat) :
    let ctx := params.zip (args x i)
    Gives ds ctx (.name "a0") x.a ∧ Gives ds ctx (.name "a1") x.b ∧
    Gives ds ctx (.name "a2") x.c ∧ Gives ds ctx (.name "a3") x.d ∧
    Gives ds ctx (.name "a4") x.e ∧ Gives ds ctx (.name "a5") i := by
  dsimp only
  exact ⟨Value.name (by rfl), Value.name (by rfl), Value.name (by rfl),
         Value.name (by rfl), Value.name (by rfl), Value.name (by rfl)⟩

theorem pack_value (h : Matches ds) (x : Limbs) (i : Nat) (hv : Values ds env es (args x i)) :
    Gives ds env (.call "f3" es) ((pack x).get i) := by
  apply (Value.call (by decide) (by decide) h.2.1 (by rfl) hv _).mpr
  obtain ⟨a,b,c,d,e,j⟩ := formals ds x i
  exact branch j 0 (add a (mul (rem b 8192 (by decide)) B))
    (branch j 1 (add (quot b 8192 (by decide)) (mul (rem c 67108864 (by decide)) 274877906944))
    (branch j 2 (add (quot c 67108864 (by decide)) (mul (rem d 549755813888 (by decide)) 33554432))
      (add (quot d 549755813888 (by decide)) (mul e 4096))))

theorem choose (x : Limbs) (i : Nat) : (pack (reduce x)).get i =
    if (split x).1 == 1 then (pack (split x).2).get i else (pack x).get i := by
  unfold reduce
  split <;> rfl

/-- The arguments can be expressions, not just literals. This is the
connection needed at a call from another definition. -/
theorem red_value (h : Matches ds) (x : Limbs) (i : Nat) (hv : Values ds env es (args x i)) :
    Gives ds env (.call "f2" es) ((pack (reduce x)).get i) := by
  rw [choose]
  apply (Value.call (by decide) (by decide) h.1 (by rfl) hv _).mpr
  obtain ⟨a,b,c,d,e,j⟩ := formals ds x i
  have u := add a (literal 19)
  have v := add b (carry_value h u)
  have r := add c (carry_value h v)
  have s := add d (carry_value h r)
  have t := add e (carry_value h s)
  exact branch (carry_value h t) 1
    (pack_value h (split x).2 i (six_values (split x).2 i
      (low_value h u) (low_value h v) (low_value h r) (low_value h s) (low_value h t) j))
    (pack_value h x i (six_values x i a b c d e j))

def call (x : Limbs) (i : Nat) : SExpr :=
  .call "f2" (six (lit x.a) (lit x.b) (lit x.c) (lit x.d) (lit x.e) (lit i))

theorem result (h : Matches ds) (x : Limbs) (i : Nat) : Gives ds [] (call x i) ((pack (reduce x)).get i) :=
  red_value h x i (six_values x i (literal _) (literal _) (literal _) (literal _) (literal _) (literal i))

/-- Existence, range and agreement with any value in hand, for every
entry in the mathematical domain. No assumption about machine inputs. -/
theorem meaning (hc : applies ds = true) (x : Limbs) (hx : x.tight) :
    ∃ w : Words, w.tight ∧ w.number = x.number % p ∧
      ∀ i : Nat, i < 4 → ∀ v : Val, Value ds [] (call x i) v ↔ v = .int (w.get i) := by
  have h : Matches ds := of_decide_eq_true hc
  refine ⟨pack (reduce x), pack_tight _ (reduce_tight x hx),
          (pack_number _).trans (reduce_number x hx), ?_⟩
  intro i _ v
  exact ⟨fun hv => Value.unique hv (result h x i), fun e => e.symm ▸ result h x i⟩

theorem wider (hc : applies ds = true) :
    ∃ w : Words, w.number ≠ outside.number % p ∧
      ∀ i : Nat, i < 4 → Gives ds [] (call outside i) (w.get i) := by
  refine ⟨pack (reduce outside), ?_, fun i _ => result (of_decide_eq_true hc) outside i⟩
  obtain ⟨_, _, hw, hr, hn⟩ := domain_matters
  rw [hw, hr]
  exact hn

end
end Reduction

#print axioms Reduction.red_value
#print axioms Reduction.meaning
#print axioms Reduction.domain_matters
#print axioms Reduction.wider

/-! The following program connects the application condition to files. It
uses Ode's reader. Like `odeverify`, this I/O is outside the theorem. -/
open Ode Reduction

private def readLines (tab : MachineTable) (proof : Bool) (job : Job) (path : String) : IO Job := do
  let ls := ((← IO.FS.readFile path).splitOn "\n").map fun l => l.replace "\r" ""
  IO.ofExcept (ls.foldlM (Job.line tab proof) job)

/-- A bounded probe for the controls only. `meaning` proves existence
without a fuel assumption. -/
private def probe (ds : List Def) (x : Limbs) : String :=
  match evalSpec ds 64 [] (Reduction.call x 0) with
  | some (.int n) => toString n
  | _ => "none"

private def report (ds : List Def) : IO Unit := do
  let atB : Limbs := ⟨0, 1, 0, 0, 0⟩
  IO.println s!"scalar {applies ds} low(p) {probe ds atModulus} low(B) {probe ds atB}"

def main (argv : List String) : IO UInt32 := do
  let table :: statement :: proof :: controls := argv
    | throw (IO.userError "expected TABLE STATEMENT PROOF [CONTROL_STATEMENT ...]")
  let tab ← IO.ofExcept (readTable (← IO.FS.readFile table))
  let decls ← readLines tab false {} statement
  let whole ← readLines tab true decls proof
  let job ← IO.ofExcept whole.finishChecked
  if job.fns.isEmpty then throw (IO.userError "empty job")
  if let some why := verdictAll job.pieces job.defs job.fns then
    throw (IO.userError why)
  report job.defs
  if !applies job.defs then return 1
  for path in controls do
    -- Only test applicability here. No machine claim about a changed statement.
    let changed ← readLines tab false {} path
    report changed.defs
  return 0
