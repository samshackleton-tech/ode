import Std
import Reader
import SoundTop

/-! # Five orders for reading proofs

First relate the decoded equations of each order to an independent description
of its answer. Then one receipt connects the descriptions to the actual
machine code, including any helpers. It does not use a compiler or a prover. -/

open Ode

deriving instance DecidableEq for Ode.Kind
deriving instance DecidableEq for Ode.Ensure
deriving instance DecidableEq for Ode.EnsureW
deriving instance DecidableEq for Ode.StackBits
deriving instance DecidableEq for Ode.Contract
deriving instance DecidableEq for Ode.Def

namespace Decoded
open SExpr

def n (i : Nat) : SExpr := .num i
def s := name "a0"
def p := name "a1"
def len := call "len" (cons s nil)
def either (x y : SExpr) := ifx x (bin "==" (n 0) (n 0)) y
abbrev Gives (ds : List Def) (e : List (String × Val)) (x : SExpr) (k : Nat) := Value ds e x (.int k)
abbrev Test (ds : List Def) (e : List (String × Val)) (x : SExpr) (t : Bool) := Value ds e x (.bool t)

variable {ds : List Def} {e : List (String × Val)} {x y z : SExpr} {i j : Nat} {t : Bool}

private theorem lit (k : Nat) : Gives ds e (n k) k := Value.num (by omega)
private theorem add (a : Gives ds e x i) (b : Gives ds e y j) : Gives ds e (.bin "+" x y) (i+j) :=
  Value.bin a b (by simp [binop])
private theorem ge (a : Gives ds e x i) (b : Gives ds e y j) : Test ds e (.bin ">=" x y) (decide (j ≤ i)) :=
  Value.bin a b (by simp [binop])
private theorem lt (a : Gives ds e x i) (b : Gives ds e y j) : Test ds e (.bin "<" x y) (decide (i < j)) :=
  Value.bin a b (by simp [binop])
private theorem ne (a : Gives ds e x i) (b : Gives ds e y j) : Test ds e (.bin "!=" x y) (decide (i ≠ j)) := by
  have eq : ((i : Int) == (j : Int)) = decide (i = j) := Bool.eq_iff_iff.mpr (by simp; exact Int.ofNat_inj)
  exact Value.bin a b (by simp [binop,bne,eq])

private theorem yes (c : Test ds e x t) (h : t = true) (v : Gives ds e y i) : Gives ds e (.ifx x y z) i :=
  (Value.ifx (h ▸ c : Test ds e x true) _).mpr v
private theorem no (c : Test ds e x t) (h : t = false) (v : Gives ds e z i) : Gives ds e (.ifx x y z) i :=
  (Value.ifx (h ▸ c : Test ds e x false) _).mpr v

private theorem short (y : SExpr) (c : Test ds e x t) (h : t = true) : Test ds e (either x y) true := by
  apply (Value.ifx (h ▸ c : Test ds e x true) _).mpr
  exact Value.bin (lit 0) (lit 0) (by rfl)

private theorem second {u : Bool} (c : Test ds e x t) (h : t = false) (d : Test ds e y u) :
    Test ds e (either x y) u := (Value.ifx (h ▸ c : Test ds e x false) _).mpr d

def nextByte := bin "+" p (n 1)
def byte := index s p
def inside (x : SExpr) (lo hi : Nat) :=
  ifx (bin ">=" x (n lo)) (bin "<=" x (n hi)) (bin "==" (n 0) (n 1))

def request := call "f0" (cons s nil)

def bit (b : Bool) : Nat := if b then 1 else 0

private theorem same : ((i : Int) == (j : Int)) = decide (i = j) :=
  Bool.eq_iff_iff.mpr (by simp; exact Int.ofNat_inj)
private theorem eq (a : Gives ds e x i) (b : Gives ds e y j) : Test ds e (.bin "==" x y) (decide (i = j)) :=
  Value.bin a b (by simp [binop, same])
private theorem gt (a : Gives ds e x i) (b : Gives ds e y j) : Test ds e (.bin ">" x y) (decide (j < i)) :=
  Value.bin a b (by simp [binop])
private theorem mul (a : Gives ds e x i) (b : Gives ds e y j) : Gives ds e (.bin "*" x y) (i*j) :=
  Value.bin a b (by simp [binop])
private theorem sub (a : Gives ds e x i) (b : Gives ds e y j) (h : j ≤ i) : Gives ds e (.bin "-" x y) (i-j) :=
  Value.bin a b (by simp [binop,Int.ofNat_sub, h])
private theorem inRange (a : Gives ds e x i) (lo hi : Nat) :
    Test ds e (inside x lo hi) (decide (lo ≤ i ∧ i ≤ hi)) := by
  apply (Value.ifx (ge a (lit lo)) _).mpr
  by_cases h : lo ≤ i
  · simp only [h, true_and]
    exact Value.bin a (lit hi) (by simp [binop])
  · simp only [h, false_and]
    exact eq (lit 0) (lit 1)
private theorem oneOf {u : Bool} (a : Test ds e x t) (b : Test ds e y u) : Test ds e (either x y) (t || u) := by
  cases t
  · exact second a rfl b
  · exact short _ a rfl
private theorem first {xs tail : List Nat} {v : Nat} (buf : Value ds e s (.bytes xs))
    (pos : Gives ds e p i) (drop : xs.drop i = v :: tail) : Gives ds e byte v := by
  apply Value.index buf pos (by omega)
  have head := congrArg (fun l => l[0]?) drop
  simpa [List.getElem?_drop] using head

end Decoded

open Decoded
variable {ds : List Def} {e : List (String × Val)} {x y z : SExpr} {i j : Nat}

namespace Cancellation

/-- The constants come first. Each next pair belongs to one variable. -/
def opposed : List Nat → Bool
  | [] => true
  | [_] => false
  | a :: b :: rest => (a + b == 256) && opposed rest

def accept : List Nat → Bool
  | a :: b :: rest => decide (a + b < 256) && opposed rest
  | _ => false

def encode : List (Nat × Nat) → List Nat
  | [] => []
  | (a,b) :: tail => a :: b :: encode tail

def signed (x : Nat) : Int := (x : Int) - 128

section
open Ode.Arithmetic

abbrev Columns := List (Nat × Nat)
def left (r : Columns) := r.map fun x => signed x.1
def right (r : Columns) := r.map fun x => signed x.2

def premises (a b : Nat) (r : Columns) : List Ode.Arithmetic.Row :=
  [⟨left r, signed a⟩, ⟨right r, signed b⟩]

/-- Read rows 0 and 1, each with multiplier one, and divide by one. -/
def step : Step := ⟨0,1,1,1,1⟩

private theorem zero (a b : Nat) : (signed a + signed b == 0) = (a+b == 256) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, signed]
  omega

private theorem columns (r : Columns) : allZero (sum (left r) (right r)) = opposed (encode r) := by
  induction r with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨a,b⟩ := h
    change ((signed a + signed b == 0) && allZero (sum (left t) (right t))) = _
    rw [zero, ih]
    rfl

theorem derivePair (a b : Nat) (r : Columns) :
    refutes (premises a b r) (premises a b r) [step] = accept (a :: b :: encode r) := by
  have neg : signed a + signed b < 0 ↔ a+b < 256 := by unfold signed; omega
  simp [premises, refutes, allAmong, Arithmetic.among, Arithmetic.verify,
    step, derive, divide, combine, columns, neg, accept, Bool.and_comm]

/-- Includes the exact row witnesses, not merely a claim that the bytes
could encode some contradiction. An odd or short slice has no witness. -/
def Evidence (data : List Nat) : Prop :=
  ∃ (a b : Nat) (r : Columns), data = a :: b :: encode r ∧
    refutes (premises a b r) (premises a b r) [step] = true

private theorem paired (data : List Nat) (h : opposed data = true) : ∃ r, data = encode r := by
  match data with
  | [] => exact ⟨[],rfl⟩
  | [_] => contradiction
  | a :: b :: tail =>
    have ht := (Bool.and_eq_true _ _).mp h
    obtain ⟨r,eq⟩ := paired tail ht.2
    exact ⟨(a,b)::r, by rw [eq]; rfl⟩

theorem evidence (data : List Nat) : accept data = true ↔ Evidence data := by
  constructor
  · intro yes
    match data with
    | [] | [_] => contradiction
    | a :: b :: tail =>
      obtain ⟨r,eq⟩ := paired tail ((Bool.and_eq_true _ _).mp yes).2
      subst tail
      exact ⟨a,b,r,rfl,by rw [derivePair]; exact yes⟩
  · rintro ⟨a,b,r,rfl,h⟩
    rwa [derivePair] at h

/-- Arithmetic rows may end at different indices. Align their coefficients
by variable number, supplying zero only past the end of a row. -/
def align : List Int → List Int → List (Int × Int)
  | [], ys => ys.map (0, ·)
  | x :: xs, [] => (x :: xs).map (·, 0)
  | x :: xs, y :: ys => (x,y) :: align xs ys

private theorem aligned (xs ys : List Int) :
    (align xs ys).map (fun p => p.1+p.2) = sum xs ys := by
  induction xs generalizing ys with
  | nil => simp [align, List.map_map, Function.comp_def, sum]
  | cons x xs ih =>
    cases ys with
    | nil => simp [align, List.map_map, Function.comp_def, sum]
    | cons y ys => simp [align, sum, ih]

abbrev Inequality := Ode.Arithmetic.Row

def Encodes (data : List Nat) (p q : Inequality) : Prop :=
  ∃ a b r, data = a :: b :: encode r ∧ p.constant = signed a ∧ q.constant = signed b ∧
    align p.coeff q.coeff = align (left r) (right r)

private theorem member {given : List Inequality} {p : Inequality} (hp : p ∈ given) :
    Arithmetic.among p given = true := by
  induction given with
  | nil => contradiction
  | cons g gs ih =>
    rcases List.mem_cons.mp hp with h | h
    · subst p; simp [Arithmetic.among]
    · simp [Arithmetic.among, ih h]

/-- Check membership using the original rows, not padded copies. -/
theorem original {data : List Nat} {given : List Inequality} {p q : Inequality}
    (hp : p ∈ given) (hq : q ∈ given) (h : Encodes data p q) :
    refutes given [p,q] [step] = accept data := by
  obtain ⟨a,b,r,rfl,hp',hq',hs⟩ := h
  have sums : sum p.coeff q.coeff = sum (left r) (right r) := by
    rw [← aligned, ← aligned (left r), hs]
  rw [← derivePair]
  simp [premises,refutes,allAmong,member hp,member hq,Arithmetic.among,
    Arithmetic.verify,step,derive,divide,combine,sums,hp',hq']

def Reports (data : List Nat) (result : Nat) : Prop :=
  (result = 1 ↔ Evidence data) ∧
  ∀ (given : List Inequality) (p q : Inequality), p ∈ given → q ∈ given → Encodes data p q →
    (result = 1 ↔ refutes given [p,q] [step] = true)

theorem reports (data : List Nat) : Reports data (bit (accept data)) := by
  have ans : bit (accept data) = 1 ↔ accept data = true := by cases accept data <;> simp [bit]
  refine ⟨ans.trans (evidence data), ?_⟩
  intro given p q hp hq h
  rw [ans, original hp hq h]

/-- At the last step of a longer derivation, the two rows need not be
adjacent and can themselves be results of earlier steps. -/
theorem lastStep {data : List Nat} {result : Nat} (report : Reports data result)
    {rows : Array Inequality} {i j : Nat} {p q : Inequality}
    (hi : rows[i]? = some p) (hj : rows[j]? = some q) (h : Encodes data p q) :
    result = 1 ↔ Arithmetic.verify rows [⟨i,1,j,1,1⟩] = true := by
  rw [report.2 [p,q] p q (by simp) (by simp) h]
  simp [refutes, allAmong, Arithmetic.among, Arithmetic.verify, step, derive, hi, hj, divide]

/-- Compute the rows just before the call. Invalid indices, multipliers or
inexact divisions still fail in the ordinary arithmetic verifier. -/
def runPrefix (rows : Array Inequality) : List Step → Option (Array Inequality)
  | [] => some rows
  | s :: ss => (derive rows s).bind fun r => runPrefix (rows.push r) ss

private theorem continueFrom {start rows : Array Inequality} {prefixSteps : List Step}
    (h : runPrefix start prefixSteps = some rows) (rest : List Step) :
    Arithmetic.verify start (prefixSteps ++ rest) = Arithmetic.verify rows rest := by
  induction prefixSteps generalizing start with
  | nil => simp [runPrefix] at h; subst rows; rfl
  | cons s ss ih =>
    cases stepResult : derive start s with
    | none => simp [runPrefix, stepResult] at h
    | some r =>
      simp only [runPrefix, stepResult, Option.bind_some] at h
      simpa only [List.cons_append, Arithmetic.verify, stepResult] using ih h

/-- Given the original premise check and all earlier steps, substituting
the call for the last step preserves both answers of `refutes`. -/
theorem finish {data : List Nat} {result : Nat} (report : Reports data result)
    {given starts : List Inequality} (ok : allAmong given starts = true)
    {ss : List Step} {rows : Array Inequality} (earlier : runPrefix starts.toArray ss = some rows)
    {i j : Nat} {p q : Inequality} (hi : rows[i]? = some p) (hj : rows[j]? = some q)
    (h : Encodes data p q) :
    result = 1 ↔ refutes given starts (ss ++ [⟨i,1,j,1,1⟩]) = true := by
  rw [refutes, ok, Bool.true_and, continueFrom earlier, lastStep report hi hj h]

theorem impossible {data : List Nat} {result : Nat} (report : Reports data result) (yes : result = 1)
    {given starts : List Inequality} (ok : allAmong given starts = true)
    {ss : List Step} {rows : Array Inequality} (earlier : runPrefix starts.toArray ss = some rows)
    {i j : Nat} {p q : Inequality} (hi : rows[i]? = some p) (hj : rows[j]? = some q)
    (h : Encodes data p q) (v : Nat → Int) : ¬ ∀ r ∈ given, r.holds v :=
  refutes_sound _ _ _ ((finish report ok earlier hi hj h).mp yes) v
end

open SExpr

def pair (i j : SExpr) := bin "+" (index s i) (index s j)
def start (i : SExpr) := call "f1" (cons s (cons i nil))

def rest : Def := ⟨"f1", ["a0","a1"],
  ifx (bin ">=" p len) (n 1)
    (ifx (either (bin ">=" nextByte len) (bin "!=" (pair p nextByte) (n 256))) (n 0) (start (bin "+" p (n 2))))⟩

def entry : Def := ⟨"f0", ["a0"],
  ifx (either (bin "<" len (n 2)) (bin ">=" (pair (n 0) (n 1)) (n 256))) (n 0) (start (n 2))⟩

abbrev Shape (ds : List Def) := findDef ds "f0" = some entry ∧ findDef ds "f1" = some rest
private theorem readPair {xs : List Nat} {a b : Nat} {tail : List Nat}
    (buf : Value ds e s (.bytes xs)) (pos : Gives ds e x i) (next : Gives ds e y (i+1))
    (h : xs.drop i = a :: b :: tail) : Gives ds e (pair x y) (a+b) := by
  apply add
  · apply Value.index buf pos (by omega)
    have head := congrArg (fun l => l[0]?) h
    simpa [List.getElem?_drop] using head
  · apply Value.index buf next (by omega)
    have snd := congrArg (fun l => l[1]?) h
    simpa [List.getElem?_drop] using snd

private theorem tailValue (shape : Shape ds) {xs : List Nat} (tail : List Nat)
    {e : List (String × Val)} {x y : SExpr} {i : Nat}
    (buf : Value ds e x (.bytes xs)) (pos : Gives ds e y i)
    (fit : i ≤ xs.length) (drop : xs.drop i = tail) :
    Gives ds e (.call "f1" (.cons x (.cons y .nil))) (bit (opposed tail)) := by
  apply (Value.call (by decide) (by decide) shape.2 rfl (.cons buf (.cons pos .nil)) _).mpr
  let env := [("a0",Val.bytes xs),("a1",Val.int i)]
  have data : Value ds env s (.bytes xs) := .name rfl
  have size : Gives ds env len xs.length := Value.len (.cons data .nil)
  have index : Gives ds env p i := .name rfl
  have next := add index (lit 1)
  have count := congrArg List.length drop
  simp only [List.length_drop] at count
  match tail with
  | [] =>
    simp only [List.length_nil] at count
    exact yes (ge index size) (by simp; omega) (lit 1)
  | [a] =>
    simp only [List.length_cons, List.length_nil] at count
    refine no (ge index size) (by simp; omega) ?_
    exact yes (short _ (ge next size) (by simp; omega)) rfl (lit 0)
  | a :: b :: moreBytes =>
    simp only [List.length_cons] at count
    refine no (ge index size) (by simp; omega) ?_
    have miss := second (ge next size) (by simp; omega) (ne (readPair data index next drop) (lit 256))
    by_cases zero : a+b = 256
    · rw [opposed, beq_iff_eq.mpr zero, Bool.true_and]
      refine no miss (by simp [zero]) (tailValue shape moreBytes data (add index (lit 2)) (by omega) ?_)
      rw [← List.drop_drop, drop]; rfl
    · rw [opposed, show (a+b == 256) = false by simp [zero], Bool.false_and]
      exact yes miss (by simp [zero]) (lit 0)
termination_by tail.length

theorem answer (shape : Shape ds) {xs : List Nat} (buf : Value ds e x (.bytes xs)) :
    Gives ds e (.call "f0" (.cons x .nil)) (bit (accept xs)) := by
  apply (Value.call (by decide) (by decide) shape.1 rfl (.cons buf .nil) _).mpr
  have data : Value ds (entry.params.zip [.bytes xs]) s (.bytes xs) := .name rfl
  have size : Gives ds (entry.params.zip [.bytes xs]) len xs.length := Value.len (.cons data .nil)
  match xs with
  | [] => exact yes (short _ (lt size (lit 2)) rfl) rfl (lit 0)
  | [_] => exact yes (short _ (lt size (lit 2)) rfl) rfl (lit 0)
  | a :: b :: tail =>
    have neg := second (lt size (lit 2)) (by simp) (ge (readPair (a:=a) (b:=b) (tail:=tail) data (lit 0) (lit 1) rfl) (lit 256))
    by_cases h : a + b < 256
    · simp only [accept,decide_eq_true h, Bool.true_and]
      exact no neg (by simp; omega) (tailValue shape tail data (lit 2) (by simp) rfl)
    · simp only [accept,decide_eq_false h, Bool.false_and]
      exact yes neg (by simp; omega) (lit 0)
end Cancellation

namespace Line
open SExpr

def skip (i : SExpr) := call "f0" (cons s (cons i nil))
def equation : Def := ⟨"f0",["a0","a1"],
  ifx (bin ">=" p len) len (ifx (bin "==" byte (n 10)) p (skip nextByte))⟩

abbrev Shape (ds : List Def) := findDef ds "f0" = some equation

private theorem walk (h : Shape ds) {xs : List Nat} (tail : List Nat)
    {e : List (String × Val)} {x y : SExpr} {i : Nat}
    (data : Value ds e x (.bytes xs)) (pos : Gives ds e y i)
    (fit : i ≤ xs.length) (drop : xs.drop i = tail) :
    Gives ds e (.call "f0" (.cons x (.cons y .nil))) (i + tail.idxOf 10) := by
  apply (Value.call (by decide) (by decide) h rfl (.cons data (.cons pos .nil)) _).mpr
  let env := [("a0",Val.bytes xs),("a1",Val.int i)]
  have buf : Value ds env s (.bytes xs) := .name rfl
  have size : Gives ds env len xs.length := Value.len (.cons buf .nil)
  have index : Gives ds env p i := .name rfl
  have count := congrArg List.length drop
  match tail with
  | [] =>
    simp only [List.length_drop, List.length_nil] at count
    have endAt : i = xs.length := by omega
    refine yes (ge index size) (by simp [endAt]) ?_
    exact (show i + [].idxOf 10 = xs.length by simpa using endAt) ▸ size
  | v :: vs =>
    simp only [List.length_drop, List.length_cons] at count
    refine no (ge index size) (by simp; omega) ?_
    have found := eq (first buf index drop) (lit 10)
    by_cases lf : v = 10
    · refine yes found (by simp [lf]) ?_
      simp only [List.idxOf_cons, lf, beq_self_eq_true, ite_true, Nat.add_zero]
      exact index
    · have more := walk h vs buf (add index (lit 1)) (by omega) (by rw [← List.drop_drop, drop]; rfl)
      refine no found (by simp [lf]) ?_
      rw [show i + (v::vs).idxOf 10 = i + 1 + vs.idxOf 10 by simp [List.idxOf_cons,lf]; omega]
      exact more
termination_by tail.length

/-- This is an offset, not the number of bytes to consume when LF was found. -/
theorem answer (h : Shape ds) {xs : List Nat} (buf : Value ds e s (.bytes xs)) :
    Gives ds e (skip (n 0)) (xs.idxOf 10) := by
  simpa [skip] using walk h xs buf (lit 0) (by omega) rfl
end Line

namespace Spelling
open SExpr

def allowed (v : Nat) := decide (97 ≤ v ∧ v ≤ 122) || decide (50 ≤ v ∧ v ≤ 55)

def digits (xs : List Nat) (k : Nat) :=
  (xs.take k).all allowed && (xs.drop k == [97] || xs.drop k == [113])

/-- Fifty-one five-bit digits followed by an a or q, with zero padding. -/
def valid (xs : List Nat) := bit (digits xs 51 && decide (xs.length = 52))

def again (i : SExpr) := call "f1" (cons s (cons i nil))
def entry : Def := ⟨"f0",["a0"],ifx (bin "==" len (n 52)) (again (n 0)) (n 0)⟩
def letters : Def := ⟨"f1",["a0","a1"],
  ifx (bin ">=" p len) (n 0) (ifx (bin "==" p (n 51))
    (ifx (either (bin "==" byte (n 97)) (bin "==" byte (n 113))) (n 1) (n 0))
    (ifx (either (inside byte 97 122) (inside byte 50 55)) (again nextByte) (n 0)))⟩

abbrev Shape (ds : List Def) := findDef ds "f0" = some entry ∧ findDef ds "f1" = some letters

private theorem walk (h : Shape ds) {xs : List Nat} (tail : List Nat) (k : Nat)
    {e : List (String × Val)} {x y : SExpr} {i : Nat}
    (data : Value ds e x (.bytes xs)) (pos : Gives ds e y i)
    (left : tail.length = k+1) (endAt : i+k = 51) (drop : xs.drop i = tail) :
    Gives ds e (.call "f1" (.cons x (.cons y .nil))) (bit (digits tail k)) := by
  apply (Value.call (by decide) (by decide) h.2 rfl (.cons data (.cons pos .nil)) _).mpr
  let env := [("a0",Val.bytes xs),("a1",Val.int i)]
  have buf : Value ds env s (.bytes xs) := .name rfl
  have size : Gives ds env len xs.length := Value.len (.cons buf .nil)
  have index : Gives ds env p i := .name rfl
  have count := congrArg List.length drop
  simp only [List.length_drop, left] at count
  refine no (ge index size) (by simp; omega) ?_
  obtain _ | ⟨v,vs⟩ := tail
  · simp at left
  have b := first buf index drop
  cases k with
  | zero =>
    simp at left
    subst vs
    refine yes (eq index (lit 51)) (by simp; omega) ?_
    have correct := oneOf (eq b (lit 97)) (eq b (lit 113))
    by_cases good : v = 97 ∨ v = 113
    · refine yes correct (by simpa using good) ?_
      rw [show bit (digits [v] 0) = 1 by simp [digits,bit,good]]
      exact lit 1
    · refine no correct (by simp; omega) ?_
      rw [show bit (digits [v] 0) = 0 by simp [digits,bit,good]]
      exact lit 0
  | succ k =>
    refine no (eq index (lit 51)) (by simp; omega) ?_
    have correct := oneOf (inRange b 97 122) (inRange b 50 55)
    have head : digits (v::vs) (k+1) = (allowed v && digits vs k) := by
      simp [digits, Bool.and_assoc]
    rw [head]
    cases good : allowed v with
    | false => exact no correct good (lit 0)
    | true =>
      rw [Bool.true_and]
      exact yes correct good (walk h vs k buf (add index (lit 1)) (by simpa using left)
        (by omega) (by rw [← List.drop_drop, drop]; rfl))
termination_by k

theorem answer (h : Shape ds) {xs : List Nat} (buf : Value ds e s (.bytes xs)) :
    Gives ds e request (valid xs) := by
  apply (Value.call (by decide) (by decide) h.1 rfl (.cons buf .nil) _).mpr
  have data : Value ds (entry.params.zip [.bytes xs]) s (.bytes xs) := .name rfl
  have size : Gives ds (entry.params.zip [.bytes xs]) len xs.length := Value.len (.cons data .nil)
  by_cases length : xs.length = 52
  · simp only [valid,decide_eq_true length, Bool.and_true]
    exact yes (eq size (lit 52)) (by simp [length]) (walk h xs 51 data (lit 0) length rfl rfl)
  · simp only [valid,decide_eq_false length, Bool.and_false]
    exact no (eq size (lit 52)) (by simp [length]) (lit 0)
end Spelling

namespace Digits
open SExpr

def other := 4294967296

def digit (v : Nat) : Option Nat :=
  if 48 ≤ v ∧ v ≤ 57 then some (v - 48)
  else if 65 ≤ v ∧ v ≤ 70 then some (v - 55)
  else if 97 ≤ v ∧ v ≤ 102 then some (v - 87)
  else none

def number (base : Nat) : List Nat → Nat → Option Nat
  | [], x => some x
  | v :: vs, x => match digit v with
    | some d => if d < base then number base vs (x * base + d) else none
    | none => none

theorem character (c : Char) : digit c.toNat = hexDigit c := by
  have lower (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := by
    simp only [Char.le_def,Char.toNat,UInt32.le_iff_toNat_le]
  have d : c.isDigit = decide (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    rfl
  simp only [hexDigit,d,Bool.and_eq_true,decide_eq_true_eq,lower]
  unfold digit
  change _ = if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat-48)
    else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat-97+10)
    else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat-65+10) else none
  split
  · rfl
  · by_cases upper : 65 ≤ c.toNat ∧ c.toNat ≤ 70
    · have lower : ¬(97 ≤ c.toNat ∧ c.toNat ≤ 102) := by omega
      simp [upper,lower]; omega
    · simp only [upper, ↓reduceIte]
      split <;> first | rfl | (congr 1; omega)

theorem digits (base : Nat) (cs : List Char) (x : Nat) :
    number base (cs.map Char.toNat) x = readDigits base cs x := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih => cases step : hexDigit c <;> simp [number,character,step,readDigits,ih]

private theorem grows {l : List Nat} {x y : Nat} (h : number 10 l x = some y) : x ≤ y := by
  induction l generalizing x with
  | nil => simp [number] at h; omega
  | cons v vs ih =>
    simp only [number] at h
    split at h
    · split at h
      · have := ih h; omega
      · contradiction
    · contradiction

private theorem size {l : List Nat} {x y : Nat} (h : number 16 l x = some y) :
    y < (x+1) * 16^l.length := by
  induction l generalizing x with
  | nil => simp [number] at h; simp [h]
  | cons v vs ih =>
    simp only [number] at h
    split at h
    · split at h
      · rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (16^vs.length), ← Nat.mul_assoc]
        exact Nat.lt_of_lt_of_le (ih h) (Nat.mul_le_mul_right _ (by omega))
      · contradiction
    · contradiction

def acc := name "a2"
def again (i x : SExpr) := call "f1" (cons s (cons i (cons x nil)))
def initial := again (n 0) (n 0)
end Digits

namespace Decimal
open SExpr Digits

def value (xs : List Nat) := if xs.isEmpty then other else min ((number 10 xs 0).getD other) other

/-- A large decimal needs the general integer reader. The function never
silently narrows it. Leading zeros do not change this rule. -/
theorem matchesReader (cs : List Char) : value (cs.map Char.toNat) =
    if cs.isEmpty then other else min ((readDigits 10 cs 0).getD other) other := by
  simp [value, digits]

def shift := bin "+" (bin "*" (n 10) acc) byte

def entry : Def := ⟨"f0",["a0"],ifx (bin "==" len (n 0)) (n other) initial⟩
def next : Def := ⟨"f1",["a0","a1","a2"],
  ifx (bin ">=" p len) acc
    (ifx (either (bin "<" byte (n 48)) (bin ">" byte (n 57))) (n other)
    (ifx (bin ">=" shift (n 4294967344)) (n other) (again nextByte (bin "-" shift (n 48)))))⟩

abbrev Shape (ds : List Def) := findDef ds "f0" = some entry ∧ findDef ds "f1" = some next

private theorem nondigit (v : Nat) (vs : List Nat) (x : Nat) (h : v < 48 ∨ 57 < v) :
    number 10 (v::vs) x = none := by
  simp only [number, digit, show ¬(48 ≤ v ∧ v ≤ 57) by omega, ↓reduceIte]
  by_cases upper : 65 ≤ v ∧ v ≤ 70
  · simp [upper, show ¬v-55 < 10 by omega]
  · by_cases lower : 97 ≤ v ∧ v ≤ 102
    · simp [upper,lower,show ¬v-87 < 10 by omega]
    · simp [upper,lower]

private theorem walk (h : Shape ds) {xs : List Nat} (tail : List Nat)
    {e : List (String × Val)} {x y z : SExpr} {i u : Nat}
    (data : Value ds e x (.bytes xs)) (pos : Gives ds e y i) (total : Gives ds e z u)
    (fits : u < other) (drop : xs.drop i = tail) :
    Gives ds e (.call "f1" (.cons x (.cons y (.cons z .nil))))
      (min ((number 10 tail u).getD other) other) := by
  apply (Value.call (by decide) (by decide) h.2 rfl (.cons data (.cons pos (.cons total .nil))) _).mpr
  let env := [("a0",Val.bytes xs),("a1",Val.int i),("a2",Val.int u)]
  have buf : Value ds env s (.bytes xs) := .name rfl
  have length : Gives ds env len xs.length := Value.len (.cons buf .nil)
  have index : Gives ds env p i := .name rfl
  have value : Gives ds env acc u := .name rfl
  have count := congrArg List.length drop
  match tail with
  | [] =>
    simp only [List.length_drop, List.length_nil] at count
    simp only [number,Option.getD_some,Nat.min_eq_left (Nat.le_of_lt fits)]
    exact yes (ge index length) (by simp; omega) value
  | v :: vs =>
    simp only [List.length_drop, List.length_cons] at count
    refine no (ge index length) (by simp; omega) ?_
    have b := first buf index drop
    have test := oneOf (lt b (lit 48)) (gt b (lit 57))
    by_cases bad : v < 48 ∨ 57 < v
    · simp only [nondigit v vs u bad, Option.getD_none, Nat.min_self]
      exact yes test (by simpa using bad) (lit other)
    · refine no test (by simp; omega) ?_
      have sum := add (mul (lit 10) value) b
      have cont : number 10 (v::vs) u = number 10 vs (10*u+v-48) := by
        have hv : 48 ≤ v ∧ v ≤ 57 := by omega
        simp [number,digit,hv, show v-48 < 10 by omega, show u*10+(v-48)=10*u+v-48 by omega]
      rw [cont]
      by_cases big : 4294967344 ≤ 10*u+v
      · have cap : other ≤ (number 10 vs (10*u+v-48)).getD other := by
          cases path : number 10 vs (10*u+v-48) with
          | none => exact Nat.le_refl _
          | some c => exact Nat.le_trans (by unfold other; omega) (grows path)
        rw [Nat.min_eq_right cap]
        exact yes (ge sum (lit 4294967344)) (by simp [big]) (lit other)
      · exact no (ge sum (lit 4294967344)) (by simp [big])
          (walk h vs buf (add index (lit 1)) (sub sum (lit 48) (by omega))
            (by unfold other; omega) (by rw [← List.drop_drop, drop]; rfl))
termination_by tail.length

theorem answer (h : Shape ds) {xs : List Nat} (buf : Value ds e s (.bytes xs)) :
    Gives ds e request (value xs) := by
  apply (Value.call (by decide) (by decide) h.1 rfl (.cons buf .nil) _).mpr
  have data : Value ds (entry.params.zip [.bytes xs]) s (.bytes xs) := .name rfl
  have size : Gives ds (entry.params.zip [.bytes xs]) len xs.length := Value.len (.cons data .nil)
  match xs with
  | [] => exact yes (eq size (lit 0)) rfl (lit other)
  | v :: vs => exact no (eq size (lit 0)) (by simp) (walk h (v::vs) data (lit 0) (lit 0) (by decide) rfl)
end Decimal

namespace Hexadecimal
open SExpr Digits

def group (l : Nat) : Prop := l ≠ 0 ∧ l ≤ 8 ∧ l % 2 = 0
instance (l : Nat) : Decidable (group l) := by unfold group; infer_instance

def value (xs : List Nat) :=
  if group xs.length then (number 16 xs 0).getD other else other

def pack : List Nat → Nat → Nat
  | [], x => x
  | b :: bs, x => pack bs (x*256+b)

private theorem small (v d : Nat) (h : digit v = some d) : d < 16 := by
  unfold digit at h
  split at h
  · injection h; omega
  · split at h
    · injection h; omega
    · split at h
      · injection h; omega
      · contradiction

private theorem consume {c : Char} {d : Nat} (h : hexDigit c = some d) (cs : List Char) (x : Nat) :
    number 16 ((c :: cs).map Char.toNat) x = number 16 (cs.map Char.toNat) (x * 16 + d) := by
  have valid := (character c).trans h
  simp [number, valid, small _ _ valid]

private theorem asBytes (cs : List Char) (even : cs.length % 2 = 0) (x : Nat) :
    number 16 (cs.map Char.toNat) x = (_root_.readBytes cs).map (fun bs => pack bs x) := by
  match cs with
  | [] => rfl
  | [_] => contradiction
  | c :: d :: more =>
    rw [_root_.readBytes]
    cases a : hexDigit c with
    | none => simp [number,character,a]
    | some i =>
      rw [consume a]
      cases b : hexDigit d with
      | none => simp [number,character,b]
      | some j =>
        simp only [List.length_cons] at even
        rw [consume b,asBytes more (by omega), show (x*16+i)*16+j = x*256+(16*i+j) by omega]
        cases _root_.readBytes more <;> rfl
termination_by cs.length

/-- On a whole number of pairs the order agrees with the verifier's byte
reader. The caller retains the length, including any leading zeros. -/
theorem matchesReader (cs : List Char) : value (cs.map Char.toNat) =
    if group cs.length then ((_root_.readBytes cs).map (fun bs => pack bs 0)).getD other else other := by
  simp only [value,List.length_map]
  split
  · next h => rw [asBytes cs h.2.2]
  · rfl

theorem fits {l : List Nat} {u : Nat} (length : l.length ≤ 8) (h : number 16 l 0 = some u) :
    u < other := by
  have bound := Digits.size h
  simp only [Nat.zero_add,Nat.one_mul] at bound
  exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide : 0 < 16) length)

def nibble : Def := ⟨"f2",["a0"],ifx (inside s 48 57) (bin "-" s (n 48))
  (ifx (inside s 65 70) (bin "-" s (n 55)) (ifx (inside s 97 102) (bin "-" s (n 87)) (n 16)))⟩
def low := call "f2" (cons byte nil)
def next : Def := ⟨"f1",["a0","a1","a2"],ifx (bin ">=" p len) acc
  (ifx (bin "==" low (n 16)) (n other) (again nextByte (bin "+" (bin "*" (n 16) acc) low)))⟩
def entry : Def := ⟨"f0",["a0"],ifx (either (either (bin "==" len (n 0)) (bin ">" len (n 8)))
  (bin "!=" (bin "%" len (n 2)) (n 0))) (n other) initial⟩

abbrev Shape (ds : List Def) := findDef ds "f0" = some entry ∧ findDef ds "f1" = some next ∧
  findDef ds "f2" = some nibble

private theorem half (h : Shape ds) (b : Gives ds e byte i) : Gives ds e low ((digit i).getD 16) := by
  apply (Value.call (by decide) (by decide) h.2.2 rfl (.cons b .nil) _).mpr
  have v : Gives ds (nibble.params.zip [.int i]) s i := .name rfl
  unfold digit
  split
  · next h => exact yes (inRange v 48 57) (by simp [h]) (sub v (lit 48) h.1)
  · next h => refine no (inRange v 48 57) (by simp [h]) ?_
              split
              · next h => exact yes (inRange v 65 70) (by simp [h]) (sub v (lit 55) (by omega))
              · next h => refine no (inRange v 65 70) (by simp [h]) ?_
                          split
                          · next h => exact yes (inRange v 97 102) (by simp [h]) (sub v (lit 87) (by omega))
                          · next h => exact no (inRange v 97 102) (by simp [h]) (lit 16)

private theorem walk (h : Shape ds) {xs : List Nat} (tail : List Nat)
    {e : List (String × Val)} {x y z : SExpr} {i u : Nat}
    (data : Value ds e x (.bytes xs)) (pos : Gives ds e y i) (total : Gives ds e z u)
    (drop : xs.drop i = tail) : Gives ds e (.call "f1" (.cons x (.cons y (.cons z .nil))))
      ((number 16 tail u).getD other) := by
  apply (Value.call (by decide) (by decide) h.2.1 rfl (.cons data (.cons pos (.cons total .nil))) _).mpr
  let env := [("a0",Val.bytes xs),("a1",Val.int i),("a2",Val.int u)]
  have buf : Value ds env s (.bytes xs) := .name rfl
  have length : Gives ds env len xs.length := Value.len (.cons buf .nil)
  have index : Gives ds env p i := .name rfl
  have value : Gives ds env acc u := .name rfl
  have count := congrArg List.length drop
  match tail with
  | [] =>
    simp only [List.length_drop, List.length_nil] at count
    exact yes (ge index length) (by simp; omega) value
  | v :: vs =>
    simp only [List.length_drop, List.length_cons] at count
    refine no (ge index length) (by simp; omega) ?_
    have b := half h (first buf index drop)
    cases look : digit v with
    | none =>
      rw [look] at b
      simp only [number,look]
      exact yes (eq b (lit 16)) rfl (lit other)
    | some d =>
      have fits := small _ _ look
      simp only [look,Option.getD_some] at b
      simp only [number,look,fits,↓reduceIte]
      rw [Nat.mul_comm u 16]
      exact no (eq b (lit 16)) (by simp; omega)
        (walk h vs buf (add index (lit 1)) (add (mul (lit 16) value) b) (by rw [← List.drop_drop, drop]; rfl))
termination_by tail.length

private theorem parity (l : Gives ds e len i) : Gives ds e (.bin "%" len (n 2)) (i%2) :=
  Value.bin l (lit 2) (by simp [binop])

theorem answer (h : Shape ds) {xs : List Nat} (buf : Value ds e s (.bytes xs)) :
    Gives ds e request (value xs) := by
  apply (Value.call (by decide) (by decide) h.1 rfl (.cons buf .nil) _).mpr
  have data : Value ds (entry.params.zip [.bytes xs]) s (.bytes xs) := .name rfl
  have size : Gives ds (entry.params.zip [.bytes xs]) len xs.length := Value.len (.cons data .nil)
  have test := oneOf (oneOf (eq size (lit 0)) (gt size (lit 8))) (ne (parity size) (lit 0))
  unfold value
  split
  · next yesGroup =>
    unfold group at yesGroup
    exact no test (by simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]; omega)
      (walk h xs data (lit 0) (lit 0) rfl)
  · next noGroup =>
    unfold group at noGroup
    exact yes test (by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) (lit other)
end Hexadecimal

namespace Reading

/-! ## One receipt for the five orders

The selected contract has to match the decoded entry, not merely have a
matching file name. Matches are by lookup because internal helpers may
use other equations. Each proof above checks every lookup it depends on. -/

structure Choice where
  order : Bool → Contract
  shape : List Def → Prop
  check : ∀ defs, Decidable (shape defs)
  tells : Bool → State → State → Prop
  agrees : ∀ {arm ds pr initial final}, shape ds → (order arm).pre pr initial →
    (order arm).post ds initial final → tells arm initial final

def scalarOrder (bound : Nat) (result : SExpr) (arm : Bool) : Contract :=
  { arm64 := arm, args := [("a0", .bytes "a0_len"),("a0_len", .number)],
    bounds := [("a0_len",65536)], returns := some result, retRange := { hi := some bound }, stack := 256 }

def input (arm : Bool) (initial : State) :=
  (List.range (initial.reg (if arm then 1 else 6))).map fun i =>
    (initial.mem (initial.reg (if arm then 0 else 7) + i)).val

def scalar (bound : Nat) (result : SExpr) (shape : List Def → Prop)
    (check : ∀ ds, Decidable (shape ds)) (answer : List Nat → Nat)
    (correct : ∀ {ds e xs}, shape ds → Value ds e s (.bytes xs) → Gives ds e result (answer xs)) : Choice := by
  refine ⟨scalarOrder bound result, shape, check,
    fun arm st out => out.reg 0 = answer (input arm st), ?_⟩
  intro arm ds pr initial final h _ post
  have given : Value ds ((scalarOrder bound result arm).env initial) s (.bytes (input arm initial)) := by
    apply Value.name
    cases arm <;> rfl
  have got := post.2.2.2.2.1 result rfl
  exact Int.ofNat_inj.mp (Val.int.inj (got.unique (correct h given)))

def line := scalar 65536 (Line.skip (n 0)) Line.Shape (fun _ => inferInstance)
  (fun xs => xs.idxOf 10) (fun h buf => Line.answer h buf)

def decimal := scalar 4294967297 request Decimal.Shape (fun _ => inferInstance)
  Decimal.value (fun h buf => Decimal.answer h buf)

def hex := scalar 4294967297 request Hexadecimal.Shape (fun _ => inferInstance)
  Hexadecimal.value (fun h buf => Hexadecimal.answer h buf)

def spelling := scalar 2 request Spelling.Shape (fun _ => inferInstance)
  Spelling.valid (fun h buf => Spelling.answer h buf)

def cancellation := scalar 2 request Cancellation.Shape (fun _ => inferInstance)
  (fun xs => bit (Cancellation.accept xs)) (fun h buf => Cancellation.answer h buf)

theorem reports {arm : Bool} {st out : State} (h : cancellation.tells arm st out) :
    Cancellation.Reports (input arm st) (out.reg 0) := by
  change out.reg 0 = bit (Cancellation.accept (input arm st)) at h
  rw [h]
  exact Cancellation.reports _

def Meaning (q : Choice) (job : Job) (name : String) (arm : Bool) : Prop :=
  ∀ world, Linked world job.fns → ∃ pr, findProgram world name = some pr ∧
    ∀ initial, Loaded job.pieces initial → (q.order arm).clear world job.pieces initial →
      (q.order arm).pre pr initial →
      RunsPlain world ((q.order arm).perm job.pieces initial) pr (fun final =>
        (q.order arm).post job.defs initial final ∧ q.tells arm initial final) initial

theorem certify {q : Choice} {job : Job} {f : Fn} {name : String} {arm : Bool} (shape : q.shape job.defs)
    (last : job.fns.getLast? = some f) (symbol : f.name = name) (contract : f.contract = q.order arm)
    (proof : verdictAll job.pieces job.defs job.fns = none) : Meaning q job name arm := by
  intro world link
  obtain ⟨pr, found, meets⟩ := verify_all_sound world _ _ _ link proof f (List.mem_of_getLast? last)
  rw [symbol] at found
  rw [contract] at meets
  refine ⟨pr, found, ?_⟩
  intro initial loaded clear pre
  exact runsPlain_mono (fun _ post => ⟨post, q.agrees shape pre post⟩) (meets initial loaded clear pre)

def receive (q : Choice) (job : Job) (name : String) (arm : Bool) : Except String (PLift (Meaning q job name arm)) := do
  job.checkSections none
  match last : job.fns.getLast? with
  | none => throw "no entry"
  | some f =>
    letI := q.check job.defs
    if shape : q.shape job.defs then
      if header : f.name = name ∧ f.contract = q.order arm then
        if proof : verdictAll job.pieces job.defs job.fns = none then
          return ⟨certify shape last header.1 header.2 proof⟩
        else throw "proof"
      else throw "contract"
    else throw "equations"

def select : String → Option Choice
  | "line_end" => some line
  | "decimal_word" => some decimal
  | "hex_chunk" => some hex
  | "contract_spelling" => some spelling
  | "cancel_pair" => some cancellation
  | _ => none

end Reading

/-- Each line in the list describes one independent receipt. -/
def main (args : List String) : IO UInt32 := do
  let [table,arch,manifest] := args | return 2
  unless ["x86_64","arm64"].contains arch do return 2
  let tab ← IO.ofExcept (readTable (← IO.FS.readFile table))
  let entries ← IO.FS.lines manifest
  if entries.isEmpty then return 2
  let mut ok := true
  for row in entries do
    let [task,name,statement,proof] := row.splitOn "\t" | return 2
    let some q := Reading.select task | return 2
    let job ← IO.ofExcept (← Job.readPair tab statement proof)
    match Reading.receive q job name (arch == "arm64") with
    | .ok _ => IO.println s!"{task} matches"
    | .error reason =>
      ok := false
      IO.println s!"different {reason}"
  return if ok then 0 else 1

#print axioms Reading.line
#print axioms Reading.decimal
#print axioms Reading.hex
#print axioms Reading.spelling
#print axioms Reading.cancellation
#print axioms Reading.reports
#print axioms Decimal.matchesReader
#print axioms Hexadecimal.matchesReader
#print axioms Hexadecimal.fits
#print axioms Cancellation.finish
#print axioms Cancellation.impossible
#print axioms Reading.certify
#print axioms Reading.receive
