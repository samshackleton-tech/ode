import Std
import Receipt
import InLean

/-! # Five orders for reading proofs

`definitions_of` makes Lean's definitions from the text of each contract. First relate them to an independent description of the answer. Then a receipt for
each contract says that the function in a file, once `accord-verify-lean` has accepted it, gives this answer. -/

open Ode

attribute [-simp] List.getD_eq_getElem?_getD

def bit (b : Bool) : Nat := if b then 1 else 0

/-- What is left from an index on: the byte there, and the rest. -/
theorem from_ {xs : List Nat} {i : Nat} (h : ¬i ≥ xs.length) : xs.drop i = xs.getD i 0 :: xs.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem past {xs : List Nat} {i : Nat} (h : i ≥ xs.length) : xs.drop i = [] := List.drop_eq_nil_of_le h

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

definitions_of (include_str "orders/kxvoxbt2ei65x5tsnlym3ytclv5a3uwp6e7wimcwgfvtl6op6w5q.acc") "f1 contradiction f0 opposed_from"

private theorem rest (xs : List Nat) (i : Nat) : opposed_from xs i = bit (opposed (xs.drop i)) := by
  fun_induction opposed_from xs i with
  | case1 i h => rw [past h]; rfl
  | case2 i h bad =>
    rw [from_ h]
    by_cases one : i + 1 ≥ xs.length
    · rw [past one]; rfl
    · rw [from_ one, opposed]
      simp [bad.resolve_left one, bit]
  | case3 i h good ih =>
    rw [from_ h, from_ (by omega), opposed, ih]
    simp [show xs.getD i 0 + xs.getD (i + 1) 0 = 256 by omega]

theorem answer (xs : List Nat) : contradiction xs = bit (accept xs) := by
  rw [contradiction]
  match xs with
  | [] | [_] => rfl
  | a :: b :: tail =>
    rw [rest]
    change (if tail.length + 2 < 2 ∨ a + b ≥ 256 then 0 else bit (opposed tail)) = _
    by_cases h : a + b < 256
    · rw [ite_eq_right (by omega)]; simp [accept, h]
    · rw [ite_eq_left (by omega)]; simp [accept, h, bit]
end Cancellation

namespace Line
definitions_of (include_str "orders/os2qbv64m5awb6r4ezptmean4gndrcyh6vdb7l3thfbdlozhkv7a.acc") "f0 end_from"

private theorem walk (xs : List Nat) (i : Nat) (fit : i ≤ xs.length) : end_from xs i = i + (xs.drop i).idxOf 10 := by
  fun_induction end_from xs i with
  | case1 i h => rw [past h]; simp; omega
  | case2 i h lf => rw [from_ h, lf]; simp
  | case3 i h other ih => rw [from_ h, ih (by omega), List.idxOf_cons]; simp [other]; omega

/-- This is an offset, not the number of bytes to consume when LF was found. -/
theorem answer (xs : List Nat) : end_from xs 0 = xs.idxOf 10 := by
  simpa using walk xs 0 (Nat.zero_le _)
end Line

namespace Spelling

def allowed (v : Nat) := decide (97 ≤ v ∧ v ≤ 122) || decide (50 ≤ v ∧ v ≤ 55)

def digits (xs : List Nat) (k : Nat) :=
  (xs.take k).all allowed && (xs.drop k == [97] || xs.drop k == [113])

/-- Fifty-one five-bit digits followed by an a or q, with zero padding. -/
def valid (xs : List Nat) := bit (digits xs 51 && decide (xs.length = 52))

definitions_of (include_str "orders/z46yvz3hcxfzxv57mzyrwadtj4qbls2yz36ecqbn6csqifq5idsa.acc") "f1 spelling f0 letters"

private theorem walk (xs : List Nat) (length : xs.length = 52) (k i : Nat) (endAt : i + k = 51) :
    letters xs i = bit (digits (xs.drop i) k) := by
  induction k generalizing i with
  | zero =>
    rw [letters, from_ (by omega), past (show i + 1 ≥ xs.length by omega)]
    simp only [show i = 51 by omega, ↓reduceIte]
    by_cases good : xs.getD 51 0 = 97 ∨ xs.getD 51 0 = 113 <;> simp [digits, bit, good, length]
  | succ k ih =>
    rw [letters, from_ (by omega)]
    have head (v : Nat) (vs : List Nat) : digits (v :: vs) (k + 1) = (allowed v && digits vs k) := by simp [digits, Bool.and_assoc]
    simp only [show ¬i ≥ xs.length by omega, show i ≠ 51 by omega, ↓reduceIte, head, ih (i + 1) (by omega)]
    by_cases good : xs.getD i 0 ≥ 97 ∧ xs.getD i 0 ≤ 122 ∨ xs.getD i 0 ≥ 50 ∧ xs.getD i 0 ≤ 55
    · rw [ite_eq_left good, show allowed (xs.getD i 0) = true by simpa [allowed] using good, Bool.true_and]
    · rw [ite_eq_right good, show allowed (xs.getD i 0) = false by simpa [allowed] using good]; rfl

theorem answer (xs : List Nat) : spelling xs = valid xs := by
  rw [spelling, valid]
  by_cases length : xs.length = 52
  · simp [length, walk xs length 51 0 rfl]
  · simp [length, bit]
end Spelling

namespace Digits

def other := 4294967296

def digit (v : Nat) : Option Nat :=
  if 48 ≤ v ∧ v ≤ 57 then some (v - 48)
  else if 65 ≤ v ∧ v ≤ 70 then some (v - 55)
  else if 97 ≤ v ∧ v ≤ 102 then some (v - 87)
  else none

def readCodes (base : Nat) : List Nat → Nat → Option Nat
  | [], x => some x
  | v :: vs, x => match digit v with
    | some d => if d < base then readCodes base vs (x * base + d) else none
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

theorem codes (base : Nat) (cs : List Char) (x : Nat) :
    readCodes base (cs.map Char.toNat) x = readDigits base cs x := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih => cases step : hexDigit c <;> simp [readCodes, character, step, readDigits, ih]

private theorem grows {l : List Nat} {x y : Nat} (h : readCodes 10 l x = some y) : x ≤ y := by
  induction l generalizing x with
  | nil => simp [readCodes] at h; omega
  | cons v vs ih =>
    simp only [readCodes] at h
    split at h
    · split at h
      · have := ih h; omega
      · contradiction
    · contradiction

private theorem size {l : List Nat} {x y : Nat} (h : readCodes 16 l x = some y) :
    y < (x+1) * 16^l.length := by
  induction l generalizing x with
  | nil => simp [readCodes] at h; simp [h]
  | cons v vs ih =>
    simp only [readCodes] at h
    split at h
    · split at h
      · rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (16^vs.length), ← Nat.mul_assoc]
        exact Nat.lt_of_lt_of_le (ih h) (Nat.mul_le_mul_right _ (by omega))
      · contradiction
    · contradiction

end Digits

namespace Decimal
open Digits

def value (xs : List Nat) := if xs.isEmpty then other else min ((readCodes 10 xs 0).getD other) other

/-- A large decimal needs the general integer reader. The function never
silently narrows it. Leading zeros do not change this rule. -/
theorem matchesReader (cs : List Char) : value (cs.map Char.toNat) =
    if cs.isEmpty then other else min ((readDigits 10 cs 0).getD other) other := by
  simp [value, codes]

private theorem nondigit (v : Nat) (vs : List Nat) (x : Nat) (h : v < 48 ∨ 57 < v) :
    readCodes 10 (v::vs) x = none := by
  simp only [readCodes, digit, show ¬(48 ≤ v ∧ v ≤ 57) by omega, ↓reduceIte]
  by_cases upper : 65 ≤ v ∧ v ≤ 70
  · simp [upper, show ¬v-55 < 10 by omega]
  · by_cases lower : 97 ≤ v ∧ v ≤ 102
    · simp [upper,lower,show ¬v-87 < 10 by omega]
    · simp [upper,lower]

private theorem next {v : Nat} (h : 48 ≤ v ∧ v ≤ 57) (vs : List Nat) (x : Nat) : readCodes 10 (v :: vs) x = readCodes 10 vs (10 * x + v - 48) := by
  simp [readCodes, digit, h, show v - 48 < 10 by omega, show x * 10 + (v - 48) = 10 * x + v - 48 by omega]

definitions_of (include_str "orders/uux4g6ywjmzsy25sl5wq7i3z7dcbt226buhxmmooswvgbgiz7pca.acc") "f1 number f0 decimal"

private theorem walk (xs : List Nat) (i u : Nat) (fits : u < other) :
    decimal xs i u = min ((readCodes 10 (xs.drop i) u).getD other) other := by
  fun_induction decimal xs i u with
  | case1 i u h => rw [past h, readCodes, Option.getD_some, Nat.min_eq_left (Nat.le_of_lt fits)]
  | case2 i u h bad => rw [from_ h, nondigit _ _ _ (by omega)]; rfl
  | case3 i u h good big =>
    rw [from_ h, next (by omega)]
    refine (Nat.min_eq_right ?_).symm
    cases path : readCodes 10 (xs.drop (i + 1)) (10 * u + xs.getD i 0 - 48) with
    | none => exact Nat.le_refl _
    | some c => exact Nat.le_trans (by omega) (grows path)
  | case4 i u h good small ih =>
    rw [from_ h, next (by omega), ih (by unfold other; omega)]

theorem answer (xs : List Nat) : number xs = value xs := by
  rw [number, value]
  cases xs with
  | nil => rfl
  | cons v vs => simp [walk (v :: vs) 0 0 (by decide)]
end Decimal

namespace Hexadecimal
open Digits

def group (l : Nat) : Prop := l ≠ 0 ∧ l ≤ 8 ∧ l % 2 = 0
instance (l : Nat) : Decidable (group l) := by unfold group; infer_instance

def value (xs : List Nat) :=
  if group xs.length then (readCodes 16 xs 0).getD other else other

/-- Bytes written as two hexadecimal digits each. -/
def readBytes : List Char → Option (List Nat)
  | [] => some []
  | [_] => none
  | a :: b :: more =>
    match hexDigit a, hexDigit b, readBytes more with
    | some x, some y, some rest => some ((16 * x + y) :: rest)
    | _, _, _ => none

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
    readCodes 16 ((c :: cs).map Char.toNat) x = readCodes 16 (cs.map Char.toNat) (x * 16 + d) := by
  have valid := (character c).trans h
  simp [readCodes, valid, small _ _ valid]

private theorem asBytes (cs : List Char) (even : cs.length % 2 = 0) (x : Nat) :
    readCodes 16 (cs.map Char.toNat) x = (readBytes cs).map (fun bs => pack bs x) := by
  match cs with
  | [] => rfl
  | [_] => contradiction
  | c :: d :: more =>
    rw [readBytes]
    cases a : hexDigit c with
    | none => simp [readCodes,character,a]
    | some i =>
      rw [consume a]
      cases b : hexDigit d with
      | none => simp [readCodes,character,b]
      | some j =>
        simp only [List.length_cons] at even
        rw [consume b,asBytes more (by omega), show (x*16+i)*16+j = x*256+(16*i+j) by omega]
        cases readBytes more <;> rfl
termination_by cs.length

/-- On a whole number of pairs the number is that of the bytes they write,
the first the highest. The caller retains the length, including any leading zeros. -/
theorem matchesReader (cs : List Char) : value (cs.map Char.toNat) =
    if group cs.length then ((readBytes cs).map (fun bs => pack bs 0)).getD other else other := by
  simp only [value,List.length_map]
  split
  · next h => rw [asBytes cs h.2.2]
  · rfl

theorem fits {l : List Nat} {u : Nat} (length : l.length ≤ 8) (h : readCodes 16 l 0 = some u) :
    u < other := by
  have bound := Digits.size h
  simp only [Nat.zero_add,Nat.one_mul] at bound
  exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide : 0 < 16) length)

definitions_of (include_str "orders/d2yhc7cwos47grqumyowhcn2i5hoec4bmxrgmyl4btwkdwvvpjiq.acc") "f2 octets f1 digits f0 nibble"

private theorem half (v : Nat) : nibble v = (digit v).getD 16 := by
  unfold nibble digit
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

private theorem walk (xs : List Nat) (i u : Nat) : digits xs i u = (readCodes 16 (xs.drop i) u).getD other := by
  fun_induction digits xs i u with
  | case1 i u h => rw [past h]; rfl
  | case2 i u h bad =>
    rw [from_ h, readCodes]
    rw [half] at bad
    cases look : digit (xs.getD i 0) with
    | none => rfl
    | some d => have := small _ _ look; simp [look] at bad; omega
  | case3 i u h good ih =>
    rw [from_ h, readCodes, ih]
    rw [half] at good ⊢
    cases look : digit (xs.getD i 0) with
    | none => simp [look] at good
    | some d => simp [small _ _ look, Nat.mul_comm]

theorem answer (xs : List Nat) : octets xs = value xs := by
  rw [octets, value, walk]
  by_cases h : group xs.length
  · rw [ite_eq_left h]; unfold group at h; rw [ite_eq_right (by omega)]; rfl
  · rw [ite_eq_right h]; unfold group at h; rw [ite_eq_left (by omega)]; rfl
end Hexadecimal

namespace Reading
open InLean (Is cons_ nil_ name_ num_)

/-! ## A receipt for each of the five orders -/

/-- The bytes that a call is about. -/
def input (arm : Bool) (s : State) : List Nat :=
  (List.range (s.reg (if arm then 1 else 6))).map fun i => (s.mem (s.reg (if arm then 0 else 7) + i)).val

/-- The function returns this number of the bytes that the call is about. -/
def Returns (answer : List Nat → Nat) (arm : Bool) (s s' : State) : Prop := s'.reg 0 = answer (input arm s)

def line_end := Receipt.function Line.order Line.text (Returns (·.idxOf 10)) fun {arm _ _ _} _ post =>
  (Receipt.returns post rfl (Is.of_value fun _ => Line.f0.said _ _ (by cases arm <;> exact cons_ (name_ rfl) (cons_ (num_ rfl) nil_)))).trans (Line.answer _)
def decimal_word := Receipt.function Decimal.order Decimal.text (Returns Decimal.value) fun {arm _ _ _} _ post =>
  (Receipt.returns post rfl (Is.of_value fun _ => Decimal.f1.said _ (by cases arm <;> exact cons_ (name_ rfl) nil_))).trans (Decimal.answer _)
def hex_chunk := Receipt.function Hexadecimal.order Hexadecimal.text (Returns Hexadecimal.value) fun {arm _ _ _} _ post =>
  (Receipt.returns post rfl (Is.of_value fun _ => Hexadecimal.f2.said _ (by cases arm <;> exact cons_ (name_ rfl) nil_))).trans (Hexadecimal.answer _)
def contract_spelling := Receipt.function Spelling.order Spelling.text (Returns Spelling.valid) fun {arm _ _ _} _ post =>
  (Receipt.returns post rfl (Is.of_value fun _ => Spelling.f1.said _ (by cases arm <;> exact cons_ (name_ rfl) nil_))).trans (Spelling.answer _)
def cancel_pair := Receipt.function Cancellation.order Cancellation.text (Returns fun xs => bit (Cancellation.accept xs)) fun {arm _ _ _} _ post =>
  (Receipt.returns post rfl (Is.of_value fun _ => Cancellation.f1.said _ (by cases arm <;> exact cons_ (name_ rfl) nil_))).trans (Cancellation.answer _)

end Reading

#print axioms Decimal.matchesReader
#print axioms Hexadecimal.matchesReader
#print axioms Hexadecimal.fits
#print axioms Cancellation.reports
#print axioms Cancellation.finish
#print axioms Cancellation.impossible
receipts Reading.line_end, Reading.decimal_word, Reading.hex_chunk, Reading.contract_spelling, Reading.cancel_pair
