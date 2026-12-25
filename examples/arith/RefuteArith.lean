import InLean
import Arithmetic

/-!
# Mathematical model of raw-byte arithmetic refutation checking (Part 1: Exact 126-bit Arithmetic)

Standalone pure-Lean proof that the 126-bit biased signed operations (`s126Add`,
`s126Mul`, `s126Div`, backed by MSB-first binary shift-add multiplication `mul126Loop`
and binary restoring division `div126Loop`) agree with exact mathematical `Int`
arithmetic (`+`, `*`, Euclidean floor division `/` on constants, exact division on
coefficients) whenever they return a nonzero code.
-/

namespace RefuteMath
open Ode.Arithmetic

macro "W64" : term => `((18446744073709551616 : Nat))
macro "W62" : term => `((4611686018427387904 : Nat))
macro "W63" : term => `((9223372036854775808 : Nat))
macro "B125" : term => `((42535295865117307932921825928971026432 : Nat))
macro "B126" : term => `((85070591730234615865843651857942052864 : Nat))
macro "B127" : term => `((170141183460469231731687303715884105728 : Nat))
macro "B126x3" : term => `((255211775190703847597530955573826158592 : Nat))

/-- Byte `p` of the text, or 0 behind its end. -/
macro "byteAt " s:term:max ppSpace p:term:max : term => `(List.getD $s $p 0)

/-! ## Lines, words and digits

These are the definitions that `parseGiven` and `parseProof` use. The contract has the same: `definitions_of` below compares them. -/

/-- Where the line of byte `p` ends: at the next new line (10), or at the end of the text. -/
def lfAt (s : List Nat) (p : Nat) : Nat :=
  if p ≥ s.length then s.length
  else if byteAt s p = 10 then p
  else lfAt s (p + 1)
termination_by s.length - p

/-- The same without a carriage return (13) before the new line. -/
def lineCend (s : List Nat) (p : Nat) : Nat :=
  let lf := lfAt s p
  if lf < s.length ∧ lf > p ∧ byteAt s (lf - 1) = 13 then lf - 1 else lf

/-- Where the next line begins. -/
def lineNext (s : List Nat) (p : Nat) : Nat :=
  let lf := lfAt s p
  if lf < s.length then lf + 1 else s.length

/-- Every byte from `p` to `cend` can be printed. -/
def lineAsciiOk (s : List Nat) (p cend : Nat) : Nat :=
  if p ≥ cend ∨ p ≥ s.length then 1
  else if byteAt s p < 32 ∨ byteAt s p ≥ 127 then 0
  else lineAsciiOk s (p + 1) cend
termination_by cend - p

/-- The first byte from `p` on that is no space (32), or `cend`. -/
def skipSp (s : List Nat) (p cend : Nat) : Nat :=
  if p ≥ cend ∨ p ≥ s.length then cend
  else if byteAt s p = 32 then skipSp s (p + 1) cend
  else p
termination_by cend - p

/-- The first space from `p` on, or `cend`. -/
def tokEnd (s : List Nat) (p cend : Nat) : Nat :=
  if p ≥ cend ∨ p ≥ s.length then cend
  else if byteAt s p = 32 then p
  else tokEnd s (p + 1) cend
termination_by cend - p

/-- What a decimal digit stands for, or 10 if it is none. -/
def decDigit (c : Nat) : Nat := if 48 ≤ c ∧ c ≤ 57 then c - 48 else 10

/-- What a hexadecimal digit stands for, or 16 if it is none. -/
def hexDigitVal (c : Nat) : Nat :=
  if 48 ≤ c ∧ c ≤ 57 then c - 48
  else if 65 ≤ c ∧ c ≤ 70 then c - 55
  else if 97 ≤ c ∧ c ≤ 102 then c - 87
  else 16

/-! ## What the contract says -/

definitions_of (include_str "refute_check.acc")
  "f3 lfAt f2 lineCend f4 lineNext f5 skipSp f6 tokEnd f7 qLineValid f12 decDigit f11 decMag f10 parseNat126 f9 sFieldScan f13 sFieldsCount f8 sLineValid f19 hexDigitVal f18 hexMag f17 parseRmag f16 parseS126 f15 rFieldsCount f14 rLineCols f22 rFieldsEq f21 rLinesEq f20 rowInGiven f23 lineAsciiOk f1 proofScan f26 nthNbLine f27 sLineField f30 mul126Loop f29 mulHigh f31 mulLow f28 s126MulW f33 s126Add f32 addWord f37 div126Loop f36 quotientHigh f38 quotientLow f39 restHigh f40 restLow f35 s126DivNegW f34 s126DivW f42 rFieldScan f41 rLineCol f25 evalColW f44 rowUsedAfter f43 checkSinksCol f24 checkCols f45 givenValid f0 refutesBytes"

def decode (c : Nat) : Int := (c : Int) - (B126 : Int)
def ValidCode (c : Nat) : Prop := 0 < c ∧ c < B127

theorem b125_pos : 0 < B125 := by decide
theorem b125_pow : B125 = 2 ^ 125 := by decide
theorem b126_eq : B126 = 2 * B125 := by decide
theorem b126_pow : B126 = 2 ^ 126 := by decide
theorem b126_w : B126 = W62 * W64 := by decide
theorem b127_eq : B127 = 2 * B126 := by decide
theorem b126x3_eq : B126x3 = 3 * B126 := by decide

/-- Split `x / 2^(125-k)` by its top bit `x / 2^125` and shifted tail `2*(x % 2^125)`. -/
private theorem div_pow_split (x k : Nat) (hk : k ≤ 125) :
    x / 2 ^ (125 - k) = (x / B125) * 2 ^ k + (2 * (x % B125)) / 2 ^ (126 - k) := by
  have hpos : 0 < 2 ^ (125 - k) := Nat.pow_pos (by omega)
  have h126 : 126 - k = (125 - k) + 1 := by omega
  have htail : (2 * (x % B125)) / 2 ^ (126 - k) = (x % B125) / 2 ^ (125 - k) := by
    rw [h126, Nat.pow_succ, Nat.mul_comm (2 ^ (125 - k)) 2,
        Nat.mul_div_mul_left _ _ (by omega : 0 < 2)]
  rw [htail]
  have hdecomp : x = 2 ^ (125 - k) * ((x / B125) * 2 ^ k) + x % B125 := by
    have hmul : 2 ^ (125 - k) * 2 ^ k = B125 := by
      rw [← Nat.pow_add, show (125 - k) + k = 125 by omega, b125_pow]
    calc x = B125 * (x / B125) + x % B125 := (Nat.div_add_mod x B125).symm
      _ = (2 ^ (125 - k) * 2 ^ k) * (x / B125) + x % B125 := by rw [hmul]
      _ = 2 ^ (125 - k) * ((x / B125) * 2 ^ k) + x % B125 := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ k) (x / B125)]
  calc x / 2 ^ (125 - k)
      = (2 ^ (125 - k) * ((x / B125) * 2 ^ k) + x % B125) / 2 ^ (125 - k) := congrArg (· / 2 ^ (125 - k)) hdecomp
    _ = (x / B125) * 2 ^ k + (x % B125) / 2 ^ (125 - k) := Nat.mul_add_div hpos _ _

theorem mul126Loop_spec (a b acc k : Nat) (hk : k ≤ 126) (hb : b < B126) (hacc : acc < B126)
    (hres : mul126Loop a b acc k < B126) :
    mul126Loop a b acc k = acc * 2 ^ k + a * (b / 2 ^ (126 - k)) := by
  induction k generalizing b acc with
  | zero =>
    have hb0 : b / 2 ^ 126 = 0 := Nat.div_eq_of_lt (by rw [← b126_pow]; exact hb)
    simp [mul126Loop, hb0]
  | succ k ih =>
    rw [mul126Loop, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel] at hres ⊢
    by_cases hbig : acc ≥ B125
    · simp [hbig] at hres
    · simp only [hbig, ↓reduceIte] at hres ⊢
      have hmod_lt : b % B125 < B125 := Nat.mod_lt b b125_pos
      have hnb_lt : 2 * (b % B125) < B126 := by rw [b126_eq]; omega
      have hdiv_lt : b / B125 < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← b126_eq]; exact hb)
      have hsplit := div_pow_split b k (by omega)
      have h125 : 126 - (k + 1) = 125 - k := by omega
      by_cases h1 : b / B125 = 1
      · simp only [h1, ↓reduceIte] at hres ⊢
        by_cases hov : 2 * acc + a ≥ B126
        · simp [hov] at hres
        · simp only [hov, ↓reduceIte] at hres ⊢
          have ih' := ih (2 * (b % B125)) (2 * acc + a) (by omega) hnb_lt (by omega) hres
          rw [ih', h125, hsplit, h1, Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.pow_succ]
          have h2 : 2 * acc * 2 ^ k = acc * (2 ^ k * 2) := by
            rw [Nat.mul_assoc, Nat.mul_comm 2 (acc * 2 ^ k), Nat.mul_assoc]
          omega
      · simp only [h1, ↓reduceIte] at hres ⊢
        have h0 : b / B125 = 0 := Nat.eq_zero_of_le_zero (by omega)
        have ih' := ih (2 * (b % B125)) (2 * acc) (by omega) hnb_lt (by rw [b126_eq]; omega) hres
        rw [ih', h125, hsplit, h0, Nat.zero_mul, Nat.zero_add, Nat.pow_succ]
        have h2 : 2 * acc * 2 ^ k = acc * (2 ^ k * 2) := by
          rw [Nat.mul_assoc, Nat.mul_comm 2 (acc * 2 ^ k), Nat.mul_assoc]
        omega

theorem mul126_exact (a b : Nat) (hb : b < B126) (hres : mul126Loop a b 0 126 < B126) :
    mul126Loop a b 0 126 = a * b := by
  have h := mul126Loop_spec a b 0 126 (Nat.le_refl _) hb (by decide) hres
  simpa using h

theorem div126Loop_spec (x d q r k : Nat) (hk : k ≤ 126) (hd : 0 < d) (hx : x < B126)
    (hr : r < d) (hq : q * 2 ^ k + (r * 2 ^ k + x / 2 ^ (126 - k)) / d < B126) :
    div126Loop x d q r k 0 = q * 2 ^ k + (r * 2 ^ k + x / 2 ^ (126 - k)) / d ∧
    div126Loop x d q r k 1 = (r * 2 ^ k + x / 2 ^ (126 - k)) % d := by
  induction k generalizing x q r with
  | zero =>
    have hx0 : x / 2 ^ 126 = 0 := Nat.div_eq_of_lt (by rw [← b126_pow]; exact hx)
    simp [div126Loop, hx0, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
  | succ k ih =>
    have hmod_lt : x % B125 < B125 := Nat.mod_lt x b125_pos
    have hnx_lt : 2 * (x % B125) < B126 := by rw [b126_eq]; omega
    have hbit_lt : x / B125 < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← b126_eq]; exact hx)
    have h125 : 126 - (k + 1) = 125 - k := by omega
    have hx_split := div_pow_split x k (by omega)
    have hnum_eq : r * 2 ^ (k + 1) + x / 2 ^ (126 - (k + 1)) =
        (2 * r + x / B125) * 2 ^ k + (2 * (x % B125)) / 2 ^ (126 - k) := by
      rw [h125, hx_split, Nat.pow_succ, Nat.add_mul]
      have hr2 : r * (2 ^ k * 2) = 2 * r * 2 ^ k := by
        rw [Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm r 2]
      omega
    have hq_lt : 2 * q < B126 := by
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hmul : 2 * q ≤ (2 * q) * 2 ^ k := Nat.le_mul_of_pos_right _ h2k
      have hpow_eq : q * 2 ^ (k + 1) = (2 * q) * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm q 2]
      rw [hpow_eq] at hq
      exact Nat.lt_of_le_of_lt hmul (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hq)
    have hq_mod : (2 * q) % B126 = 2 * q := Nat.mod_eq_of_lt hq_lt
    unfold div126Loop
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hq_mod]
    by_cases hge : 2 * r + x / B125 ≥ d
    · simp only [hge, ↓reduceIte]
      have hnr_lt : 2 * r + x / B125 - d < d := by omega
      have hsplit_num : (2 * r + x / B125) * 2 ^ k + (2 * (x % B125)) / 2 ^ (126 - k) =
          d * 2 ^ k + ((2 * r + x / B125 - d) * 2 ^ k + (2 * (x % B125)) / 2 ^ (126 - k)) := by
        have hsub : 2 * r + x / B125 = d + (2 * r + x / B125 - d) := by omega
        calc (2 * r + x / B125) * 2 ^ k + _
            = (d + (2 * r + x / B125 - d)) * 2 ^ k + _ := by rw [← hsub]
          _ = d * 2 ^ k + ((2 * r + x / B125 - d) * 2 ^ k + _) := by rw [Nat.add_mul, Nat.add_assoc]
      have hdiv_step : (r * 2 ^ (k + 1) + x / 2 ^ (126 - (k + 1))) / d =
          2 ^ k + ((2 * r + x / B125 - d) * 2 ^ k + (2 * (x % B125)) / 2 ^ (126 - k)) / d := by
        rw [hnum_eq, hsplit_num, Nat.mul_add_div hd]
      have hmod_step : (r * 2 ^ (k + 1) + x / 2 ^ (126 - (k + 1))) % d =
          ((2 * r + x / B125 - d) * 2 ^ k + (2 * (x % B125)) / 2 ^ (126 - k)) % d := by
        rw [hnum_eq, hsplit_num, Nat.mul_add_mod]
      have hq_shift : q * 2 ^ (k + 1) + 2 ^ k = (2 * q + 1) * 2 ^ k := by
        rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul]
        have : q * (2 ^ k * 2) = 2 * q * 2 ^ k := by
          rw [Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm q 2]
        omega
      have hq' : (2 * q + 1) * 2 ^ k +
          ((2 * r + x / B125 - d) * 2 ^ k + (2 * (x % B125)) / 2 ^ (126 - k)) / d < B126 := by
        rw [hdiv_step] at hq; omega
      have ⟨ih0, ih1⟩ := ih (2 * (x % B125)) (2 * q + 1) (2 * r + x / B125 - d) (by omega) hnx_lt hnr_lt hq'
      refine ⟨?_, ?_⟩
      · rw [ih0, hdiv_step]; omega
      · rw [ih1, hmod_step]
    · simp only [hge, ↓reduceIte]
      have hnr_lt : 2 * r + x / B125 < d := by omega
      have hq_shift : q * 2 ^ (k + 1) = (2 * q) * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm q 2]
      have hq' : (2 * q) * 2 ^ k +
          ((2 * r + x / B125) * 2 ^ k + (2 * (x % B125)) / 2 ^ (126 - k)) / d < B126 := by
        rw [hnum_eq] at hq; rw [← hq_shift]; exact hq
      have ⟨ih0, ih1⟩ := ih (2 * (x % B125)) (2 * q) (2 * r + x / B125) (by omega) hnx_lt hnr_lt hq'
      refine ⟨?_, ?_⟩
      · rw [ih0, hnum_eq, hq_shift]
      · rw [ih1, hnum_eq]

theorem div126_exact (x d : Nat) (hd : 0 < d) (hx : x < B126) :
    div126Loop x d 0 0 126 0 = x / d ∧ div126Loop x d 0 0 126 1 = x % d := by
  have hlt : x / d < B126 := Nat.lt_of_le_of_lt (Nat.div_le_self x d) hx
  have h := div126Loop_spec x d 0 0 126 (Nat.le_refl _) hd hx hd (by simpa using hlt)
  simpa using h

theorem s126Add_sound {x y : Nat} (hne : s126Add x y ≠ 0) :
    ValidCode x ∧ ValidCode y ∧ ValidCode (s126Add x y) ∧
    decode (s126Add x y) = decode x + decode y := by
  unfold s126Add at hne ⊢
  split at hne
  · contradiction
  · split at hne
    · contradiction
    · split at hne
      · contradiction
      · rename_i h1 h2 h3
        simp only [h1, h2, h3, ↓reduceIte]
        have hx : ValidCode x := by unfold ValidCode; omega
        have hy : ValidCode y := by unfold ValidCode; omega
        have hz : ValidCode (x + y - B126) := by
          unfold ValidCode; have := b127_eq; have := b126x3_eq; omega
        refine ⟨hx, hy, hz, ?_⟩
        unfold decode; omega

/-- The sum in two words of 64 bits. -/
theorem addWord_eq (x y : Nat) : addWord x y 0 * W64 + addWord x y 1 = s126Add x y := Nat.div_add_mod' _ _

def s126Mul (a x : Nat) : Nat := s126MulW a x 0 * W64 + s126MulW a x 1

private theorem mul_recomb_pos (m : Nat) :
    (W62 + m / W64) * W64 + m % W64 = B126 + m := by
  have hdm := Nat.div_add_mod m W64
  rw [Nat.add_mul, ← b126_w, Nat.mul_comm (m / W64) W64]; omega

private theorem lt_b126_of_div_lt (m : Nat) (h : m / W64 < W62) : m < B126 := by
  have hdm := Nat.div_add_mod m W64
  have hmod := Nat.mod_lt m (show 0 < W64 by decide)
  have hle : (m / W64 + 1) * W64 ≤ W62 * W64 := Nat.mul_le_mul_right W64 h
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (m / W64) W64] at hle
  rw [b126_w]; omega

private theorem mul_recomb_neg (m : Nat) (h : m / W64 < W62) :
    (if m % W64 = 0 then W62 - m / W64 else W62 - 1 - m / W64) * W64 +
    (if m % W64 = 0 then 0 else W64 - m % W64) = B126 - m := by
  have hdm := Nat.div_add_mod m W64
  have hw64 : 0 < W64 := by decide
  have hmod := Nat.mod_lt m hw64
  have hm_lt := lt_b126_of_div_lt m h
  by_cases hml : m % W64 = 0
  · simp only [hml, ↓reduceIte, Nat.add_zero]
    have hm_eq : m = (m / W64) * W64 := by rw [Nat.mul_comm]; omega
    rw [Nat.sub_mul, ← b126_w, ← hm_eq]
  · simp only [hml, ↓reduceIte]
    have h4 : (m / W64 + 1) * W64 ≤ B126 := by
      rw [b126_w]; exact Nat.mul_le_mul_right W64 h
    have hstep : (W62 - 1 - m / W64) * W64 + W64 = B126 - (m / W64) * W64 := by
      have hsub : (W62 - 1 - m / W64) + 1 = W62 - m / W64 := by omega
      calc (W62 - 1 - m / W64) * W64 + W64
          = ((W62 - 1 - m / W64) + 1) * W64 := by rw [Nat.add_mul, Nat.one_mul]
        _ = (W62 - m / W64) * W64 := by rw [hsub]
        _ = B126 - (m / W64) * W64 := by rw [Nat.sub_mul, ← b126_w]
    have hm_eq : (m / W64) * W64 + m % W64 = m := by rw [Nat.mul_comm]; exact hdm
    have hle1 : (m / W64) * W64 + W64 ≤ B126 := by
      rw [Nat.add_mul, Nat.one_mul] at h4; exact h4
    have hstep2 : (W62 - 1 - m / W64) * W64 = B126 - (m / W64) * W64 - W64 := by
      have : ∀ a b : Nat, a + W64 = b → a = b - W64 := fun a b h => by omega
      exact this _ _ hstep
    rw [hstep2]
    omega

private theorem recomb_neg_floor (q : Nat) (h : q / W64 < W62) :
    (W62 - 1 - q / W64) * W64 + (W64 - 1 - q % W64) = B126 - 1 - q := by
  have hdm := Nat.div_add_mod q W64
  have hw64 : 0 < W64 := by decide
  have hmod := Nat.mod_lt q hw64
  have h4 : (q / W64 + 1) * W64 ≤ B126 := by
    rw [b126_w]; exact Nat.mul_le_mul_right W64 h
  have hstep : (W62 - 1 - q / W64) * W64 + W64 = B126 - (q / W64) * W64 := by
    have hsub : (W62 - 1 - q / W64) + 1 = W62 - q / W64 := by omega
    calc (W62 - 1 - q / W64) * W64 + W64
        = ((W62 - 1 - q / W64) + 1) * W64 := by rw [Nat.add_mul, Nat.one_mul]
      _ = (W62 - q / W64) * W64 := by rw [hsub]
      _ = B126 - (q / W64) * W64 := by rw [Nat.sub_mul, ← b126_w]
  have hq_eq : (q / W64) * W64 + q % W64 = q := by rw [Nat.mul_comm]; exact hdm
  have hle1 : (q / W64) * W64 + W64 ≤ B126 := by
    rw [Nat.add_mul, Nat.one_mul] at h4; exact h4
  have hstep2 : (W62 - 1 - q / W64) * W64 = B126 - (q / W64) * W64 - W64 := by
    have : ∀ a b : Nat, a + W64 = b → a = b - W64 := fun a b h => by omega
    exact this _ _ hstep
  rw [hstep2]
  omega

theorem s126Mul_eq_direct (a x : Nat) :
    s126Mul a x =
      if a = 0 ∨ a ≥ B126 ∨ x = 0 ∨ x ≥ B127 then 0
      else if x ≥ B126 then
        let m := mul126Loop a (x - B126) 0 126
        if m / W64 ≥ W62 then 0 else B126 + m
      else
        let m := mul126Loop a (B126 - x) 0 126
        if m / W64 ≥ W62 then 0 else B126 - m := by
  unfold s126Mul s126MulW mulHigh mulLow
  by_cases hbad : a = 0 ∨ a ≥ B126 ∨ x = 0 ∨ x ≥ B127
  · simp [hbad]
  · simp only [hbad, ↓reduceIte]
    by_cases hpos : x ≥ B126
    · simp only [hpos, ↓reduceIte]
      by_cases hov : mul126Loop a (x - B126) 0 126 / W64 ≥ W62
      · simp [hov]
      · simp only [hov, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
        exact mul_recomb_pos _
    · simp only [hpos, ↓reduceIte]
      by_cases hov : mul126Loop a (B126 - x) 0 126 / W64 ≥ W62
      · simp [hov]
      · simp only [hov, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
        exact mul_recomb_neg _ (by omega)

theorem s126Mul_sound {a x : Nat} (hne : s126Mul a x ≠ 0) :
    0 < a ∧ a < B126 ∧ ValidCode x ∧ ValidCode (s126Mul a x) ∧
    decode (s126Mul a x) = (a : Int) * decode x := by
  rw [s126Mul_eq_direct] at hne ⊢
  by_cases hbad : a = 0 ∨ a ≥ B126 ∨ x = 0 ∨ x ≥ B127
  · simp [hbad] at hne
  · simp only [hbad, ↓reduceIte] at hne ⊢
    have ha : 0 < a ∧ a < B126 := by omega
    have hx : ValidCode x := by unfold ValidCode; omega
    by_cases hpos : x ≥ B126
    · simp only [hpos, ↓reduceIte] at hne ⊢
      by_cases hov : mul126Loop a (x - B126) 0 126 / W64 ≥ W62
      · simp [hov] at hne
      · simp only [hov, ↓reduceIte] at hne ⊢
        have hm_lt := lt_b126_of_div_lt _ (by omega : mul126Loop a (x - B126) 0 126 / W64 < W62)
        have hm_eq := mul126_exact a (x - B126) (by have := b127_eq; omega) hm_lt
        refine ⟨ha.1, ha.2, hx, ⟨by omega, by have := b127_eq; omega⟩, ?_⟩
        unfold decode
        rw [hm_eq, Int.natCast_add, Int.natCast_mul, Int.ofNat_sub hpos]; omega
    · simp only [hpos, ↓reduceIte] at hne ⊢
      by_cases hov : mul126Loop a (B126 - x) 0 126 / W64 ≥ W62
      · simp [hov] at hne
      · simp only [hov, ↓reduceIte] at hne ⊢
        have hm_lt := lt_b126_of_div_lt _ (by omega : mul126Loop a (B126 - x) 0 126 / W64 < W62)
        have hm_eq := mul126_exact a (B126 - x) (by omega) hm_lt
        refine ⟨ha.1, ha.2, hx, ⟨by omega, by have := b127_eq; omega⟩, ?_⟩
        unfold decode
        rw [Int.ofNat_sub (Nat.le_of_lt hm_lt), hm_eq, Int.natCast_mul, Int.ofNat_sub (by omega : x ≤ B126)]
        rw [Int.mul_sub, Int.mul_sub]; omega

def s126Div (x d floorMode : Nat) : Nat :=
  s126DivW x d floorMode 0 * W64 + s126DivW x d floorMode 1

theorem s126Div_eq_direct (x d floorMode : Nat) :
    s126Div x d floorMode =
      if x = 0 ∨ x ≥ B127 ∨ d = 0 ∨ d ≥ B126 then 0
      else if x ≥ B126 then
        let q := div126Loop (x - B126) d 0 0 126 0
        let r := div126Loop (x - B126) d 0 0 126 1
        if q / W64 ≥ W62 then 0
        else if floorMode = 0 ∧ (r / W64 ≠ 0 ∨ r % W64 ≠ 0) then 0
        else B126 + q
      else
        let q := div126Loop (B126 - x) d 0 0 126 0
        let r := div126Loop (B126 - x) d 0 0 126 1
        if q / W64 ≥ W62 then 0
        else if r / W64 = 0 ∧ r % W64 = 0 then B126 - q
        else if floorMode = 0 then 0
        else if q / W64 = W62 - 1 ∧ q % W64 = W64 - 1 then 0
        else B126 - 1 - q := by
  unfold s126Div s126DivW s126DivNegW quotientHigh quotientLow restHigh restLow
  by_cases hbad : x = 0 ∨ x ≥ B127 ∨ d = 0 ∨ d ≥ B126
  · simp [hbad]
  · simp only [hbad, ↓reduceIte]
    by_cases hpos : x ≥ B126
    · simp only [hpos, ↓reduceIte]
      by_cases hq : div126Loop (x - B126) d 0 0 126 0 / W64 ≥ W62
      · simp [hq]
      · simp only [hq, ↓reduceIte]
        by_cases hr : floorMode = 0 ∧ (div126Loop (x - B126) d 0 0 126 1 / W64 ≠ 0 ∨ div126Loop (x - B126) d 0 0 126 1 % W64 ≠ 0)
        · have h1 : ∀ {α} (a b : α), (if floorMode = 0 ∧ (div126Loop (x - B126) d 0 0 126 1 / W64 ≠ 0 ∨ div126Loop (x - B126) d 0 0 126 1 % W64 ≠ 0) then a else b) = a := fun _ _ => ite_eq_left_iff.mpr fun h => absurd hr h
          rw [h1, h1, h1]
        · simp only [hr, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
          exact mul_recomb_pos _
    · simp only [hpos, ↓reduceIte]
      by_cases hq : div126Loop (B126 - x) d 0 0 126 0 / W64 ≥ W62
      · simp [hq]
      · simp only [hq, ↓reduceIte]
        by_cases hr : div126Loop (B126 - x) d 0 0 126 1 / W64 = 0 ∧ div126Loop (B126 - x) d 0 0 126 1 % W64 = 0
        · simp only [hr, and_self, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
          exact mul_recomb_neg _ (by omega)
        · simp only [hr, ↓reduceIte]
          by_cases hfm : floorMode = 0
          · simp [hfm]
          · simp only [hfm, ↓reduceIte]
            by_cases hmax : div126Loop (B126 - x) d 0 0 126 0 / W64 = W62 - 1 ∧ div126Loop (B126 - x) d 0 0 126 0 % W64 = W64 - 1
            · have h1 : ∀ {α} (a b : α), (if div126Loop (B126 - x) d 0 0 126 0 / W64 = W62 - 1 ∧ div126Loop (B126 - x) d 0 0 126 0 % W64 = W64 - 1 then a else b) = a := fun _ _ => ite_eq_left_iff.mpr fun h => absurd hmax h
              rw [h1, h1, h1]
            · simp only [hmax, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
              exact recomb_neg_floor _ (by omega)

theorem s126Div_sound {x d floorMode : Nat} (hne : s126Div x d floorMode ≠ 0) :
    ValidCode x ∧ 0 < d ∧ d < B126 ∧ ValidCode (s126Div x d floorMode) ∧
    decode (s126Div x d floorMode) = decode x / (d : Int) ∧
    (floorMode = 0 → (d : Int) * (decode x / (d : Int)) = decode x) := by
  rw [s126Div_eq_direct] at hne ⊢
  by_cases hbad : x = 0 ∨ x ≥ B127 ∨ d = 0 ∨ d ≥ B126
  · simp [hbad] at hne
  · simp only [hbad, ↓reduceIte] at hne ⊢
    have hx : ValidCode x := by unfold ValidCode; omega
    have hd : 0 < d ∧ d < B126 := by omega
    by_cases hpos : x ≥ B126
    · simp only [hpos, ↓reduceIte] at hne ⊢
      have ⟨hq_eq, hr_eq⟩ := div126_exact (x - B126) d hd.1 (by have := b127_eq; omega)
      simp only [hq_eq, hr_eq] at hne ⊢
      by_cases hqbig : (x - B126) / d / W64 ≥ W62
      · simp [hqbig] at hne
      · simp only [hqbig, ↓reduceIte] at hne ⊢
        by_cases hinex : floorMode = 0 ∧ ((x - B126) % d / W64 ≠ 0 ∨ (x - B126) % d % W64 ≠ 0)
        · exfalso; apply hne; rw [ite_eq_left_iff]; intro h; exact absurd hinex h
        · simp only [hinex, ↓reduceIte] at hne ⊢
          have hq_lt := lt_b126_of_div_lt _ (by omega : (x - B126) / d / W64 < W62)
          have hdec_x : decode x = ((x - B126 : Nat) : Int) := by unfold decode; omega
          have hdiv_eq : decode x / (d : Int) = (((x - B126) / d : Nat) : Int) := by rw [hdec_x]; rfl
          refine ⟨hx, hd.1, hd.2, ⟨by omega, by have := b127_eq; omega⟩, ?_, ?_⟩
          · rw [hdiv_eq]; unfold decode; omega
          · intro hfm
            have hr0 : (x - B126) % d = 0 := by
              have hdm := Nat.div_add_mod ((x - B126) % d) W64
              have h1 : (x - B126) % d / W64 = 0 :=
                Decidable.byContradiction fun h => hinex ⟨hfm, Or.inl h⟩
              have h2 : (x - B126) % d % W64 = 0 :=
                Decidable.byContradiction fun h => hinex ⟨hfm, Or.inr h⟩
              rw [h1, h2] at hdm; omega
            rw [hdiv_eq, hdec_x]
            have hdm := Nat.div_add_mod (x - B126) d
            have hmul : d * ((x - B126) / d) = x - B126 := by omega
            exact_mod_cast hmul
    · simp only [hpos, ↓reduceIte] at hne ⊢
      have ⟨hq_eq, hr_eq⟩ := div126_exact (B126 - x) d hd.1 (by omega)
      simp only [hq_eq, hr_eq] at hne ⊢
      have hdm_d := Nat.div_add_mod (B126 - x) d
      have hr_lt := Nat.mod_lt (B126 - x) hd.1
      have hdec_x : decode x = -((B126 - x : Nat) : Int) := by unfold decode; omega
      by_cases hqbig : (B126 - x) / d / W64 ≥ W62
      · simp [hqbig] at hne
      · simp only [hqbig, ↓reduceIte] at hne ⊢
        have hq_lt := lt_b126_of_div_lt _ (by omega : (B126 - x) / d / W64 < W62)
        by_cases hrem0 : (B126 - x) % d / W64 = 0 ∧ (B126 - x) % d % W64 = 0
        · simp only [hrem0, and_self, ↓reduceIte] at hne ⊢
          have hr0 : (B126 - x) % d = 0 := by
            have hdm := Nat.div_add_mod ((B126 - x) % d) W64
            rw [hrem0.1, hrem0.2] at hdm; omega
          have hmul_d : (d : Int) * (((B126 - x) / d : Nat) : Int) = ((B126 - x : Nat) : Int) := by
            have : d * ((B126 - x) / d) = B126 - x := by omega
            exact_mod_cast this
          have hdiv_eq : decode x / (d : Int) = -(((B126 - x) / d : Nat) : Int) := by
            rw [hdec_x, ← hmul_d, ← Int.mul_neg, Int.mul_ediv_cancel_left _ (by omega : (d : Int) ≠ 0)]
          refine ⟨hx, hd.1, hd.2, ⟨by omega, by have := b127_eq; omega⟩, ?_, ?_⟩
          · rw [hdiv_eq]; unfold decode; omega
          · intro _; rw [hdiv_eq, hdec_x, Int.mul_neg, hmul_d]
        · simp only [hrem0, ↓reduceIte] at hne ⊢
          have hr_pos : 0 < (B126 - x) % d := by
            apply Decidable.byContradiction; intro h0
            have hz : (B126 - x) % d = 0 := by omega
            exact hrem0 ⟨by simp [hz], by simp [hz]⟩
          by_cases hfm0 : floorMode = 0
          · simp [hfm0] at hne
          · simp only [hfm0, ↓reduceIte] at hne ⊢
            by_cases hmax : (B126 - x) / d / W64 = W62 - 1 ∧ (B126 - x) / d % W64 = W64 - 1
            · exfalso; apply hne; rw [ite_eq_left_iff]; intro h; exact absurd hmax h
            · simp only [hmax, ↓reduceIte] at hne ⊢
              have hq1_lt : (B126 - x) / d + 1 < B126 := by
                apply Decidable.byContradiction; intro hge
                have hqeq : (B126 - x) / d = B126 - 1 := by omega
                have h1 : (B126 - 1) / W64 = W62 - 1 := by decide
                have h2 : (B126 - 1) % W64 = W64 - 1 := by decide
                exact hmax ⟨hqeq ▸ h1, hqeq ▸ h2⟩
              have hdiv_eq : decode x / (d : Int) = -((((B126 - x) / d : Nat) : Int) + 1) := by
                rw [hdec_x]
                have heq : -((B126 - x : Nat) : Int) =
                    (d : Int) * (-((((B126 - x) / d : Nat) : Int) + 1)) + ((d : Int) - (((B126 - x) % d : Nat) : Int)) := by
                  have hcast : (d : Int) * (((B126 - x) / d : Nat) : Int) + (((B126 - x) % d : Nat) : Int) = ((B126 - x : Nat) : Int) := by
                    exact_mod_cast hdm_d
                  rw [Int.mul_neg, Int.mul_add, Int.mul_one]; omega
                rw [heq, Int.mul_add_ediv_left _ _ (by omega : (d : Int) ≠ 0)]
                have hrem_div : ((d : Int) - (((B126 - x) % d : Nat) : Int)) / (d : Int) = 0 :=
                  Int.ediv_eq_zero_of_lt (by omega) (by omega)
                omega
              refine ⟨hx, hd.1, hd.2, ⟨by omega, by have := b127_eq; omega⟩, ?_, ?_⟩
              · rw [hdiv_eq]; unfold decode; omega
              · intro h0; exact False.elim h0

end RefuteMath
