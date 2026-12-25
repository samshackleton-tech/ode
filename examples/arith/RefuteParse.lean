import RefuteArith

/-!
# Raw-byte parsing, row membership, and column-by-column refutation soundness

Relates the definitions in the contract (`spec.ode`; Lean has them from `RefuteArith.lean`) to:
1. Clean independent decoders `parseGiven (g : List Nat) : Option (List Row)` and
   `parseProof (s : List Nat) : Option (List Row × List Step)` matching
   `proof-core/Reader.lean` and `paper/PROPOSALS/row-end.md` (printable ASCII,
   LF/CRLF line ends, decimal or lowercase `0x` hex in `r` rows, no trailing zero
   coefficient, five decimal naturals in `s` steps, terminated by `q`).
2. `Ode.Arithmetic.refutes` and `Ode.Arithmetic.refutes_sound`:
   whenever `refutesBytes g s = 1`, we prove:
   - `parseGiven g = some gs`,
   - `parseProof s = some (starts, steps)`,
   - `Ode.Arithmetic.refutes gs starts steps = true`, and
   - `∀ v : Nat → Int, ¬ ∀ r ∈ gs, r.holds v`.
-/

namespace RefuteMath
open Ode.Arithmetic

attribute [-simp] List.getD_eq_getElem?_getD

/-! ## Part 2: Line scanning, tokenizing, and integer decoding on `List Nat` -/

theorem byteAt_eq_getElem (s : List Nat) (p : Nat) (h : p < s.length) : byteAt s p = s[p] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-! The contract asks whether a place is behind the end; these say the same with what is there. -/

theorem lfAt_eq (s : List Nat) (p : Nat) :
    lfAt s p = if h : p < s.length then if s[p] = 10 then p else lfAt s (p + 1) else s.length := by
  rw [lfAt]
  by_cases h : p < s.length
  · rw [ite_eq_right (by omega), dif_pos h, byteAt_eq_getElem s p h]
  · rw [ite_eq_left (by omega), dif_neg h]

theorem lineAsciiOk_eq (s : List Nat) (p cend : Nat) :
    lineAsciiOk s p cend = if h : p < cend ∧ p < s.length then if s[p] < 32 ∨ s[p] ≥ 127 then 0 else lineAsciiOk s (p + 1) cend else 1 := by
  rw [lineAsciiOk]
  by_cases h : p < cend ∧ p < s.length
  · rw [ite_eq_right (by omega), dif_pos h, byteAt_eq_getElem s p h.2]
  · rw [ite_eq_left (by omega), dif_neg h]

theorem skipSp_eq (s : List Nat) (p cend : Nat) :
    skipSp s p cend = if h : p < cend ∧ p < s.length then if s[p] = 32 then skipSp s (p + 1) cend else p else cend := by
  rw [skipSp]
  by_cases h : p < cend ∧ p < s.length
  · rw [ite_eq_right (by omega), dif_pos h, byteAt_eq_getElem s p h.2]
  · rw [ite_eq_left (by omega), dif_neg h]

theorem tokEnd_eq (s : List Nat) (p cend : Nat) :
    tokEnd s p cend = if h : p < cend ∧ p < s.length then if s[p] = 32 then p else tokEnd s (p + 1) cend else cend := by
  rw [tokEnd]
  by_cases h : p < cend ∧ p < s.length
  · rw [ite_eq_right (by omega), dif_pos h, byteAt_eq_getElem s p h.2]
  · rw [ite_eq_left (by omega), dif_neg h]

theorem decMag_eq (s : List Nat) (p ed acc : Nat) :
    decMag s p ed acc = if h : p < ed ∧ p < s.length then
      if decDigit s[p] ≥ 10 then B126 else if 10 * acc + decDigit s[p] ≥ B126 then B126 else decMag s (p + 1) ed (10 * acc + decDigit s[p])
    else acc := by
  rw [decMag]
  by_cases h : p < ed ∧ p < s.length
  · rw [ite_eq_right (by omega), dif_pos h, byteAt_eq_getElem s p h.2]
  · rw [ite_eq_left (by omega), dif_neg h]

theorem hexMag_eq (s : List Nat) (p ed acc : Nat) :
    hexMag s p ed acc = if h : p < ed ∧ p < s.length then
      if hexDigitVal s[p] ≥ 16 then B126 else if 16 * acc + hexDigitVal s[p] ≥ B126 then B126 else hexMag s (p + 1) ed (16 * acc + hexDigitVal s[p])
    else acc := by
  rw [hexMag]
  by_cases h : p < ed ∧ p < s.length
  · rw [ite_eq_right (by omega), dif_pos h, byteAt_eq_getElem s p h.2]
  · rw [ite_eq_left (by omega), dif_neg h]

theorem lfAt_bounds (s : List Nat) (p : Nat) (hp : p ≤ s.length) :
    p ≤ lfAt s p ∧ lfAt s p ≤ s.length := by
  rw [lfAt_eq]
  split
  · rename_i h
    split
    · omega
    · have ih := lfAt_bounds s (p + 1) (by omega)
      omega
  · omega
termination_by s.length - p

theorem line_bounds (s : List Nat) (p : Nat) (hp : p < s.length) :
    p < lineNext s p ∧ lineNext s p ≤ s.length ∧ p ≤ lineCend s p ∧ lineCend s p ≤ lineNext s p := by
  have ⟨h1, h2⟩ := lfAt_bounds s p (Nat.le_of_lt hp)
  unfold lineNext lineCend
  dsimp only
  by_cases hlt : lfAt s p < s.length
  · have hn : (if lfAt s p < s.length then lfAt s p + 1 else s.length) = lfAt s p + 1 :=
      ite_eq_left_iff.mpr fun h => absurd hlt h
    rw [hn]
    by_cases hcr : lfAt s p < s.length ∧ lfAt s p > p ∧ byteAt s (lfAt s p - 1) = 13
    · have hc : (if lfAt s p < s.length ∧ lfAt s p > p ∧ byteAt s (lfAt s p - 1) = 13 then lfAt s p - 1 else lfAt s p) = lfAt s p - 1 :=
        ite_eq_left_iff.mpr fun h => absurd hcr h
      rw [hc]; omega
    · have hc : (if lfAt s p < s.length ∧ lfAt s p > p ∧ byteAt s (lfAt s p - 1) = 13 then lfAt s p - 1 else lfAt s p) = lfAt s p :=
        ite_eq_right_iff.mpr fun h => absurd h hcr
      rw [hc]; omega
  · have hn : (if lfAt s p < s.length then lfAt s p + 1 else s.length) = s.length :=
      ite_eq_right_iff.mpr fun h => absurd h hlt
    have hc : (if lfAt s p < s.length ∧ lfAt s p > p ∧ byteAt s (lfAt s p - 1) = 13 then lfAt s p - 1 else lfAt s p) = lfAt s p :=
      ite_eq_right_iff.mpr fun h => absurd h.1 hlt
    rw [hn, hc]; omega

theorem skipSp_bounds (s : List Nat) (p cend : Nat) (hp : p ≤ cend) (he : cend ≤ s.length) :
    p ≤ skipSp s p cend ∧ skipSp s p cend ≤ cend := by
  rw [skipSp_eq]
  split
  · split
    · have ih := skipSp_bounds s (p + 1) cend (by omega) he; omega
    · omega
  · omega
termination_by cend - p

theorem tokEnd_bounds (s : List Nat) (p cend : Nat) (hp : p ≤ cend) (he : cend ≤ s.length) :
    p ≤ tokEnd s p cend ∧ tokEnd s p cend ≤ cend := by
  rw [tokEnd_eq]
  split
  · split
    · omega
    · have ih := tokEnd_bounds s (p + 1) cend (by omega) he; omega
  · omega
termination_by cend - p

theorem tokEnd_gt (s : List Nat) (p cend : Nat) (hp : p < cend) (he : cend ≤ s.length)
    (hne : byteAt s p ≠ 32) : p < tokEnd s p cend := by
  rw [tokEnd_eq]
  have h1 : p < cend ∧ p < s.length := ⟨hp, by omega⟩
  have hsp : s[p]'(by omega) ≠ 32 := by rw [← byteAt_eq_getElem s p (by omega)]; exact hne
  simp only [h1, and_self, ↓reduceDIte, hsp, ↓reduceIte]
  have ⟨h2, _⟩ := tokEnd_bounds s (p + 1) cend (by omega) he
  omega

theorem skipSp_ne_space (s : List Nat) (p cend : Nat) (he : cend ≤ s.length)
    (hlt : skipSp s p cend < cend) : byteAt s (skipSp s p cend) ≠ 32 := by
  rw [skipSp_eq] at hlt ⊢
  by_cases h : p < cend ∧ p < s.length
  · simp only [h, and_self, ↓reduceDIte, ↓reduceIte] at hlt ⊢
    by_cases hsp : s[p]'h.2 = 32
    · simp only [hsp, ↓reduceIte] at hlt ⊢
      exact skipSp_ne_space s (p + 1) cend he hlt
    · simp only [hsp, ↓reduceIte] at hlt ⊢
      rw [byteAt_eq_getElem s p h.2]; exact hsp
  · simp only [h, ↓reduceDIte, ↓reduceIte] at hlt; omega
termination_by cend - p

theorem parseS126_valid {s : List Nat} {p ed : Nat} (hne : parseS126 s p ed ≠ 0) :
    ValidCode (parseS126 s p ed) := by
  unfold parseS126 at hne ⊢
  split at hne
  · contradiction
  · split at hne
    · rename_i h1 h2
      simp only [h1, h2, ↓reduceIte] at hne ⊢
      by_cases hm : parseRmag s (p + 1) ed ≥ B126
      · simp [hm] at hne
      · simp only [hm, ↓reduceIte]
        unfold ValidCode; have := b127_eq; omega
    · rename_i h1 h2
      simp only [h1, h2, ↓reduceIte] at hne ⊢
      by_cases hm : parseRmag s p ed ≥ B126
      · simp [hm] at hne
      · simp only [hm, ↓reduceIte]
        unfold ValidCode; have := b127_eq; omega

/-! ### Independent clean decoders for tokens, rows, steps, `given`, and `proof`

These match `proof-core/Reader.lean` & `proof-core/Machine.lean`:
- `readDigitsOpt base bs acc` reads a nonempty list of digits in base `base ∈ {10, 16}` as a `Nat`.
- `readIntBytes bs` reads optional `-` + (`0x` hex or decimal) as an `Int`.
- `parseRowTokens` requires `r` followed by `constant` and `coeff` with no trailing zero coefficient.
- `parseStepTokens` requires `s` followed by five decimal naturals `i a j b d`.
-/

def readDigitsOpt (base : Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc =>
    let d := if base = 10 then decDigit c else hexDigitVal c
    if d < base then readDigitsOpt base cs (acc * base + d) else none

def readNatBytes : List Nat → Option Nat
  | [] => none
  | c :: cs => readDigitsOpt 10 (c :: cs) 0

def readMagBytes : List Nat → Option Nat
  | 48 :: 120 :: d :: ds => readDigitsOpt 16 (d :: ds) 0
  | d :: ds => readDigitsOpt 10 (d :: ds) 0
  | [] => none

def readIntBytes (bs : List Nat) : Option Int :=
  match bs with
  | 45 :: rest => (readMagBytes rest).map fun n => -(n : Int)
  | rest => (readMagBytes rest).map fun n => (n : Int)

private theorem decMag_eq_readDigits (s : List Nat) (p ed acc : Nat) (hp : p ≤ ed) (he : ed ≤ s.length)
    (hlt : decMag s p ed acc < B126) :
    readDigitsOpt 10 ((s.drop p).take (ed - p)) acc = some (decMag s p ed acc) := by
  rw [decMag_eq] at hlt ⊢
  by_cases h : p < ed ∧ p < s.length
  · simp only [h, and_self, ↓reduceDIte, ↓reduceIte] at hlt ⊢
    have hslice : (s.drop p).take (ed - p) = s[p] :: (s.drop (p + 1)).take (ed - (p + 1)) := by
      have h1 : ed - p = (ed - (p + 1)) + 1 := by omega
      rw [h1, List.drop_eq_getElem_cons h.2, List.take_succ_cons]
    rw [hslice, readDigitsOpt]
    by_cases hd : decDigit s[p] ≥ 10
    · simp [hd] at hlt
    · simp only [hd, ↓reduceIte] at hlt ⊢
      by_cases hov : 10 * acc + decDigit s[p] ≥ B126
      · simp [hov] at hlt
      · simp only [hov, ↓reduceIte] at hlt ⊢
        have hlt10 : decDigit s[p] < 10 := by omega
        simp only [↓reduceIte, hlt10, Nat.mul_comm acc 10]
        exact decMag_eq_readDigits s (p + 1) ed (10 * acc + decDigit s[p]) (by omega) he hlt
  · simp only [h, ↓reduceDIte, ↓reduceIte] at hlt ⊢
    have hpe : ed - p = 0 := by omega
    rw [hpe, List.take_zero, readDigitsOpt]
termination_by ed - p

private theorem hexMag_eq_readDigits (s : List Nat) (p ed acc : Nat) (hp : p ≤ ed) (he : ed ≤ s.length)
    (hlt : hexMag s p ed acc < B126) :
    readDigitsOpt 16 ((s.drop p).take (ed - p)) acc = some (hexMag s p ed acc) := by
  rw [hexMag_eq] at hlt ⊢
  by_cases h : p < ed ∧ p < s.length
  · simp only [h, and_self, ↓reduceDIte, ↓reduceIte] at hlt ⊢
    have hslice : (s.drop p).take (ed - p) = s[p] :: (s.drop (p + 1)).take (ed - (p + 1)) := by
      have h1 : ed - p = (ed - (p + 1)) + 1 := by omega
      rw [h1, List.drop_eq_getElem_cons h.2, List.take_succ_cons]
    rw [hslice, readDigitsOpt]
    by_cases hd : hexDigitVal s[p] ≥ 16
    · simp [hd] at hlt
    · simp only [hd, ↓reduceIte] at hlt ⊢
      by_cases hov : 16 * acc + hexDigitVal s[p] ≥ B126
      · simp [hov] at hlt
      · simp only [hov, ↓reduceIte] at hlt ⊢
        have hlt16 : hexDigitVal s[p] < 16 := by omega
        simp only [show (16 : Nat) ≠ 10 by decide, ↓reduceIte, hlt16, Nat.mul_comm acc 16]
        exact hexMag_eq_readDigits s (p + 1) ed (16 * acc + hexDigitVal s[p]) (by omega) he hlt
  · simp only [h, ↓reduceDIte, ↓reduceIte] at hlt ⊢
    have hpe : ed - p = 0 := by omega
    rw [hpe, List.take_zero, readDigitsOpt]
termination_by ed - p

theorem parseNat126_sound {s : List Nat} {p ed : Nat} (hlt : parseNat126 s p ed < B126) :
    p < ed ∧ ed ≤ s.length ∧
    readNatBytes ((s.drop p).take (ed - p)) = some (parseNat126 s p ed) := by
  unfold parseNat126 at hlt ⊢
  by_cases hbad : p ≥ ed ∨ ed > s.length
  · simp [hbad] at hlt
  · simp only [hbad, ↓reduceIte] at hlt ⊢
    have hp : p < ed := by omega
    have he : ed ≤ s.length := by omega
    have hne : (s.drop p).take (ed - p) = s[p] :: (s.drop (p + 1)).take (ed - (p + 1)) := by
      have h1 : ed - p = (ed - (p + 1)) + 1 := by omega
      rw [h1, List.drop_eq_getElem_cons (by omega), List.take_succ_cons]
    refine ⟨hp, he, ?_⟩
    have hdec := decMag_eq_readDigits s p ed 0 (by omega) he hlt
    rw [hne] at hdec ⊢
    exact hdec

private theorem readMagBytes_dec_of_not0x (L : List Nat) (hne : L ≠ [])
    (hnot : ∀ d ds, L ≠ 48 :: 120 :: d :: ds) :
    readMagBytes L = readDigitsOpt 10 L 0 := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a t =>
    by_cases ha : a = 48
    · subst ha
      cases t with
      | nil => rfl
      | cons b t2 =>
        by_cases hb : b = 120
        · subst hb
          cases t2 with
          | nil => rfl
          | cons d ds => exact absurd rfl (hnot d ds)
        · unfold readMagBytes; split
          · rename_i _ _ heq; injection heq with _ h2; injection h2 with hb'; exact absurd hb' hb
          · rename_i _ _ _ heq; rw [heq]
          · contradiction
    · unfold readMagBytes; split
      · rename_i _ _ heq; injection heq with ha' _; exact absurd ha' ha
      · rename_i _ _ _ heq; rw [heq]
      · contradiction

private theorem parseRmag_sound {s : List Nat} {p ed : Nat} (hlt : parseRmag s p ed < B126) :
    p < ed ∧ ed ≤ s.length ∧
    readMagBytes ((s.drop p).take (ed - p)) = some (parseRmag s p ed) := by
  unfold parseRmag at hlt ⊢
  by_cases hbad : p ≥ ed ∨ ed > s.length
  · simp [hbad] at hlt
  · simp only [hbad, ↓reduceIte] at hlt ⊢
    have hp : p < ed := by omega
    have he : ed ≤ s.length := by omega
    refine ⟨hp, he, ?_⟩
    by_cases hhex : p + 2 < ed ∧ byteAt s p = 48 ∧ byteAt s (p + 1) = 120
    · have hif : (if p + 2 < ed ∧ byteAt s p = 48 ∧ byteAt s (p + 1) = 120 then hexMag s (p + 2) ed 0 else decMag s p ed 0) = hexMag s (p + 2) ed 0 :=
        ite_eq_left_iff.mpr fun h => absurd hhex h
      rw [hif] at hlt ⊢
      have hs0 : s[p]'(by omega) = 48 := by rw [← byteAt_eq_getElem s p (by omega)]; exact hhex.2.1
      have hs1 : s[p + 1]'(by omega) = 120 := by rw [← byteAt_eq_getElem s (p + 1) (by omega)]; exact hhex.2.2
      have h3 : (s.drop p).take (ed - p) = 48 :: 120 :: s[p + 2]'(by omega) :: (s.drop (p + 3)).take (ed - (p + 3)) := by
        have h1 : ed - p = (ed - (p + 1)) + 1 := by omega
        have h2 : ed - (p + 1) = (ed - (p + 2)) + 1 := by omega
        have h3' : ed - (p + 2) = (ed - (p + 3)) + 1 := by omega
        rw [h1, List.drop_eq_getElem_cons (by omega), List.take_succ_cons, hs0,
            h2, List.drop_eq_getElem_cons (by omega), List.take_succ_cons, hs1,
            h3', List.drop_eq_getElem_cons (by omega), List.take_succ_cons]
      have hhex_eq := hexMag_eq_readDigits s (p + 2) ed 0 (by omega) he hlt
      have htail : (s.drop (p + 2)).take (ed - (p + 2)) = s[p + 2]'(by omega) :: (s.drop (p + 3)).take (ed - (p + 3)) := by
        have h3' : ed - (p + 2) = (ed - (p + 3)) + 1 := by omega
        rw [h3', List.drop_eq_getElem_cons (by omega), List.take_succ_cons]
      rw [h3, readMagBytes, ← htail]
      exact hhex_eq
    · have hif : (if p + 2 < ed ∧ byteAt s p = 48 ∧ byteAt s (p + 1) = 120 then hexMag s (p + 2) ed 0 else decMag s p ed 0) = decMag s p ed 0 :=
        ite_eq_right_iff.mpr fun h => absurd h hhex
      rw [hif] at hlt ⊢
      have hdec := decMag_eq_readDigits s p ed 0 (by omega) he hlt
      have hne : (s.drop p).take (ed - p) ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp only [List.length_take, List.length_drop, List.length_nil] at this; omega
      have hnot0x : ∀ d ds, (s.drop p).take (ed - p) ≠ 48 :: 120 :: d :: ds := by
        intro d ds heq
        have hlen := congrArg List.length heq
        simp only [List.length_take, List.length_drop, List.length_cons] at hlen
        have hp2 : p + 2 < ed := by omega
        have hb0 : byteAt s p = 48 := by
          have := congrArg (fun l => l[0]?) heq
          simp only [List.getElem?_take_of_lt (by omega : 0 < ed - p),
                     List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by omega : p < s.length),
                     List.getElem?_cons_zero, Option.some.injEq] at this
          rw [byteAt_eq_getElem s p (by omega)]; exact this
        have hb1 : byteAt s (p + 1) = 120 := by
          have := congrArg (fun l => l[1]?) heq
          simp only [List.getElem?_take_of_lt (by omega : 1 < ed - p),
                     List.getElem?_drop, List.getElem?_eq_getElem (by omega : p + 1 < s.length),
                     List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at this
          rw [byteAt_eq_getElem s (p + 1) (by omega)]; exact this
        exact hhex ⟨hp2, hb0, hb1⟩
      rw [readMagBytes_dec_of_not0x _ hne hnot0x]
      exact hdec

theorem parseS126_sound {s : List Nat} {p ed : Nat} (hne : parseS126 s p ed ≠ 0) :
    p < ed ∧ ed ≤ s.length ∧ ValidCode (parseS126 s p ed) ∧
    readIntBytes ((s.drop p).take (ed - p)) = some (decode (parseS126 s p ed)) := by
  have hval := parseS126_valid hne
  unfold parseS126 at hne hval ⊢
  by_cases hbad : p ≥ ed ∨ ed > s.length
  · simp [hbad] at hne
  · simp only [hbad, ↓reduceIte] at hne hval ⊢
    have hp : p < ed := by omega
    have he : ed ≤ s.length := by omega
    refine ⟨hp, he, hval, ?_⟩
    have hcons : (s.drop p).take (ed - p) = s[p]'(by omega) :: (s.drop (p + 1)).take (ed - (p + 1)) := by
      have h1 : ed - p = (ed - (p + 1)) + 1 := by omega
      rw [h1, List.drop_eq_getElem_cons (by omega), List.take_succ_cons]
    by_cases hneg : byteAt s p = 45
    · simp only [hneg, ↓reduceIte] at hne hval ⊢
      by_cases hm : parseRmag s (p + 1) ed ≥ B126
      · simp [hm] at hne
      · simp only [hm, ↓reduceIte] at hne hval ⊢
        have ⟨_, _, hrm⟩ := parseRmag_sound (by omega : parseRmag s (p + 1) ed < B126)
        have hs0 : s[p]'(by omega) = 45 := by rw [← byteAt_eq_getElem s p (by omega)]; exact hneg
        rw [hcons, hs0, readIntBytes, hrm]
        change some (-(parseRmag s (p + 1) ed : Int)) = some (decode (B126 - parseRmag s (p + 1) ed))
        congr 1; unfold decode; omega
    · simp only [hneg, ↓reduceIte] at hne hval ⊢
      by_cases hm : parseRmag s p ed ≥ B126
      · simp [hm] at hne
      · simp only [hm, ↓reduceIte] at hne hval ⊢
        have ⟨_, _, hrm⟩ := parseRmag_sound (by omega : parseRmag s p ed < B126)
        have hs0 : s[p]'(by omega) ≠ 45 := by rw [← byteAt_eq_getElem s p (by omega)]; exact hneg
        have hnot45 : ∀ rest, (s.drop p).take (ed - p) ≠ 45 :: rest := by
          intro rest heq; rw [hcons] at heq; injection heq with h0 _; exact hs0 h0
        unfold readIntBytes
        split
        · rename_i rest heq; exact absurd heq (hnot45 rest)
        · rw [hrm]
          change some (parseRmag s p ed : Int) = some (decode (B126 + parseRmag s p ed))
          congr 1; unfold decode; omega

end RefuteMath
