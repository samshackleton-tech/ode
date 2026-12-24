import Receipt
import RefuteBridge3

/-!
# What the contract of `refute_check` means

If the function returns 1, the bytes of `proof` are a refutation of the rows in `given`, by the rules that Ode's own verifier has for arithmetic
(`Ode.Arithmetic.refutes`), and so no integers satisfy these rows. From the 46 equations of the contract (`RefuteBridge.f0_gives`), the soundness of the
rules (`RefuteMath.refutesBytes_sound`), and the agreement of the readers of numbers with the verifier's (`readIntBytes_matches_reader`).
-/

namespace Refute
open Ode Ode.Arithmetic RefuteMath RefuteBridge

/-! ## Agreement of byte decoders with `proof-core/Machine.lean` -/

private theorem hexDigitVal_eq_hexDigit (c : Char) :
    (if hexDigitVal c.toNat < 16 then some (hexDigitVal c.toNat) else none) = hexDigit c := by
  have hle (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := by
    simp only [Char.le_def, Char.toNat, UInt32.le_iff_toNat_le]
  have hd : c.isDigit = decide (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]; rfl
  simp only [hexDigit, hd, Bool.and_eq_true, decide_eq_true_eq, hle]
  change (if hexDigitVal c.toNat < 16 then some (hexDigitVal c.toNat) else none) =
    if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
    else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 97 + 10)
    else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 65 + 10) else none
  unfold hexDigitVal
  by_cases h1 : 48 ≤ c.toNat ∧ c.toNat ≤ 57
  · simp [h1, show c.toNat - 48 < 16 by omega]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 65 ≤ c.toNat ∧ c.toNat ≤ 70
    · have h3 : ¬(97 ≤ c.toNat ∧ c.toNat ≤ 102) := by omega
      simp [h2, h3, show c.toNat - 55 < 16 by omega]; omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : 97 ≤ c.toNat ∧ c.toNat ≤ 102
      · simp [h3, show c.toNat - 87 < 16 by omega]; omega
      · simp [h3]

private theorem decDigit_eq_hexDigit (c : Char) :
    (if decDigit c.toNat < 10 then some (decDigit c.toNat) else none) =
      match hexDigit c with
      | some d => if d < 10 then some d else none
      | none => none := by
  rw [← hexDigitVal_eq_hexDigit c]
  unfold decDigit hexDigitVal
  by_cases h1 : 48 ≤ c.toNat ∧ c.toNat ≤ 57
  · simp [h1, show c.toNat - 48 < 10 by omega, show c.toNat - 48 < 16 by omega]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 65 ≤ c.toNat ∧ c.toNat ≤ 70
    · simp [h2, show c.toNat - 55 < 16 by omega, show ¬(c.toNat - 55 < 10) by omega]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : 97 ≤ c.toNat ∧ c.toNat ≤ 102
      · simp [h3, show c.toNat - 87 < 16 by omega, show ¬(c.toNat - 87 < 10) by omega]
      · simp [h3]

theorem readDigitsOpt_matches_reader (base : Nat) (hb : base = 10 ∨ base = 16) (cs : List Char) (acc : Nat) :
    readDigitsOpt base (cs.map Char.toNat) acc = readDigits base cs acc := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, readDigitsOpt, readDigits]
    rcases hb with rfl | rfl
    · simp only [↓reduceIte]
      have h := decDigit_eq_hexDigit c
      cases hx : hexDigit c with
      | none =>
        rw [hx] at h
        have hge : ¬(decDigit c.toNat < 10) := fun hlt => by simp [hlt] at h
        simp [hge]
      | some d =>
        rw [hx] at h
        by_cases hd : d < 10
        · simp only [hd, ↓reduceIte] at h ⊢
          by_cases hlt : decDigit c.toNat < 10
          · simp only [hlt, ↓reduceIte] at h ⊢
            injection h with heq; rw [heq]; exact ih _
          · simp [hlt] at h
        · simp only [hd, ↓reduceIte] at h ⊢
          have hge : ¬(decDigit c.toNat < 10) := fun hlt => by simp [hlt] at h
          simp [hge]
    · simp only [show (16 : Nat) ≠ 10 by decide, ↓reduceIte]
      have h := hexDigitVal_eq_hexDigit c
      cases hx : hexDigit c with
      | none =>
        rw [hx] at h
        have hge : ¬(hexDigitVal c.toNat < 16) := fun hlt => by simp [hlt] at h
        simp [hge]
      | some d =>
        rw [hx] at h
        by_cases hlt : hexDigitVal c.toNat < 16
        · simp only [hlt, ↓reduceIte] at h ⊢
          injection h with heq; rw [heq]; simp [show d < 16 by omega]; exact ih _
        · simp [hlt] at h

theorem readNatBytes_matches_reader (cs : List Char) :
    readNatBytes (cs.map Char.toNat) = match cs with | [] => none | _ :: _ => readDigits 10 cs 0 := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp only [List.map_cons, readNatBytes]
    exact readDigitsOpt_matches_reader 10 (Or.inl rfl) (c :: cs) 0

private theorem char_toNat_eq_iff (c d : Char) : c.toNat = d.toNat ↔ c = d := by
  constructor
  · intro h
    cases c with | mk v1 _ =>
    cases d with | mk v2 _ =>
    cases v1 with | ofBitVec b1 =>
    cases v2 with | ofBitVec b2 =>
    have hb : b1 = b2 := BitVec.eq_of_toNat_eq h
    subst hb; rfl
  · intro h; rw [h]

private theorem readMagBytes_matches (cs : List Char) :
    readMagBytes (cs.map Char.toNat) =
      match cs with
      | '0' :: 'x' :: d :: ds => readDigits 16 (d :: ds) 0
      | d :: ds => readDigits 10 (d :: ds) 0
      | [] => none := by
  match cs with
  | [] => rfl
  | [c1] =>
    simp only [List.map_cons, List.map_nil]
    have h1 : readMagBytes [c1.toNat] = readDigitsOpt 10 [c1.toNat] 0 := by
      unfold readMagBytes; split
      · rename_i _ _ heq; have := congrArg List.length heq; simp at this
      · rename_i _ _ heq; rw [← heq]
      · contradiction
    rw [h1]
    exact readDigitsOpt_matches_reader 10 (Or.inl rfl) [c1] 0
  | [c1, c2] =>
    simp only [List.map_cons, List.map_nil]
    have h1 : readMagBytes [c1.toNat, c2.toNat] = readDigitsOpt 10 [c1.toNat, c2.toNat] 0 := by
      unfold readMagBytes; split
      · rename_i _ _ heq; have := congrArg List.length heq; simp at this
      · rename_i _ _ heq; rw [← heq]
      · contradiction
    rw [h1]
    exact readDigitsOpt_matches_reader 10 (Or.inl rfl) [c1, c2] 0
  | c1 :: c2 :: d :: ds =>
    by_cases h0 : c1 = '0'
    · subst h0
      by_cases hx : c2 = 'x'
      · subst hx
        simp only [List.map_cons, show '0'.toNat = 48 by decide, show 'x'.toNat = 120 by decide]
        change readDigitsOpt 16 (d.toNat :: ds.map Char.toNat) 0 = readDigits 16 (d :: ds) 0
        exact readDigitsOpt_matches_reader 16 (Or.inr rfl) (d :: ds) 0
      · have hne : c2.toNat ≠ 120 := fun h => hx ((char_toNat_eq_iff c2 'x').mp h)
        have hl : readMagBytes (('0' :: c2 :: d :: ds).map Char.toNat) =
            readDigitsOpt 10 (('0' :: c2 :: d :: ds).map Char.toNat) 0 := by
          simp only [List.map_cons, show '0'.toNat = 48 by decide]
          unfold readMagBytes
          split
          · rename_i _ _ heq; injection heq with _ h2; injection h2 with h120 _; exact absurd h120 hne
          · rename_i _ _ heq; rw [← heq]
          · contradiction
        have hr : (match ('0' :: c2 :: d :: ds) with
            | '0' :: 'x' :: d :: ds => readDigits 16 (d :: ds) 0
            | d :: ds => readDigits 10 (d :: ds) 0
            | [] => none) = readDigits 10 ('0' :: c2 :: d :: ds) 0 := by
          split
          · rename_i _ _ heq; injection heq with _ h2; injection h2 with hx' _; exact absurd hx' hx
          · rename_i _ _ heq; rw [← heq]
          · contradiction
        rw [hl, hr]; exact readDigitsOpt_matches_reader 10 (Or.inl rfl) ('0' :: c2 :: d :: ds) 0
    · have hne : c1.toNat ≠ 48 := fun h => h0 ((char_toNat_eq_iff c1 '0').mp h)
      have hl : readMagBytes ((c1 :: c2 :: d :: ds).map Char.toNat) =
          readDigitsOpt 10 ((c1 :: c2 :: d :: ds).map Char.toNat) 0 := by
        simp only [List.map_cons]
        unfold readMagBytes
        split
        · rename_i _ _ heq; injection heq with h48 _; exact absurd h48 hne
        · rename_i _ _ heq; rw [← heq]
        · contradiction
      have hr : (match (c1 :: c2 :: d :: ds) with
          | '0' :: 'x' :: d :: ds => readDigits 16 (d :: ds) 0
          | d :: ds => readDigits 10 (d :: ds) 0
          | [] => none) = readDigits 10 (c1 :: c2 :: d :: ds) 0 := by
        split
        · rename_i _ _ heq; injection heq with h48 _; exact absurd h48 h0
        · rename_i _ _ heq; rw [← heq]
        · contradiction
      rw [hl, hr]; exact readDigitsOpt_matches_reader 10 (Or.inl rfl) (c1 :: c2 :: d :: ds) 0

theorem readIntBytes_matches_reader (text : String) :
    readIntBytes (text.toList.map Char.toNat) = Ode.readInt text := by
  unfold readIntBytes Ode.readInt
  dsimp only
  cases htl : text.toList with
  | nil => rfl
  | cons c cs =>
    by_cases hm : c = '-'
    · subst hm
      simp only [List.map_cons, show '-'.toNat = 45 by decide, readMagBytes_matches cs]; rfl
    · have hne : c.toNat ≠ 45 := fun h => hm ((char_toNat_eq_iff c '-').mp h)
      split
      · rename_i _ heq; simp only [List.map_cons] at heq; injection heq with hc _; exact absurd hc hne
      · split
        · rename_i _ heq; injection heq with hc _; exact absurd hc hm
        · rw [readMagBytes_matches (c :: cs)]; rfl

/-! ## Chosen contract, machine-level consequence, and recipient receipt -/

/-- Exact contract of `refute_check(given: []vartime u8, proof: []vartime u8) -> vartime u64 in 0..2`. -/
def order (arm : Bool) : Contract :=
  { arm64 := arm,
    args := [("a0", .bytes "a0_len"), ("a0_len", .number),
             ("a1", .bytes "a1_len"), ("a1_len", .number)],
    bounds := [("a0_len", 1048577), ("a1_len", 1048577)],
    returns := some (.call "f0" (.cons (.name "a0") (.cons (.name "a1") .nil))),
    retRange := { hi := some 2 },
    stack := 106496 }

/-- The caller-supplied `given` byte slice read from entry state `st`. -/
def givenBytes (arm : Bool) (st : State) : List Nat :=
  (List.range (st.reg (if arm then 1 else 6))).map fun i =>
    (st.mem (st.reg (if arm then 0 else 7) + i)).val

/-- The candidate `proof` byte slice read from entry state `st`. -/
def proofBytes (arm : Bool) (st : State) : List Nat :=
  (List.range (st.reg (if arm then 3 else 1))).map fun i =>
    (st.mem (st.reg 2 + i)).val

/-- Machine-level soundness consequence:
    1. Return register 0 (`rax` on x86-64, `x0` on AArch64) equals `refutesBytes` on the two input slices.
    2. Whenever the machine code returns `1`, the `given` slice decodes to premise rows `gs`,
       the `proof` slice decodes to a valid `r+ s* q` refutation `(starts, steps)`,
       `Ode.Arithmetic.refutes gs starts steps = true`, and
       no integer assignment satisfies all rows of `gs`. -/
def SoundReturn (arm : Bool) (st out : State) : Prop :=
  out.reg 0 = refutesBytes (givenBytes arm st) (proofBytes arm st) ∧
  (out.reg 0 = 1 →
    ∃ gs starts steps,
      parseGiven (givenBytes arm st) = some gs ∧
      parseProof (proofBytes arm st) = some (starts, steps) ∧
      Ode.Arithmetic.refutes gs starts steps = true ∧
      ∀ v : Nat → Int, ¬ ∀ r ∈ gs, r.holds v)

theorem observed {arm : Bool} {ds : List Def} {initial final : State}
    (sh : ShapeNew ds) (post : (order arm).post ds initial final) :
    SoundReturn arm initial final := by
  have hg : Value RefuteBridge.expectedDefs ((order arm).env initial) (.name "a0") (.bytes (givenBytes arm initial)) := by
    apply Value.name; cases arm <;> rfl
  have hs : Value RefuteBridge.expectedDefs ((order arm).env initial) (.name "a1") (.bytes (proofBytes arm initial)) := by
    apply Value.name; cases arm <;> rfl
  have hret := post.2.2.2.2.1 (.call "f0" (.cons (.name "a0") (.cons (.name "a1") .nil))) rfl
  have hret' := liftValueNew sh (by decide) (by decide) (by decide) hret
  have heq : final.reg 0 = refutesBytes (givenBytes arm initial) (proofBytes arm initial) :=
    Int.ofNat_inj.mp (Val.int.inj (hret'.unique (f0_gives (by decide) hg hs)))
  exact ⟨heq, fun h1 => refutesBytes_sound (heq ▸ h1)⟩

/-- The receipt: of a function with this contract, `shown` says `SoundReturn`. -/
def receive := Receipt.function order checkShapeNew SoundReturn fun known _ post => observed (checkShapeNew_sound known) post

end Refute

#print axioms Refute.readIntBytes_matches_reader
receipts Refute.receive
