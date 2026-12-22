import RefuteBridge3

/-!
# Recipient receipt for the proof-carrying arithmetic refutation verifier

Connects:
1. The 46 canonical contract equations (`RefuteBridge.Shape`, `RefuteBridge.f0_gives`)
   of contract `fkvsi4j7qoduyigvjwwcnx74qshsxwq7knobdj2tbvdareur4sca`,
2. Exact agreement of our byte integer decoders with `proof-core/Machine.lean`'s
   `Ode.readDigits` and `Ode.readInt` (`readNatBytes_matches_reader`,
   `readIntBytes_matches_reader`),
3. Mathematical refutation soundness (`RefuteMath.refutesBytes_sound`, anchored to
   `Ode.Arithmetic.refutes_sound`), and
4. Whole-program machine-code verification (`Ode.verify_all_sound`) for both
   x86-64 and AArch64.

Running this file checks a manifest of decoded `(statement, proof)` pairs without
calling any compiler, prover, or executing the submitted machine code.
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

deriving instance DecidableEq for Ode.Kind
deriving instance DecidableEq for Ode.Ensure
deriving instance DecidableEq for Ode.EnsureW
deriving instance DecidableEq for Ode.StackBits
deriving instance DecidableEq for Ode.ValArraySpec
deriving instance DecidableEq for Ode.Contract

def contractId : String := "fkvsi4j7qoduyigvjwwcnx74qshsxwq7knobdj2tbvdareur4sca"
def entrySymbol : String := "accord_" ++ contractId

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

/-- Whole-program machine-code guarantee for any linked world satisfying `job.fns`. -/
def Meaning (job : Job) (name : String) (arm : Bool) : Prop :=
  ∀ world, Linked world job.fns → ∃ pr, findProgram world name = some pr ∧
    ∀ initial, Loaded job.pieces initial → (order arm).clear world job.pieces initial →
      (order arm).pre pr initial →
      RunsPlain world ((order arm).perm job.pieces initial) pr (fun final =>
        (order arm).post job.defs initial final ∧ SoundReturn arm initial final) initial

/-- Certify a decoded `(job, name, arm)` against `Shape`, contract equality, and `verdictAll`. -/
theorem certify {job : Job} {f : Fn} {name : String} {arm : Bool}
    (sh : ShapeNew job.defs)
    (last : job.fns.getLast? = some f)
    (symbol : f.name = name)
    (contract : f.contract = order arm)
    (proof : verdictAll job.pieces job.defs job.fns = none) :
    Meaning job name arm := by
  intro world link
  obtain ⟨pr, found, meets⟩ := verify_all_sound world _ _ _ link proof f (List.mem_of_getLast? last)
  rw [symbol] at found
  rw [contract] at meets
  refine ⟨pr, found, ?_⟩
  intro initial loaded clear pre
  exact runsPlain_mono (fun _ post => ⟨post, observed sh post⟩) (meets initial loaded clear pre)

def receive (job : Job) (name : String) (arm : Bool) :
    Except String (PLift (Meaning job name arm)) := do
  job.checkSections none
  match last : job.fns.getLast? with
  | none => throw "no entry"
  | some f =>
    if hsh : checkShapeNew job.defs = true then
      if header : f.name = name ∧ f.contract = order arm then
        if proof : verdictAll job.pieces job.defs job.fns = none then
          return ⟨certify (checkShapeNew_sound hsh) last header.1 header.2 proof⟩
        else throw "proof"
      else throw "contract"
    else throw "equations"

end Refute

/-- Recipient CLI: checks a manifest of `TASK\tSYMBOL\tSTATEMENT\tPROOF` lines.
    Checks the decoded equations and contract header from the statement before
    parsing multi-megabyte proof files for failing statement controls; every
    passing job and proof control runs `Job.readPair` and `Refute.receive` in full. -/
def main (args : List String) : IO UInt32 := do
  let [table, arch, manifest] := args | return 2
  unless ["x86_64", "arm64"].contains arch do return 2
  let arm := arch == "arm64"
  let tab ← IO.ofExcept (Ode.readTable (← IO.FS.readFile table))
  let entries ← IO.FS.lines manifest
  if entries.isEmpty then return 2
  let mut ok := true
  for row in entries do
    let [task, name, statement, proof] := row.splitOn "\t" | return 2
    unless task == "refute_check" do return 2
    let job0 ← IO.ofExcept (← Job.readFile tab false {} statement)
    if !(RefuteBridge.checkShapeNew job0.defs) then
      ok := false
      IO.println "different equations"
    else
      match job0.fns.getLast? with
      | none =>
        ok := false
        IO.println "different no entry"
      | some f =>
        if !(decide (f.name = name ∧ f.contract = Refute.order arm)) then
          ok := false
          IO.println "different contract"
        else
          let job ← IO.ofExcept (← Job.readPair tab statement proof)
          match Refute.receive job name arm with
          | .ok _ => IO.println s!"{task} matches"
          | .error reason =>
            ok := false
            IO.println s!"different {reason}"
  return if ok then 0 else 1

#print axioms Refute.readDigitsOpt_matches_reader
#print axioms Refute.readNatBytes_matches_reader
#print axioms Refute.readIntBytes_matches_reader
#print axioms RefuteMath.refutesBytes_sound
#print axioms RefuteBridge.f0_gives
#print axioms Refute.observed
#print axioms Refute.certify
#print axioms Refute.receive
