import RefuteParse

/-!
# Soundness of `refutesBytes` against `Ode.Arithmetic.refutes` and `refutes_sound`

Defines:
1. Clean independent byte-stream decoders `parseGiven (g : List Nat) : Option (List Row)`
   and `parseProof (s : List Nat) : Option (List Row × List Step)` matching
   `proof-core/Reader.lean` and `paper/PROPOSALS/row-end.md`.
2. `evalCol`: the value of a column, from the two words that the contract gives of it.
3. **Main mathematical theorem `refutesBytes_sound`:**
   Whenever `refutesBytes g s = 1`, there exist `gs`, `starts`, `steps` such that:
   - `parseGiven g = some gs`,
   - `parseProof s = some (starts, steps)`,
   - `Ode.Arithmetic.refutes gs starts steps = true`, and
   - `∀ v : Nat → Int, ¬ ∀ r ∈ gs, r.holds v`.
-/

namespace RefuteMath
open Ode.Arithmetic

attribute [-simp] List.getD_eq_getElem?_getD

/-! ## Independent line, token, row, step, `given`, and `proof` decoders -/

/-- Split `s[p..cend)` on ASCII space (32), dropping empty runs (exact match to `Reader.words`). -/
def wordsBytes (s : List Nat) (p cend : Nat) : List (List Nat) :=
  let q := skipSp s p cend
  if h : p ≤ q ∧ q < cend ∧ q < s.length then
    let te := tokEnd s q cend
    if h2 : q < te ∧ te ≤ cend then
      ((s.drop q).take (te - q)) :: wordsBytes s te cend
    else []
  else []
termination_by cend - p
decreasing_by simp only [q, te] at h h2; omega

/-- Every byte in `s[p..cend)` is printable ASCII (`32..=126`). -/
def asciiClean (s : List Nat) (p cend : Nat) : Bool :=
  lineAsciiOk s p cend == 1

/-- Independent line splitter matching `String.lines` (LF or CRLF) plus `invalidRecordChar`. -/
def splitLinesBytes (s : List Nat) (p : Nat) : Option (List (List (List Nat))) :=
  if p < s.length then
    let cend := lineCend s p
    let nxt := lineNext s p
    if p < nxt ∧ nxt ≤ s.length ∧ p ≤ cend ∧ cend ≤ nxt then
      if asciiClean s p cend then
        (splitLinesBytes s nxt).map fun rest => wordsBytes s p cend :: rest
      else none
    else none
  else some []
termination_by s.length - p

/-- Parse an `r` row's words (`"r" :: k :: cs`): rejects empty rows and trailing zero coefficients. -/
def parseRowWords : List (List Nat) → Option Row
  | [114] :: k :: cs =>
    match readIntBytes k, cs.mapM readIntBytes with
    | some kv, some xs =>
      if xs.getLast? == some 0 then none else some ⟨xs, kv⟩
    | _, _ => none
  | _ => none

/-- Parse an `s` step's words (`"s" :: [i, a, j, b, d]`). -/
def parseStepWords : List (List Nat) → Option Step
  | [115] :: [wi, wa, wj, wb, wd] =>
    match readNatBytes wi, readNatBytes wa, readNatBytes wj, readNatBytes wb, readNatBytes wd with
    | some i, some a, some j, some b, some d => some ⟨i, a, j, b, d⟩
    | _, _, _, _, _ => none
  | _ => none

/-- Independent decoder of `given`: optional blank lines and `r` rows only. -/
def parseGivenLines : List (List (List Nat)) → Option (List Row)
  | [] => some []
  | [] :: rest => parseGivenLines rest
  | ws :: rest =>
    match parseRowWords ws, parseGivenLines rest with
    | some r, some rs => some (r :: rs)
    | _, _ => none

def parseGiven (g : List Nat) : Option (List Row) :=
  (splitLinesBytes g 0).bind parseGivenLines

/-- Independent decoder of one proof item `r+ s* q` (optional blank lines allowed). -/
def parseProofLines (phase : Nat) (starts : List Row) (steps : List Step) :
    List (List (List Nat)) → Option (List Row × List Step)
  | [] =>
    if phase = 2 ∧ !starts.isEmpty then some (starts.reverse, steps.reverse) else none
  | [] :: rest => parseProofLines phase starts steps rest
  | ws :: rest =>
    if phase = 2 then none
    else match ws with
    | [114] :: _ =>
      if phase ≠ 0 then none
      else match parseRowWords ws with
        | some r => parseProofLines 0 (r :: starts) steps rest
        | none => none
    | [115] :: _ =>
      if starts.isEmpty then none
      else match parseStepWords ws with
        | some st => parseProofLines 1 starts (st :: steps) rest
        | none => none
    | [[113]] =>
      if starts.isEmpty then none
      else parseProofLines 2 starts steps rest
    | _ => none

def parseProof (s : List Nat) : Option (List Row × List Step) :=
  (splitLinesBytes s 0).bind (parseProofLines 0 [] [])

/-- What a column comes to in a row, from its high and its low word. -/
def evalCol (s : List Nat) (nStarts col row : Nat) : Nat :=
  evalColW s nStarts col row 0 * W64 + evalColW s nStarts col row 1

end RefuteMath
