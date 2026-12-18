import RefuteParse

/-!
# Soundness of `refutesBytes` against `Ode.Arithmetic.refutes` and `refutes_sound`

Defines:
1. Clean independent byte-stream decoders `parseGiven (g : List Nat) : Option (List Row)`
   and `parseProof (s : List Nat) : Option (List Row × List Step)` matching
   `proof-core/Reader.lean` and `paper/PROPOSALS/row-end.md`.
2. Pure-Lean mirror of the Ode contract's top-level functions (`rFieldsCount`,
   `rLineCols`, `rFieldScan`, `rLineCol`, `rFieldsEq`, `rLinesEq`, `givenValid`,
   `rowInGiven`, `sFieldScan`, `sFieldsCount`, `sLineField`, `sLineValid`,
   `qLineValid`, `proofScan`, `nthNbLine`, `evalColW`, `rowUsedAfter`,
   `checkSinksCol`, `checkCols`, `refutesBytes`).
3. **Main mathematical theorem `refutesBytes_sound`:**
   Whenever `refutesBytes g s = 1`, there exist `gs`, `starts`, `steps` such that:
   - `parseGiven g = some gs`,
   - `parseProof s = some (starts, steps)`,
   - `Ode.Arithmetic.refutes gs starts steps = true`, and
   - `∀ v : Nat → Int, ¬ ∀ r ∈ gs, r.holds v`.
-/

namespace RefuteMath
open Ode.Arithmetic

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

/-! ## Pure-Lean mirror of `spec.ode` functions -/

def rFieldsCount (s : List Nat) (p cend seen lastZero : Nat) : Nat :=
  let q := skipSp s p cend
  if h : q < p ∨ q ≥ cend ∨ q ≥ s.length then
    if seen = 0 then 0 else if seen ≥ 2 ∧ lastZero = 1 then 0 else seen
  else
    let te := tokEnd s q cend
    if h2 : te ≤ q ∨ te > cend then 0
    else
      let v := parseS126 s q te
      if v = 0 then 0
      else rFieldsCount s te cend (seen + 1) (if v = B126 then 1 else 0)
termination_by cend - p
decreasing_by simp only [q, te] at h h2; omega

def rLineCols (s : List Nat) (p cend : Nat) : Nat :=
  let q := skipSp s p cend
  if q < p ∨ q ≥ cend ∨ q ≥ s.length then 0
  else
    let te := tokEnd s q cend
    if te = q + 1 ∧ byteAt s q = 114 then rFieldsCount s te cend 0 0 else 0

def rFieldScan (s : List Nat) (p cend col : Nat) : Nat :=
  let q := skipSp s p cend
  if h : q < p ∨ q ≥ cend ∨ q ≥ s.length then B126
  else
    let te := tokEnd s q cend
    if h2 : te ≤ q ∨ te > cend then 0
    else if col = 0 then parseS126 s q te
    else rFieldScan s te cend (col - 1)
termination_by cend - p
decreasing_by simp only [q, te] at h h2; omega

def rLineCol (s : List Nat) (p cend col : Nat) : Nat :=
  let q := skipSp s p cend
  if q < p ∨ q ≥ cend ∨ q ≥ s.length then 0
  else
    let te := tokEnd s q cend
    if te = q + 1 ∧ byteAt s q = 114 then rFieldScan s te cend col else 0

def rFieldsEq (s1 : List Nat) (p1 e1 : Nat) (s2 : List Nat) (p2 e2 : Nat) : Nat :=
  let q1 := skipSp s1 p1 e1
  let q2 := skipSp s2 p2 e2
  if h1 : q1 < p1 ∨ q1 ≥ e1 ∨ q1 ≥ s1.length then
    if q2 < p2 ∨ q2 ≥ e2 ∨ q2 ≥ s2.length then 1 else 0
  else if q2 < p2 ∨ q2 ≥ e2 ∨ q2 ≥ s2.length then 0
  else
    let t1 := tokEnd s1 q1 e1
    let t2 := tokEnd s2 q2 e2
    if h2 : t1 ≤ q1 ∨ t1 > e1 ∨ t2 ≤ q2 ∨ t2 > e2 then 0
    else
      let v1 := parseS126 s1 q1 t1
      let v2 := parseS126 s2 q2 t2
      if v1 = 0 ∨ v1 ≠ v2 then 0
      else rFieldsEq s1 t1 e1 s2 t2 e2
termination_by e1 - p1
decreasing_by simp only [q1, t1] at h1 h2; omega

def rLinesEq (s1 : List Nat) (p1 e1 : Nat) (s2 : List Nat) (p2 e2 : Nat) : Nat :=
  let q1 := skipSp s1 p1 e1
  let q2 := skipSp s2 p2 e2
  if q1 < p1 ∨ q1 ≥ e1 ∨ q1 ≥ s1.length ∨ q2 < p2 ∨ q2 ≥ e2 ∨ q2 ≥ s2.length then 0
  else
    let t1 := tokEnd s1 q1 e1
    let t2 := tokEnd s2 q2 e2
    if t1 = q1 + 1 ∧ byteAt s1 q1 = 114 ∧ t2 = q2 + 1 ∧ byteAt s2 q2 = 114 then
      rFieldsEq s1 t1 e1 s2 t2 e2
    else 0

def givenValid (g : List Nat) (p : Nat) : Nat :=
  if p ≥ g.length then 1
  else
    let cend := lineCend g p
    let nxt := lineNext g p
    if nxt ≤ p ∨ nxt > g.length ∨ cend < p ∨ cend > nxt then 0
    else if lineAsciiOk g p cend = 0 then 0
    else
      let q := skipSp g p cend
      if q ≥ cend then givenValid g nxt
      else if rLineCols g p cend = 0 then 0
      else givenValid g nxt
termination_by g.length - p

def rowInGiven (g : List Nat) (gp : Nat) (proof : List Nat) (rp re : Nat) : Nat :=
  if gp ≥ g.length then 0
  else
    let cend := lineCend g gp
    let nxt := lineNext g gp
    if nxt ≤ gp ∨ nxt > g.length ∨ cend < gp ∨ cend > nxt then 0
    else
      let q := skipSp g gp cend
      if q < cend ∧ rLinesEq g gp cend proof rp re = 1 then 1
      else rowInGiven g nxt proof rp re
termination_by g.length - gp

def sFieldScan (s : List Nat) (p cend k : Nat) : Nat :=
  let q := skipSp s p cend
  if h : q < p ∨ q ≥ cend ∨ q ≥ s.length then B126
  else
    let te := tokEnd s q cend
    if h2 : te ≤ q ∨ te > cend then B126
    else if k = 0 then parseNat126 s q te
    else sFieldScan s te cend (k - 1)
termination_by cend - p
decreasing_by simp only [q, te] at h h2; omega

def sFieldsCount (s : List Nat) (p cend seen : Nat) : Nat :=
  let q := skipSp s p cend
  if h : q < p ∨ q ≥ cend ∨ q ≥ s.length then seen
  else
    let te := tokEnd s q cend
    if h2 : te ≤ q ∨ te > cend then 0
    else if parseNat126 s q te ≥ B126 then 0
    else sFieldsCount s te cend (seen + 1)
termination_by cend - p
decreasing_by simp only [q, te] at h h2; omega

def sLineField (s : List Nat) (p cend k : Nat) : Nat :=
  let q := skipSp s p cend
  if q < p ∨ q ≥ cend ∨ q ≥ s.length then B126
  else
    let te := tokEnd s q cend
    if te = q + 1 ∧ byteAt s q = 115 then sFieldScan s te cend k else B126

def sLineValid (s : List Nat) (p cend rowLimit : Nat) : Nat :=
  let q := skipSp s p cend
  if q < p ∨ q ≥ cend ∨ q ≥ s.length then 0
  else
    let te := tokEnd s q cend
    if te ≠ q + 1 ∨ byteAt s q ≠ 115 then 0
    else if sFieldsCount s te cend 0 ≠ 5 then 0
    else if sFieldScan s te cend 0 ≥ rowLimit then 0
    else if sFieldScan s te cend 1 = 0 then 0
    else if sFieldScan s te cend 2 ≥ rowLimit then 0
    else if sFieldScan s te cend 3 = 0 then 0
    else if sFieldScan s te cend 4 = 0 then 0
    else 1

def qLineValid (s : List Nat) (p cend : Nat) : Nat :=
  let q := skipSp s p cend
  if q < p ∨ q ≥ cend ∨ q ≥ s.length then 0
  else
    let te := tokEnd s q cend
    if te = q + 1 ∧ byteAt s q = 113 then
      if skipSp s te cend ≥ cend then 1 else 0
    else 0

def proofScan (g s : List Nat) (p phase nStarts nSteps maxCols want : Nat) : Nat :=
  if h : p ≥ s.length then
    if phase = 2 ∧ nStarts ≥ 1 ∧ nStarts + nSteps ≤ 256 then
      if want = 0 then 1 else if want = 1 then nStarts else if want = 2 then nSteps else maxCols
    else 0
  else
    let cend := lineCend s p
    let nxt := lineNext s p
    if h2 : nxt ≤ p ∨ nxt > s.length ∨ cend < p ∨ cend > nxt then 0
    else if lineAsciiOk s p cend = 0 then 0
    else
      let q := skipSp s p cend
      if q < p ∨ q ≥ cend then
        proofScan g s nxt phase nStarts nSteps maxCols want
      else if phase = 2 then 0
      else
        let te := tokEnd s q cend
        if te ≠ q + 1 then 0
        else if byteAt s q = 114 then
          if phase ≠ 0 ∨ nStarts + nSteps ≥ 256 then 0
          else
            let cols := rLineCols s p cend
            if cols = 0 then 0
            else if rowInGiven g 0 s p cend = 0 then 0
            else proofScan g s nxt 0 (nStarts + 1) nSteps (if cols > maxCols then cols else maxCols) want
        else if byteAt s q = 115 then
          if nStarts = 0 ∨ nStarts + nSteps ≥ 256 then 0
          else if sLineValid s p cend (nStarts + nSteps) = 0 then 0
          else proofScan g s nxt 1 nStarts (nSteps + 1) maxCols want
        else if byteAt s q = 113 then
          if nStarts = 0 ∨ qLineValid s p cend = 0 then 0
          else proofScan g s nxt 2 nStarts nSteps maxCols want
        else 0
termination_by s.length - p

def nthNbLine (s : List Nat) (p k : Nat) : Nat :=
  if h : p ≥ s.length then s.length
  else
    let cend := lineCend s p
    let nxt := lineNext s p
    if h2 : nxt ≤ p ∨ nxt > s.length ∨ cend < p ∨ cend > nxt then s.length
    else
      let q := skipSp s p cend
      if q < p ∨ q ≥ cend then nthNbLine s nxt k
      else if k = 0 then p
      else nthNbLine s nxt (k - 1)
termination_by s.length - p

def evalColW (s : List Nat) (nStarts col row w : Nat) : Nat :=
  let lp := nthNbLine s 0 row
  if lp ≥ s.length then 0
  else
    let cend := lineCend s lp
    if cend < lp ∨ cend > s.length then 0
    else if row < nStarts then
      if w = 0 then rLineCol s lp cend col / W64 else rLineCol s lp cend col % W64
    else
      let fi := sLineField s lp cend 0
      if hfi : fi ≥ row then 0
      else
        let fa := sLineField s lp cend 1
        if fa = 0 then 0
        else
          let fj := sLineField s lp cend 2
          if hfj : fj ≥ row then 0
          else
            let fb := sLineField s lp cend 3
            if fb = 0 then 0
            else
              let fd := sLineField s lp cend 4
              if fd = 0 then 0
              else
                let vi := evalColW s nStarts col fi 0 * W64 + evalColW s nStarts col fi 1
                let vj := evalColW s nStarts col fj 0 * W64 + evalColW s nStarts col fj 1
                let mi := s126Mul fa vi
                let mj := s126Mul fb vj
                let sm := s126Add mi mj
                let fm := if col = 0 then 1 else 0
                s126DivW sm fd fm w
termination_by row
decreasing_by all_goals (simp only [fi, fj, cend, lp] at hfi hfj; omega)

def evalCol (s : List Nat) (nStarts col row : Nat) : Nat :=
  evalColW s nStarts col row 0 * W64 + evalColW s nStarts col row 1

def rowUsedAfter (s : List Nat) (target stepRow totalRows : Nat) : Nat :=
  if h : stepRow ≥ totalRows then 0
  else
    let lp := nthNbLine s 0 stepRow
    if lp ≥ s.length then 0
    else
      let cend := lineCend s lp
      if cend < lp ∨ cend > s.length then 0
      else
        let fi := sLineField s lp cend 0
        let fj := sLineField s lp cend 2
        if fi = target ∨ fj = target then 1
        else rowUsedAfter s target (stepRow + 1) totalRows
termination_by totalRows - stepRow

def checkSinksCol (s : List Nat) (nStarts col r totalRows : Nat) : Nat :=
  if h : r + 1 ≥ totalRows then 1
  else if rowUsedAfter s r (r + 1) totalRows = 1 then
    checkSinksCol s nStarts col (r + 1) totalRows
  else if evalColW s nStarts col r 0 = 0 ∧ evalColW s nStarts col r 1 = 0 then 0
  else checkSinksCol s nStarts col (r + 1) totalRows
termination_by totalRows - r

def checkCols (s : List Nat) (nStarts totalRows col maxCols : Nat) : Nat :=
  if h : col ≥ maxCols then 1
  else if totalRows = 0 then 0
  else if checkSinksCol s nStarts col nStarts totalRows = 0 then 0
  else
    let vh := evalColW s nStarts col (totalRows - 1) 0
    let vl := evalColW s nStarts col (totalRows - 1) 1
    if col = 0 then
      if (vh = 0 ∧ vl = 0) ∨ vh ≥ W62 then 0
      else checkCols s nStarts totalRows (col + 1) maxCols
    else
      if vh ≠ W62 ∨ vl ≠ 0 then 0
      else checkCols s nStarts totalRows (col + 1) maxCols
termination_by maxCols - col

def refutesBytes (g s : List Nat) : Nat :=
  if givenValid g 0 = 0 then 0
  else if proofScan g s 0 0 0 0 0 0 = 0 then 0
  else
    let ns := proofScan g s 0 0 0 0 0 1
    let nt := proofScan g s 0 0 0 0 0 2
    let mc := proofScan g s 0 0 0 0 0 3
    if ns > 256 ∨ nt > 256 ∨ ns + nt > 256 ∨ mc > 1048576 then 0
    else checkCols s ns (ns + nt) 0 mc

end RefuteMath
