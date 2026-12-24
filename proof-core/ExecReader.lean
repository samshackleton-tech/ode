import Reader
import ExecRead
import ExecVerify
import FnReader
/-!
# The verdict on a program (`odeverify ID FILE`)

The file is read as that of a function is (`FnReader`), and the text of its contract as one of a program (`ExecRead`). The proof has a section
for each function, which `verdictFrom` takes, and one for `_start`, in the records that are read here, which `verifyExec` takes.
What an acceptance means: `SoundProgram`.
-/
namespace Ode.ExecReader

open Ode Ode.Arithmetic Ode.ExecVerify

def splitPipe (s : String) : List String :=
  (s.splitOn "|").map fun p => p.trimAscii.toString

structure EProofAcc where
  places : List ExecPlace := []
  items : List EItem := []
  inPlace : Bool := false
  rowDict : Array Row := #[]

def onLastPlace (acc : EProofAcc) (f : ExecPlace → Except String ExecPlace) : Except String EProofAcc :=
  if !acc.inPlace then throw "refused: exec place field outside `eplace`"
  else match acc.places.reverse with
    | pl :: revBefore => do
      let pl' ← f pl
      pure { acc with places := revBefore.reverse ++ [pl'] }
    | [] => throw "refused: exec place field with no `eplace`"

def parseBoolWord (s : String) : Except String Bool :=
  if s == "true" || s == "1" then pure true
  else if s == "false" || s == "0" then pure false
  else throw s!"refused: expected bool (`true`/`false`), got `{s}`"

def parseExecLine (arm : Bool) (acc : EProofAcc) (line : String) : Except String EProofAcc := do
  if line.any invalidRecordChar then
    throw "refused: use ASCII spaces in a record and LF or CRLF between records"
  let fs := words line
  if fs.isEmpty then return acc
  match fs with
  | "d" :: ws =>
    let row ← readSparseRow ws
    pure { acc with rowDict := acc.rowDict.push row, inPlace := false }
  | ["eplace", pcS, nvS, spS, flS, eofS] =>
    let pc ← match recordNat pcS with | some n => pure n | none => throw s!"cannot read pc in `{line}`"
    let nv ← match recordNat nvS with | some n => pure n | none => throw s!"cannot read nvars in `{line}`"
    let sp ← match readInt spS with | some k => pure k | none => throw s!"cannot read spOff in `{line}`"
    let fl ← parseBoolWord flS
    let eof ← parseBoolWord eofS
    if acc.places.any (fun p => p.pc == pc) then
      throw s!"refused: duplicate `eplace` at pc {pc}"
    let pl : ExecPlace := {
      pc := pc, nvars := nv, spOff := sp, failed := fl, stdinEof := eof,
      keep := [], loopVars := [], facts := [], stdinPos := rowConst 0,
      stdoutRun := none, spans := [], decreases := rowConst 0
    }
    pure { acc with places := acc.places ++ [pl], inPlace := true }
  | "ekeep" :: regs =>
    let rs ← regs.mapM (regOn arm)
    onLastPlace acc fun pl => pure { pl with keep := pl.keep ++ rs }
  | ["eloop", reg, vidS] =>
    let r ← regOn arm reg
    let vid ← match recordNat vidS with | some n => pure n | none => throw s!"cannot read vid in `{line}`"
    onLastPlace acc fun pl => pure { pl with loopVars := pl.loopVars ++ [(r, vid)] }
  | ["efact", idS] =>
    let row ← lookupRow acc.rowDict idS
    onLastPlace acc fun pl => pure { pl with facts := pl.facts ++ [row] }
  | ["einpos", idS] =>
    let row ← lookupRow acc.rowDict idS
    onLastPlace acc fun pl => pure { pl with stdinPos := row }
  | ["edec", idS] =>
    let row ← lookupRow acc.rowDict idS
    onLastPlace acc fun pl => pure { pl with decreases := row }
  | "eout" :: szS :: _ =>
    let sz ← match recordNat szS with | some n => pure n | none => throw s!"cannot read eout size in `{line}`"
    match splitPipe (rest line 2) with
    | [exprS, idS] =>
      let ex ← readSExpr exprS
      let row ← lookupRow acc.rowDict idS
      onLastPlace acc fun pl => pure { pl with stdoutRun := some (ex, sz, row) }
    | _ => throw s!"refused: expected `eout SZ EXPR | ID` in `{line}`"
  | ["espan_in", offS, stIdS, lnIdS] =>
    let off ← match readInt offS with | some k => pure k | none => throw s!"cannot read offset in `{line}`"
    let st ← lookupRow acc.rowDict stIdS
    let ln ← lookupRow acc.rowDict lnIdS
    onLastPlace acc fun pl => pure { pl with spans := pl.spans ++ [.stdinSlice off st ln] }
  | "espan_sp" :: offS :: szS :: _ =>
    let off ← match readInt offS with | some k => pure k | none => throw s!"cannot read offset in `{line}`"
    let sz ← match recordNat szS with | some n => pure n | none => throw s!"cannot read size in `{line}`"
    let ex ← readSExpr (rest line 3)
    onLastPlace acc fun pl => pure { pl with spans := pl.spans ++ [.specBytes off sz ex] }
  | ["elive"] =>
    pure { acc with items := .live :: acc.items, inPlace := false }
  | ["esplit", pcS, idS] =>
    let pc ← match recordNat pcS with | some n => pure n | none => throw s!"cannot read pc in `{line}`"
    let row ← lookupRow acc.rowDict idS
    pure { acc with items := .split pc row :: acc.items, inPlace := false }
  | "efold" :: pcS :: offS :: defName :: brS :: peelS :: _ =>
    let pc ← match recordNat pcS with | some n => pure n | none => throw s!"cannot read pc in `{line}`"
    let off ← match readInt offS with | some k => pure k | none => throw s!"cannot read offset in `{line}`"
    let br ← parseBoolWord brS
    let peel ← parseBoolWord peelS
    let tail := rest line 6
    match splitPipe tail with
    | [exprS] =>
      let ex ← readSExpr exprS
      pure { acc with items := .fold pc off defName br peel ex none :: acc.items, inPlace := false }
    | [exprS, idS] =>
      let ex ← readSExpr exprS
      let row ← lookupRow acc.rowDict idS
      pure { acc with items := .fold pc off defName br peel ex (some row) :: acc.items, inPlace := false }
    | _ => throw s!"refused: expected `efold PC OFF DEF BRANCH PEEL EXPR [| ID]` in `{line}`"
  | "q" :: ws =>
    let (rs, ss) ← parseProofGroup acc.rowDict ws
    pure { acc with items := EItem.refute rs ss :: acc.items, inPlace := false }
  | "qdead" :: ws =>
    let (rs, ss) ← parseProofGroup acc.rowDict ws
    pure { acc with items := EItem.dead rs ss :: acc.items, inPlace := false }
  | _ => throw s!"refused: unknown `_start` proof record `{line}`"

def parseExecProofLines (arm : Bool) (lines : List String) : Except String ExecProof := do
  let acc ← lines.foldlM (parseExecLine arm) {}
  pure { places := acc.places, items := acc.items.reverse.toArray }

/-- Partition proof lines into pure-callee lines and the single `for _start` section's body lines. -/
def splitProofSections (lines : List String) : Except String (List String × List String) := do
  let mut pureRev : List String := []
  let mut startRev : List String := []
  let mut inStart : Bool := false
  let mut sawStart : Bool := false
  let mut sawAnyFor : Bool := false
  for line in lines do
    let fs := words line
    if fs.isEmpty then continue
    match fs with
    | ["for", "_start"] =>
      if sawStart then throw "refused: duplicate `for _start` section"
      sawStart := true
      inStart := true
      sawAnyFor := true
    | ["for", _] =>
      inStart := false
      sawAnyFor := true
      pureRev := line :: pureRev
    | _ =>
      if !sawAnyFor then throw s!"refused: a line of a proof before any `for NAME`: {line}"
      if inStart then startRev := line :: startRev
      else pureRev := line :: pureRev
  if !sawStart then throw "refused: missing proof section `for _start`"
  pure (pureRev.reverse, startRev.reverse)

/-- What an acceptance is about: the functions that are assumed to keep a contract, each with its text; the read-only
data; the functions of the statement; and the instructions of the program, `_start`. -/
structure Accepted where
  assumed : List (String × ByteArray)
  pieces : List Piece
  fns : List Fn
  start : List (Nat × Instr)

/-- The verdict: about the program's contract as it was read, with its own definitions first, whatever the lines of the
statement and the proof have been. -/
def conclude (table : MachineTable) (defs : List Def) (spec : ExecSpec) (texts : List ByteArray) (job : Job)
    (start : List (Nat × Instr)) (proof : ExecProof) : Except String Accepted := do
  if !closedDefs defs spec.outExpr then throw "refused: Carol's `.acc` definitions are not self-contained"
  let all := defs ++ job.defs
  let known ← Assumed.contracts table all job.assumed texts
  let own := FnReader.privateOf "_start" (job.fns.map Fn.name ++ ["_start"])
  let fns := FnReader.within own job.fns
  let start := start.map fun (k, i) => (k, FnReader.calling own i)
  if ¬ (fns.map Fn.name ++ ["_start"]).Nodup then throw "refused: two functions have one name"
  match verdictFrom job.pieces all known fns with
  | some why => throw (why.replace "_start." "")
  | none =>
    verifyExec all table.features spec (known ++ fns.map fun f => (f.name, f.contract)) ⟨"_start", 0, start⟩ proof
    return ⟨(job.assumed.map Prod.fst).zip texts, job.pieces, fns, start⟩

/-- The verdict on a program whose functions have been read, `_start` the last, each with its instructions, given the lines of
its proof. `defs`, `spec`: the contract that was chosen. -/
def settle (table : MachineTable) (defs : List Def) (spec : ExecSpec) (texts : List ByteArray) (job : Job) (proof : List String) :
    Except String Accepted := do
  let some start := job.fns.getLast? | throw "refused: a program without a function"
  if start.name != "_start" then throw s!"refused: the last function of a program is `_start`, and not `{start.name}`"
  if let some f := job.fns.find? fun f => f.code.isEmpty then throw s!"refused: `{f.name}` has no instructions"
  if ¬ (job.assumed.map Prod.fst ++ job.fns.map Fn.name).Nodup then throw "refused: two functions have one name"
  if let some d := job.defs.find? fun d => (defs.map Def.name).contains d.name then
    throw s!"refused: the program's proof defines `{d.name}`, which the chosen contract defines"
  let own := job.fns.dropLast.map fun f => (f.name, f.code.reverse)
  let (pieces, assumed) := (job.pieces, job.assumed)
  let (ofFns, ofStart) ← splitProofSections proof
  let job ← ofFns.foldlM (Job.line table true) { job with fns := job.fns.dropLast }
  let job ← job.finishChecked
  if !job.fns.isEmpty then job.checkSections none
  else if !ofFns.isEmpty then throw "refused: a proof of functions that the program does not have"
  -- whatever the lines of the proof were: these functions, with these instructions, and what else was read
  if job.fns.length != own.length then throw "refused: a proof of more functions, or of fewer"
  conclude table defs spec texts { job with pieces, assumed, fns := (job.fns.zip own).map fun (f, n, code) => { f with name := n, code } }
    start.code.reverse (← parseExecProofLines (table.rows.any fun r => r.name == "svc0") ofStart)

/-- The program in this file keeps the contract with the hash `id`, whose text is there, if the functions that it requires keep the
contracts in `texts`. -/
def verifyFile (table : MachineTable) (id : String) (file : ByteArray) (texts : List ByteArray) : Except String Accepted := do
  let o ← FnReader.delivered table id file
  let (defs, spec) ← (ExecRead.parseExecOcl o.arm o.contract).mapError ("refused: " ++ ·)
  let (job, given, proof) ← FnReader.said table o texts
  settle table defs spec given job proof

end Ode.ExecReader
