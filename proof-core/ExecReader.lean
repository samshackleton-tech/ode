import Reader
import ExecRead
import ExecVerify
/-!
# Grade A Executable Verification CLI Reader (`odeverify --exec`)

Reads Carol's chosen raw canonical `.acc` bytes, the executable's embedded `.accord` bytes, the decoded
statement (pure callees + `_start` instructions), and the embedded proof (pure callee sections + `for _start`),
then invokes:
1. `ExecRead.parseExecOcl` directly on Carol's raw `.acc` bytes (requiring exact byte equality with embedded `.accord`),
2. `verdictAll` on all pure callees under `execDefs ++ extraDefs`, and
3. `ExecVerify.verifyExec` on `_start`.

Backed directly by `Ode.verify_all_sound` and `Ode.SoundExec.verifyExecBytes_sound_closed`.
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

/-- A runner can assume only explicitly selected calls. They precede the
    real functions, have no body or evidence and use the C convention.
    An executable has no such premises. -/
private def declaration (f : Fn) : Bool :=
  let c := f.contract
  f.name.startsWith "accord_" && f.name.length == 59 &&
  (f.name.toList.drop 7).all (fun x => x.isLower || ('2' ≤ x && x ≤ '7')) &&
  f.code.isEmpty && f.proof.isEmpty && f.checks.isEmpty && f.places.isEmpty && f.piece.isNone &&
  c.customArgs.isNone && c.customRet.isNone && c.customKeeps.isNone && c.customKeepsVec.isNone &&
  c.decreases.isNone && c.stackBits.isNone && c.callingOk

def verifyExecCli (table : MachineTable) (expectedOclPath embeddedOclPath statementPath proofPath : System.FilePath)
    (imports : List String) : IO (Except String Unit) := do
  let expectedBytes ← IO.FS.readBinFile expectedOclPath
  let embeddedBytes ← IO.FS.readBinFile embeddedOclPath
  if expectedBytes != embeddedBytes then
    return .error "refused: embedded `.accord` bytes do not match Carol's chosen contract"
  let job0 ← match ← Job.readFile table false {} statementPath with
    | .ok j => pure j
    | .error e => return .error e
  let (pureFns, startFn) ← match job0.fns.reverse with
    | last :: revBefore =>
      if last.name != "_start" then
        return .error s!"refused: last function in executable statement must be `_start`, got `{last.name}`"
      pure (revBefore.reverse, last)
    | [] => return .error "refused: executable statement has no functions"
  if startFn.code.isEmpty then
    return .error "refused: `_start` has no instructions"
  let tableArm := table.rows.any fun r => r.name == "svc0"
  if startFn.contract.arm64 != tableArm then
    return .error "refused: `_start` architecture does not match instruction table"
  if pureFns.any (fun f => f.contract.arm64 != tableArm) then
    return .error "refused: pure callee architecture does not match instruction table"
  let assumed := pureFns.take imports.length
  if assumed.map Fn.name != imports || !assumed.all declaration || !allDistinctStr (job0.fns.map Fn.name) then
    return .error "refused: expected the selected declarations followed by distinct functions"
  let bodies := pureFns.drop imports.length
  let (execDefs, execSpec) ← match ExecRead.parseExecOcl tableArm expectedBytes with
    | .ok ds => pure ds
    | .error e => return .error s!"refused: {e}"
  if !closedDefs execDefs execSpec.outExpr then
    return .error "refused: Carol's `.acc` definitions are not self-contained"
  let execNames := execDefs.map Def.name
  for d in job0.defs do
    if execNames.contains d.name then
      return .error s!"refused: statement `def {d.name}` collides with Carol's `.acc` definition"
  let allDefs := execDefs ++ job0.defs
  let some proofText := String.fromUTF8? (← IO.FS.readBinFile proofPath)
    | return .error "refused: expected UTF-8 in proof file"
  let proofLines := proofText.lines.toList.map (·.toString)
  let (pureLines, startLines) ← match splitProofSections proofLines with
    | .ok ps => pure ps
    | .error e => return .error e
  -- A proof cannot speak of an assumption, even with an empty section.
  let pureJob ← match pureLines.foldlM (fun j s => Job.line table true j s) { job0 with fns := bodies } with
    | .error e => return .error e
    | .ok j =>
      match j.finishChecked with
      | .error e => return .error e
      | .ok jf => pure jf
  if !pureJob.fns.isEmpty then
    if let .error e := pureJob.checkSections none then
      return .error e
  else if !pureLines.isEmpty then
    return .error "refused: unexpected pure proof lines when executable has no pure callees"
  let ep ← match parseExecProofLines tableArm startLines with
    | .ok p => pure p
    | .error e => return .error e
  if !pureJob.fns.isEmpty then
    if let some why := verdictAll pureJob.pieces allDefs pureJob.fns then
      return .error why
  let callees := pureFns.map fun f => (f.name, f.contract)
  let startProg : Program := { name := "_start", base := 0, code := startFn.code.reverse }
  match verifyExec allDefs table.features execSpec callees startProg ep with
  | .ok () => return .ok ()
  | .error e => return .error e

end Ode.ExecReader
