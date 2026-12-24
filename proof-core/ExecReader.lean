import Reader
import ExecRead
import ExecVerify
import FnReader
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
  let own := FnReader.privateOf "_start" job.fns
  let fns := FnReader.within own job.fns
  let start := start.map fun (k, i) => (k, FnReader.calling own i)
  match verdictFrom job.pieces all known fns with
  | some why => throw (why.replace "_start." "")
  | none =>
    verifyExec all table.features spec (known ++ fns.map fun f => (f.name, f.contract)) ⟨"_start", 0, start⟩ proof
    return ⟨(job.assumed.map Prod.fst).zip texts, job.pieces, fns, start⟩

/-- The program keeps the contract in `chosen`, if the functions that it calls, that are not there, and that are assumed to
keep the contracts in `texts`, do. `SoundFn.verifyProgram_sound` says what that means. -/
def verifyProgram (table : MachineTable) (chosen statement proof : ByteArray) (texts : List ByteArray) :
    Except String Accepted := do
  let arm64 := table.rows.any fun r => r.name == "svc0"
  let (defs, spec) ← match ExecRead.parseExecOcl arm64 chosen with
    | .ok read => pure read
    | .error e => throw s!"refused: {e}"
  let job ← (← FnReader.records "statement" statement).foldlM (Job.line table false) {}
  let some start := job.fns.getLast? | throw "refused: executable statement has no functions"
  if start.name != "_start" then throw s!"refused: last function in executable statement must be `_start`, got `{start.name}`"
  if start.code.isEmpty then throw "refused: `_start` has no instructions"
  if job.fns.any fun f => f.contract.arm64 != arm64 then throw "refused: a function of the executable is for the other machine"
  if ¬ (job.assumed.map Prod.fst ++ job.fns.map Fn.name).Nodup then throw "refused: two functions have one name"
  if let some d := job.defs.find? fun d => (defs.map Def.name).contains d.name then
    throw s!"refused: statement `def {d.name}` collides with Carol's `.acc` definition"
  let (ofFns, ofStart) ← splitProofSections (← FnReader.records "proof" proof)
  let job ← ofFns.foldlM (Job.line table true) { job with fns := job.fns.dropLast }
  let job ← job.finishChecked
  if !job.fns.isEmpty then job.checkSections none
  else if !ofFns.isEmpty then throw "refused: unexpected pure proof lines when executable has no pure callees"
  conclude table defs spec texts job start.code.reverse (← parseExecProofLines arm64 ofStart)

end Ode.ExecReader
