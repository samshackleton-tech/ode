import SoundExec
import ExecReader
import Arith256Model
import Arith256Bridge3

/-!
# Recipient executable receipt for the standalone `arith256-verify` static Linux binary

Connects:
1. Direct parsing of Carol's raw `carol_arith256_verify.acc` bytes inside Lean
   (`ExecRead.parseExecOcl`) and exact byte equality against the executable's
   embedded `.accord` section,
2. All 64 canonical contract equations (`Arith256Bridge.Shape`, `Arith256Bridge.f0_gives`),
3. Sparse 254-bit Report-269 multi-section stream soundness (`Arith256Model.streamOk_sound`,
   anchored to `Ode.Arithmetic.refutes` and `Ode.Arithmetic.refutes_sound`),
4. Whole-program pure callee verification (`Ode.verify_all_sound`), and
5. Standalone static Linux ELF64 executable verification (`Ode.SoundExec.verifyExecBytes_sound_closed`)
   across both x86-64 and AArch64.
-/

namespace Arith256Exec
open Ode Ode.Arithmetic Ode.ExecVerify Ode.SoundExec Ode.ExecReader
open Arith256Eval Arith256Spec Arith256Model Arith256Bridge

deriving instance DecidableEq for Ode.ExecSpec

def execOrder (arm : Bool) : ExecSpec :=
  { arm64 := arm,
    stack := 1200128,
    maxStdin := some 1048576,
    outExpr := .call "f0" (.cons (.name "stdin") .nil),
    needs := [] }

/-- Process-level soundness consequence for the standalone static Linux executable
    `arith256-verify`:
    1. If a Linux I/O error occurred, the process exits with a nonzero status in `[1, 255]`.
    2. Otherwise, it exits `0`, consumes all of `stdin`, writes the 1-byte verdict
       `[streamOk stdin]` to `stdout`, and whenever `stdout` is `[1]`, `stdin` decodes
       under `parseArith256Stream` to a non-empty list of `(given, starts, steps)` groups
       every one of which passes `Ode.Arithmetic.refutes` and has no satisfying integer
       assignment. -/
def SoundProcess (input : List Byte) (code : Nat) (io : IoState) : Prop :=
  if io.failed then 1 ≤ code ∧ code < 256
  else
    code = 0 ∧ io.stdin = [] ∧
    io.stdout.map (·.val) = execOut (input.map (·.val)) ∧
    (io.stdout.map (·.val) = [1] →
      ∃ groups, parseArith256Stream (input.map (·.val)) = some groups ∧ groups ≠ [] ∧
        ∀ grp ∈ groups,
          Ode.Arithmetic.refutes grp.1 grp.2.1 grp.2.2 = true ∧
          ∀ v : Nat → Int, ¬ ∀ r ∈ grp.1, r.holds v)

theorem observed {arm : Bool} {defs : List Def} {input : List Byte} {code : Nat} {io : IoState}
    (sh : Shape defs) (hpost : ExecPost (execOrder arm) defs input code io) :
    SoundProcess input code io := by
  unfold ExecPost at hpost
  unfold SoundProcess
  cases hfl : io.failed with
  | true =>
    simp only [hfl, ↓reduceIte] at hpost ⊢
    exact hpost
  | false =>
    simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hpost ⊢
    obtain ⟨hc0, hin0, out, hval, hout⟩ := hpost
    have hv := f0_gives sh (input.map (·.val))
    have heq : out = execOut (input.map (·.val)) := bytes_inj (hval.unique hv)
    refine ⟨hc0, hin0, hout.trans heq, fun h1 => ?_⟩
    have hok : streamOk (input.map (·.val)) = 1 := by
      have : [streamOk (input.map (·.val))] = [1] := (hout.trans heq).symm.trans h1
      exact (List.cons.inj this).1
    exact streamOk_sound (input.map (·.val)) hok

/-- Whole-executable guarantee for any linked static Linux world whose pure functions
    match `pureFns` and whose `_start` program `startProg` runs on `input`
    (`input.length ≤ 1048576`). -/
def Meaning (pieces : List Piece) (pureFns : List Fn) (startProg : Program) (arm : Bool) : Prop :=
  ∀ world, Linked world pureFns →
    ∀ (input : List Byte) (s0 : State),
      input.length ≤ 1048576 →
      Loaded pieces s0 →
      ExecClear world pieces 1200128 s0 →
      ExecEntry 1200128 startProg s0 →
      RunsExec world pieces arm (execPerm 1200128 pieces s0) startProg
        (SoundProcess input) s0 { stdin := input, stdout := [], failed := false }

theorem certify
    {pieces : List Piece} {features : List (String × List String)} {arm : Bool}
    {expectedOcl embeddedOcl : ByteArray}
    {execDefs extraDefs : List Def} {execSpec : ExecSpec}
    {pureFns : List Fn} {startProg : Program} {ep : ExecProof}
    (hparse : ExecRead.parseExecOcl arm expectedOcl = .ok (execDefs, execSpec))
    (hbytes : (expectedOcl == embeddedOcl) = true)
    (hshape : Shape execDefs)
    (hspec : execSpec = execOrder arm)
    (hclosed : closedDefs execDefs execSpec.outExpr = true)
    (hpure : verdictAll pieces (execDefs ++ extraDefs) pureFns = none)
    (hver : verifyExec (execDefs ++ extraDefs) features execSpec
      (pureFns.map fun f => (f.name, f.contract)) startProg ep = .ok ()) :
    Meaning pieces pureFns startProg arm := by
  intro world hlinked
  have hcallees : ∀ nm c, (nm, c) ∈ pureFns.map (fun f => (f.name, f.contract)) →
      ∃ q, findProgram world nm = some q ∧ q.fits ∧ Meets world pieces c (execDefs ++ extraDefs) q := by
    intro nm c hmem
    obtain ⟨f, hf, hpair⟩ := List.mem_map.mp hmem
    have hnm : f.name = nm := congrArg Prod.fst hpair
    have hc : f.contract = c := congrArg Prod.snd hpair
    obtain ⟨q, hfound, hmeets⟩ := verify_all_sound world pieces (execDefs ++ extraDefs) pureFns hlinked hpure f hf
    obtain ⟨q', hfound', _, hfits⟩ := hlinked f hf
    rw [hfound] at hfound'
    injection hfound' with hqq; subst hqq
    exact ⟨q, hnm ▸ hfound, hfits, hc ▸ hmeets⟩
  have hmeets := verifyExecBytes_sound_closed hparse hbytes hclosed hcallees hver
  rw [hspec] at hmeets
  intro input s0 hlen hload hclear hent
  have hmax : ∀ m, (execOrder arm).maxStdin = some m → input.length ≤ m := by
    intro m hm; simp [execOrder] at hm; subst hm; exact hlen
  exact RunsExec.weaken (fun code io hp => observed hshape hp)
    (hmeets input s0 hmax hload hclear hent)

def receive
    (pieces : List Piece) (features : List (String × List String)) (arm : Bool)
    (expectedOcl embeddedOcl : ByteArray) (extraDefs : List Def)
    (pureFns : List Fn) (startProg : Program) (ep : ExecProof) :
    Except String (PLift (Meaning pieces pureFns startProg arm)) := do
  if hbytes : (expectedOcl == embeddedOcl) = true then
    match hparse : ExecRead.parseExecOcl arm expectedOcl with
    | .error e => throw s!"ocl: {e}"
    | .ok (execDefs, execSpec) =>
      if hshape : checkShape execDefs = true then
        if hspec : execSpec = execOrder arm then
          if hclosed : closedDefs execDefs execSpec.outExpr = true then
            if hpure : verdictAll pieces (execDefs ++ extraDefs) pureFns = none then
              match hver : verifyExec (execDefs ++ extraDefs) features execSpec
                  (pureFns.map fun f => (f.name, f.contract)) startProg ep with
              | .ok () =>
                return ⟨certify hparse hbytes (checkShape_sound hshape) hspec hclosed hpure hver⟩
              | .error e => throw s!"exec: {e}"
            else throw "pure-proof"
          else throw "open-def"
        else throw "header"
      else throw "equations"
  else throw "ocl-bytes"

end Arith256Exec

/-- Standalone recipient CLI:
    `Arith256Exec TABLE ARCH MANIFEST`
    where each line of `MANIFEST` has `LABEL\tEXPECTED_OCL\tEMBEDDED_OCL\tSTATEMENT\tPROOF`.
    Checks Carol's chosen `.acc` bytes, embedded `.accord` bytes, all 64 canonical
    equations (`Shape`), header (`execOrder`), pure callee proofs (`verdictAll`), and
    `_start` proof (`verifyExec`). No compiler, prover, or execution of submitted
    machine code is used. -/
private def checkOne (tab : Ode.MachineTable) (arm : Bool)
    (expectedPath embeddedPath statementPath proofPath : System.FilePath) : IO (Bool × String) := do
  let expectedBytes ← IO.FS.readBinFile expectedPath
  let embeddedBytes ← IO.FS.readBinFile embeddedPath
  if expectedBytes != embeddedBytes then
    return (false, "different ocl-bytes")
  let (execDefs, execSpec) ← match Ode.ExecRead.parseExecOcl arm expectedBytes with
    | .ok ds => pure ds
    | .error e => return (false, s!"different ocl: {e}")
  if !(Arith256Bridge.checkShape execDefs) then
    return (false, "different equations")
  if !(decide (execSpec = Arith256Exec.execOrder arm)) then
    return (false, "different header")
  if !(Ode.ExecVerify.closedDefs execDefs execSpec.outExpr) then
    return (false, "different open-def")
  let job0 ← match ← Job.readFile tab false {} statementPath with
    | .ok j => pure j
    | .error e => return (false, s!"different statement: {e}")
  let (pureFns0, startFn) ← match job0.fns.reverse with
    | last :: revBefore =>
      if last.name != "_start" then return (false, "different no-start")
      pure (revBefore.reverse, last)
    | [] => return (false, "different empty-statement")
  if startFn.code.isEmpty || startFn.contract.arm64 != arm ||
      pureFns0.any (fun f => f.contract.arm64 != arm) ||
      !(Ode.ExecVerify.allDistinctStr (job0.fns.map Ode.Fn.name)) then
    return (false, "different arch-or-names")
  let execNames := execDefs.map Ode.Def.name
  if job0.defs.any (fun d => execNames.contains d.name) then
    return (false, "different def-collision")
  let some proofText := String.fromUTF8? (← IO.FS.readBinFile proofPath)
    | return (false, "different proof-utf8")
  let proofLines := proofText.lines.toList.map fun l => l.toString
  let (pureLines, startLines) ← match Ode.ExecReader.splitProofSections proofLines with
    | .ok ps => pure ps
    | .error e => return (false, s!"different proof-split: {e}")
  let pureJob ← match pureLines.foldlM (fun j s => Job.line tab true j s) { job0 with fns := pureFns0 } with
    | .error e => return (false, s!"different pure-proof-read: {e}")
    | .ok j =>
      match j.finishChecked with
      | .error e => return (false, s!"different pure-proof-finish: {e}")
      | .ok jf => pure jf
  if let .error e := pureJob.checkSections none then
    return (false, s!"different sections: {e}")
  let ep ← match Ode.ExecReader.parseExecProofLines arm startLines with
    | .ok p => pure p
    | .error e => return (false, s!"different exec-proof-read: {e}")
  let startProg : Ode.Program := { name := "_start", base := 0, code := startFn.code.reverse }
  match Arith256Exec.receive pureJob.pieces tab.features arm expectedBytes embeddedBytes
      job0.defs pureJob.fns startProg ep with
  | .ok _ => return (true, "arith256_exec matches")
  | .error reason => return (false, s!"different {reason}")

def main (args : List String) : IO UInt32 := do
  let [tablePath, arch, manifestPath] := args | return 2
  unless ["x86_64", "arm64"].contains arch do return 2
  let arm := arch == "arm64"
  let tab ← IO.ofExcept (Ode.readTable (← IO.FS.readFile tablePath))
  let rows ← IO.FS.lines manifestPath
  if rows.isEmpty then return 2
  let mut allOk := true
  for row in rows do
    let [label, expP, embP, stmtP, pfP] := row.splitOn "\t" | return 2
    let (ok, msg) ← checkOne tab arm expP embP stmtP pfP
    IO.println s!"{label}\t{msg}"
    if !ok then allOk := false
  return if allOk then 0 else 1

#print axioms Arith256Model.streamOk_sound
#print axioms Arith256Bridge.f0_gives
#print axioms Arith256Exec.observed
#print axioms Arith256Exec.certify
#print axioms Arith256Exec.receive
