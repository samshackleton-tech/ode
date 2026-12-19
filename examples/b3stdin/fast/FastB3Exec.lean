import SoundExec
import ExecReader
import FastB3Arm
import FastB3X86

/-!
# Recipient soundness receipt for standalone zero-libc `b3stdin-fast` (x86-64 AVX-512 & AArch64 NEON)

Anchors BOTH proof-carrying static Linux ELF64 executables directly to the pure mathematical
BLAKE3-256 specification (`FastBlakeModel.digest` & `FastBlakeModel.b3stdinOutput`) inside Lean 4:
1. `carol_b3stdin_fast_x86_64.ocl` (`6l4zejqnoty5sbcspi4ogqn42qvkhgtbebrmmd3dgvwnk6qskqia`,
   56 defs, `stack(163840)`, `stdin.len <= 2^64 - 1`, `needs(avx512)`).
2. `carol_b3stdin_fast_arm64.ocl` (`oc7kcixqyskrd6v54jaajrobvh4gksrj4iwmgodhqff5qoyjpywa`,
   49 defs, `stack(163840)`, `stdin.len <= 2^64 - 1`, `needs=none`).

For EVERY finite stdin byte list `input` with `input.length ≤ 2^64 - 1`:
- If an OS I/O error occurs (`io.failed = true`), the process terminates with exit code `1 ≤ code < 256`.
- Otherwise (`io.failed = false`), the process exits `0`, drains `stdin`, and writes the exact 65 bytes
  `FastBlakeModel.b3stdinOutput (input.map (·.val))` (64 lowercase hex ASCII bytes of textbook
  BLAKE3-256 plus `'\n'`).
-/

namespace FastB3Exec
open Ode Ode.ExecVerify Ode.SoundExec Ode.ExecReader
open FastBlakeModel FastB3Eval FastB3CommonDefs FastB3ArmDefs FastB3X86Defs FastB3Common

deriving instance DecidableEq for Ode.Kind
deriving instance DecidableEq for Ode.Ensure
deriving instance DecidableEq for Ode.EnsureW
deriving instance DecidableEq for Ode.StackBits
deriving instance DecidableEq for Ode.ValArraySpec
deriving instance DecidableEq for Ode.Contract
deriving instance DecidableEq for Ode.ExecSpec

def maxStdinBytes : Nat := 18446744073709551615

def execOrder (arm : Bool) : ExecSpec :=
  { arm64 := arm,
    stack := 163840,
    maxStdin := some maxStdinBytes,
    outExpr := FastB3Common.outExpr,
    needs := if arm then [] else ["avx512"] }

def ExecShape (arm : Bool) (ds : List Def) : Prop :=
  CommonShape ds ∧ if arm then ArmShape ds else X86Shape ds

def checkExecShape (arm : Bool) (ds : List Def) : Bool :=
  checkCommonShape ds && if arm then checkArmShape ds else checkX86Shape ds

theorem checkExecShape_sound {arm : Bool} {ds : List Def} (h : checkExecShape arm ds = true) :
    ExecShape arm ds := by
  unfold checkExecShape at h
  simp only [Bool.and_eq_true] at h
  refine ⟨checkCommonShape_sound h.1, ?_⟩
  cases arm
  · exact checkX86Shape_sound h.2
  · exact checkArmShape_sound h.2

def SoundB3Process (input : List Byte) (code : Nat) (io : IoState) : Prop :=
  if io.failed then 1 ≤ code ∧ code < 256
  else
    code = 0 ∧ io.stdin = [] ∧
    io.stdout.map (·.val) = FastBlakeModel.b3stdinOutput (input.map (·.val))

private theorem bytes_inj {a b : List Nat} (h : Val.bytes a = Val.bytes b) : a = b := by
  have hl := Val.list.inj h
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp at hl
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at hl
      rw [Int.ofNat.inj (Val.int.inj hl.1), ih (congrArg Val.list hl.2) hl.2]

theorem exec_observed {arm : Bool} {defs : List Def}
    {input : List Byte} {code : Nat} {io : IoState}
    (hlen : input.length ≤ maxStdinBytes)
    (sh : ExecShape arm defs)
    (hpost : ExecPost (execOrder arm) defs input code io) :
    SoundB3Process input code io := by
  unfold SoundB3Process
  unfold ExecPost at hpost
  cases hfl : io.failed with
  | true =>
    simp only [hfl, ↓reduceIte] at hpost ⊢
    exact hpost
  | false =>
    simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hpost ⊢
    obtain ⟨hc0, hin0, out, hval, hout⟩ := hpost
    have hb : ∀ x ∈ input.map (·.val), x < 256 := by
      intro x hx; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; exact b.isLt
    have hlt : (input.map (·.val)).length < 2 ^ 64 := by
      rw [List.length_map]; unfold maxStdinBytes at hlen; omega
    have hv : Value defs [("stdin", bytesVal (input.map (·.val)))] FastB3Common.outExpr
        (bytesVal (b3stdinOutput (input.map (·.val)))) := by
      cases arm with
      | true => exact FastB3Arm.outExpr_gives sh.1 sh.2 (input.map (·.val)) hb hlt
      | false => exact FastB3X86.outExpr_gives sh.1 sh.2 (input.map (·.val)) hb hlt
    have heq : out = b3stdinOutput (input.map (·.val)) := bytes_inj (hval.unique hv)
    exact ⟨hc0, hin0, hout.trans heq⟩

def ExecMeaning (pieces : List Piece) (pureFns : List Fn) (startProg : Program) (arm : Bool) : Prop :=
  ∀ world, Linked world pureFns →
    ∀ (input : List Byte) (s0 : State),
      input.length ≤ maxStdinBytes →
      Loaded pieces s0 →
      ExecClear world pieces 163840 s0 →
      ExecEntry 163840 startProg s0 →
      RunsExec world pieces arm (execPerm 163840 pieces s0) startProg
        (SoundB3Process input) s0 { stdin := input, stdout := [], failed := false }

theorem exec_certify
    {pieces : List Piece} {features : List (String × List String)} {arm : Bool}
    {expectedOcl embeddedOcl : ByteArray}
    {execDefs extraDefs : List Def} {execSpec : ExecSpec}
    {pureFns : List Fn} {startProg : Program} {ep : ExecProof}
    (hparse : ExecRead.parseExecOcl arm expectedOcl = .ok (execDefs, execSpec))
    (hbytes : (expectedOcl == embeddedOcl) = true)
    (hshape : ExecShape arm execDefs)
    (hspec : execSpec = execOrder arm)
    (hclosed : closedDefs execDefs execSpec.outExpr = true)
    (hpure : verdictAll pieces (execDefs ++ extraDefs) pureFns = none)
    (hver : verifyExec (execDefs ++ extraDefs) features execSpec
      (pureFns.map fun f => (f.name, f.contract)) startProg ep = .ok ()) :
    ExecMeaning pieces pureFns startProg arm := by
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
  exact RunsExec.weaken (fun code io hp => exec_observed hlen hshape hp)
    (hmeets input s0 hmax hload hclear hent)

def exec_receive
    (pieces : List Piece) (features : List (String × List String)) (arm : Bool)
    (expectedOcl embeddedOcl : ByteArray) (extraDefs : List Def)
    (pureFns : List Fn) (startProg : Program) (ep : ExecProof) :
    Except String (PLift (ExecMeaning pieces pureFns startProg arm)) := do
  if hbytes : (expectedOcl == embeddedOcl) = true then
    match hparse : ExecRead.parseExecOcl arm expectedOcl with
    | .error e => throw s!"ocl: {e}"
    | .ok (execDefs, execSpec) =>
      if hshape : checkExecShape arm execDefs = true then
        if hspec : execSpec = execOrder arm then
          if hclosed : closedDefs execDefs execSpec.outExpr = true then
            match hver : verifyExec (execDefs ++ extraDefs) features execSpec
                (pureFns.map fun f => (f.name, f.contract)) startProg ep with
            | .error e => throw s!"exec: {e}"
            | .ok () =>
              if hpure : verdictAll pieces (execDefs ++ extraDefs) pureFns = none then
                return ⟨exec_certify hparse hbytes (checkExecShape_sound hshape)
                  hspec hclosed hpure hver⟩
              else throw "pure-proof"
          else throw "open-defs"
        else throw "header"
      else throw "equations"
  else throw "ocl-bytes"

end FastB3Exec

/-! ## Native recipient CLI: `fast-b3stdin-receipt TABLE ARCH MANIFEST`

Each row of `MANIFEST` is tab-separated:
`exec\tLABEL\tEXPECTED_OCL\tEMBEDDED_OCL\tSTATEMENT\tPROOF`
-/

private def checkExecOne (tab : Ode.MachineTable) (arm : Bool)
    (expectedPath embeddedPath statementPath proofPath : System.FilePath) : IO (Bool × String) := do
  let expectedBytes ← IO.FS.readBinFile expectedPath
  let embeddedBytes ← IO.FS.readBinFile embeddedPath
  if expectedBytes != embeddedBytes then
    return (false, "different ocl-bytes")
  let (execDefs, execSpec) ← match Ode.ExecRead.parseExecOcl arm expectedBytes with
    | .ok ds => pure ds
    | .error e => return (false, s!"different ocl: {e}")
  if !(FastB3Exec.checkExecShape arm execDefs) then
    return (false, "different equations")
  if !(decide (execSpec = FastB3Exec.execOrder arm)) then
    return (false, "different header")
  if !(Ode.ExecVerify.closedDefs execDefs execSpec.outExpr) then
    return (false, "different open-defs")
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
  match FastB3Exec.exec_receive pureJob.pieces tab.features arm expectedBytes embeddedBytes
      job0.defs pureJob.fns startProg ep with
  | .ok _ => return (true, "b3stdin_fast_exec matches")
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
    let parts := row.splitOn "\t"
    match parts with
    | ["exec", label, expP, embP, stmtP, pfP] =>
      let (ok, msg) ← checkExecOne tab arm expP embP stmtP pfP
      IO.println s!"{label}\t{msg}"
      if !ok then allOk := false
    | _ => return 2
  return if allOk then 0 else 1

#print axioms FastBlakeModel.vector_blake3_0
#print axioms FastBlakeModel.vector_blake3_abc
#print axioms FastBlakeModel.vector_blake3_zeros1025
#print axioms FastBlakeModel.stepState128_inv
#print axioms FastBlakeModel.finishState128_eq_serial
#print axioms FastB3Arm.outExpr_gives
#print axioms FastB3X86.outExpr_gives
#print axioms FastB3Exec.exec_observed
#print axioms FastB3Exec.exec_certify
#print axioms FastB3Exec.exec_receive
