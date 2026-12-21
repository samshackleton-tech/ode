import SoundExec
import ExecReader
import X86ExecBridge

/-!
# Recipient soundness receipt for `x86_decode_one` and `x86-decode-check`

Anchors BOTH proof-carrying artifacts directly to the LIVE `core/x86.tab` file
(`X86Tab.tabMatchesX86Tab`) inside Lean 4:
1. `one_receive`: checks `x86_decode.o` (`zbkq7szk...`) via `Ode.verify_all_sound`,
   all 24 canonical equations (`X86OneBridge.f0_gives`), and the universal live-table
   soundness, completeness, and prefix-free uniqueness theorems
   (`X86Tab.x86_decode_sound_of_tab`, `X86Tab.x86_decode_zero_iff_of_tab`).
2. `exec_receive`: checks standalone zero-libc `x86-decode-check` (`r3vatnat...`) via
   `ExecRead.parseExecOcl`, all 44 canonical equations (`X86ExecBridge.f0_gives`),
   `Ode.verify_all_sound`, `Ode.SoundExec.verifyExecBytes_sound_closed`, and
   `X86TextModel.x86DecodeVerdict_sound_of_tab`.
-/

namespace X86DecodeExec
open Ode Ode.ExecVerify Ode.SoundExec Ode.ExecReader
open DecodeEval X86Tab X86TextModel

deriving instance DecidableEq for Ode.Kind
deriving instance DecidableEq for Ode.Ensure
deriving instance DecidableEq for Ode.EnsureW
deriving instance DecidableEq for Ode.StackBits
deriving instance DecidableEq for Ode.ValArraySpec
deriving instance DecidableEq for Ode.Contract
deriving instance DecidableEq for Ode.ExecSpec

/-! ## Component 1: Standalone variable-length x86-64 instruction decoder `x86_decode_one` -/

def oneCid : String := "wfvb7bn2kri35gjmh6hozu4cwj7pkyvxdwjvvfdvr62t6vlqmx7a"
def oneSym : String := "accord_" ++ oneCid

def oneOrder (arm : Bool) : Contract :=
  { arm64 := arm,
    args := [("a0", .bytes "a0_len"), ("a0_len", .number), ("a1", .number)],
    returns := some (.call "f0" (.cons (.name "a0") (.cons (.name "a1") .nil))),
    retRange := { hi := some 16777216 },
    bounds := [("a0_len", 1769473)],
    preLines := [(0, [("a0_len", 1), ("a1", -1)])],
    stack := 640 }

def oneInBuf (arm : Bool) (initial : State) : List Nat :=
  (List.range (initial.reg (if arm then 1 else 6))).map fun k =>
    (initial.mem (initial.reg (if arm then 0 else 7) + k)).val

def oneInAt (initial : State) : Nat :=
  initial.reg 2

def OneSoundOut (tabText : String) (arm : Bool) (initial final : State) : Prop :=
  let b := oneInBuf arm initial
  let at_ := oneInAt initial
  parseX86Tab tabText = .ok specWays ∧
  final.reg (oneOrder arm).retReg = decOne b at_ ∧
  (decOne b at_ = 0 ↔
    ∀ w ∈ specWays, ∀ bnd enc,
      encodeWay w bnd = some enc →
      at_ + enc.length ≤ b.length →
      (b.drop at_).take enc.length ≠ enc) ∧
  (decOne b at_ ≠ 0 →
    ∃ w ∈ specWays, ∃ bnd enc,
      decOne b at_ = packRes w.rowId w.wayId w.need enc.length ∧
      1 ≤ enc.length ∧ enc.length ≤ 15 ∧
      at_ + enc.length ≤ b.length ∧
      encodeWay w bnd = some enc ∧
      (b.drop at_).take enc.length = enc ∧
      (∀ w' ∈ specWays, ∀ bnd' enc',
        encodeWay w' bnd' = some enc' →
        at_ + enc'.length ≤ b.length →
        (b.drop at_).take enc'.length = enc' →
        w' = w ∧ enc' = enc))

private theorem one_pre_le {arm : Bool} {pr : Program} {initial : State}
    (hpre : (oneOrder arm).pre pr initial) :
    oneInAt initial ≤ (oneInBuf arm initial).length := by
  have hlin := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 [("a0_len", 1), ("a1", -1)] (List.Mem.head _)
  unfold oneInAt oneInBuf
  cases arm <;>
    simp [preLineVal, oneOrder, Contract.regOf, regOfIn, Contract.argRegs, argRegsX86, argRegsArm] at hlin ⊢ <;>
    omega

private theorem oneInBuf_lt256 (arm : Bool) (initial : State) :
    ∀ x ∈ oneInBuf arm initial, x < 256 := by
  intro x hx
  unfold oneInBuf at hx
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
  exact (initial.mem _).isLt

theorem one_observed {tabText : String} {arm : Bool} {ds : List Def} {initial final : State}
    (htab : tabMatchesX86Tab tabText = true)
    (sh : X86OneDefs.ShapeNew ds)
    (hat : oneInAt initial ≤ (oneInBuf arm initial).length)
    (post : (oneOrder arm).post ds initial final) :
    OneSoundOut tabText arm initial final := by
  have hret : Value ds ((oneOrder arm).env initial)
      (.call "f0" (.cons (.name "a0") (.cons (.name "a1") .nil)))
      (.int (final.reg (oneOrder arm).retReg)) :=
    post.2.2.2.2.1 (.call "f0" (.cons (.name "a0") (.cons (.name "a1") .nil))) rfl
  have ha0 : Value X86OneDefs.expectedDefs ((oneOrder arm).env initial) (.name "a0") (.bytes (oneInBuf arm initial)) := by
    apply Value.name
    cases arm <;> rfl
  have ha1 : Value X86OneDefs.expectedDefs ((oneOrder arm).env initial) (.name "a1") (.int (oneInAt initial)) := by
    apply Value.name
    cases arm <;> rfl
  have hb := oneInBuf_lt256 arm initial
  have hret' := X86OneDefs.liftValueNew sh (by decide) (by decide) (by decide) hret
  have hf0 := X86OneBridge.f0_gives (X86OneBridge.checkShape_sound (ds := X86OneDefs.expectedDefs) (by decide)) hat hb (.cons ha0 (.cons ha1 .nil))
  have hval_eq : final.reg (oneOrder arm).retReg = decOne (oneInBuf arm initial) (oneInAt initial) :=
    Int.ofNat.inj (Val.int.inj (hret'.unique hf0))
  have htp : parseX86Tab tabText = .ok specWays := tabMatchesX86Tab_sound htab
  have hzero := (x86_decode_zero_iff_of_tab tabText htab (at_ := oneInAt initial) hb).2
  have hnz : decOne (oneInBuf arm initial) (oneInAt initial) ≠ 0 → _ := fun h =>
    (x86_decode_sound_of_tab tabText htab hb h).2
  exact ⟨htp, hval_eq, hzero, hnz⟩

def OneMeaning (tabText : String) (job : Job) (name : String) (arm : Bool) : Prop :=
  ∀ world, Linked world job.fns → ∃ pr, findProgram world name = some pr ∧
    ∀ initial, Loaded job.pieces initial → (oneOrder arm).clear world job.pieces initial →
      (oneOrder arm).pre pr initial →
      RunsPlain world ((oneOrder arm).perm job.pieces initial) pr (fun final =>
        (oneOrder arm).post job.defs initial final ∧ OneSoundOut tabText arm initial final) initial

theorem one_certify {tabText : String} {job : Job} {f : Fn} {name : String} {arm : Bool}
    (htab : tabMatchesX86Tab tabText = true)
    (sh : X86OneDefs.ShapeNew job.defs)
    (last : job.fns.getLast? = some f)
    (symbol : f.name = name)
    (contract : f.contract = oneOrder arm)
    (proof : verdictAll job.pieces job.defs job.fns = none) :
    OneMeaning tabText job name arm := by
  intro world link
  obtain ⟨pr, found, meets⟩ := verify_all_sound world _ _ _ link proof f (List.mem_of_getLast? last)
  rw [symbol] at found
  rw [contract] at meets
  refine ⟨pr, found, ?_⟩
  intro initial loaded clear pre
  exact runsPlain_mono (fun _ post => ⟨post, one_observed htab sh (one_pre_le pre) post⟩)
    (meets initial loaded clear pre)

def one_receive (tabText : String) (job : Job) (name : String) (arm : Bool) :
    Except String (PLift (OneMeaning tabText job name arm)) := do
  if htab : tabMatchesX86Tab tabText = true then
    job.checkSections none
    match last : job.fns.getLast? with
    | none => throw "no-entry"
    | some f =>
      if hsh : X86OneDefs.checkShapeNew job.defs = true then
        if header : f.name = name ∧ f.contract = oneOrder arm then
          if proof : verdictAll job.pieces job.defs job.fns = none then
            return ⟨one_certify htab (X86OneDefs.checkShapeNew_sound hsh) last header.1 header.2 proof⟩
          else throw "proof"
        else throw "header"
      else throw "equations"
  else throw "x86-tab"

/-! ## Component 2: Standalone zero-libc `x86-decode-check` executable (`r3vatnat...`) -/

def execCid : String := "q22pdj7skqwbq34imth6hd4qzrmumf3z6iaaa3l4wgqye65nbata"

def execOrder (arm : Bool) : ExecSpec :=
  { arm64 := arm,
    stack := 1777664,
    maxStdin := some 1769472,
    outExpr := .call "f0" (.cons (.name "stdin") .nil),
    needs := [] }

def ExecSoundProcess (tabText : String) (input : List Byte) (code : Nat) (io : IoState) : Prop :=
  parseX86Tab tabText = .ok specWays ∧
  if io.failed then 1 ≤ code ∧ code < 256
  else
    code = 0 ∧ io.stdin = [] ∧
    io.stdout.map (·.val) = x86DecodeVerdict (input.map (·.val)) ∧
    (io.stdout.map (·.val) = [49, 10] → ValidX86TextElf (input.map (·.val)))

theorem exec_observed {tabText : String} {arm : Bool} {defs : List Def}
    {input : List Byte} {code : Nat} {io : IoState}
    (htab : tabMatchesX86Tab tabText = true)
    (sh : X86ExecDefs.ShapeNew defs)
    (hpost : ExecPost (execOrder arm) defs input code io) :
    ExecSoundProcess tabText input code io := by
  refine ⟨tabMatchesX86Tab_sound htab, ?_⟩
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
    have hval' := X86ExecDefs.liftValueNew sh
      (by cases arm <;> decide) (by cases arm <;> decide) (by cases arm <;> decide) hval
    have hv := X86ExecBridge.f0_gives (X86ExecBridge.checkShape_sound (ds := X86ExecDefs.expectedDefs) (by decide))
      hb (env := [("stdin", .bytes (input.map (·.val)))])
      (args := .cons (.name "stdin") .nil) (.cons (Value.name rfl) .nil)
    have heq : out = x86DecodeVerdict (input.map (·.val)) := bytes_inj (hval'.unique hv)
    refine ⟨hc0, hin0, hout.trans heq, fun h49 => ?_⟩
    exact (x86DecodeVerdict_sound_of_tab tabText htab hb ((hout.trans heq).symm.trans h49)).2

def ExecMeaning (tabText : String) (pieces : List Piece) (pureFns : List Fn)
    (startProg : Program) (arm : Bool) : Prop :=
  ∀ world, Linked world pureFns →
    ∀ (input : List Byte) (s0 : State),
      input.length ≤ 1769472 →
      Loaded pieces s0 →
      ExecClear world pieces 1777664 s0 →
      ExecEntry 1777664 startProg s0 →
      RunsExec world pieces arm (execPerm 1777664 pieces s0) startProg
        (ExecSoundProcess tabText input) s0 { stdin := input, stdout := [], failed := false }

theorem exec_certify
    {tabText : String} {pieces : List Piece} {features : List (String × List String)} {arm : Bool}
    {expectedOcl embeddedOcl : ByteArray}
    {execDefs extraDefs : List Def} {execSpec : ExecSpec}
    {pureFns : List Fn} {startProg : Program} {ep : ExecProof}
    (htab : tabMatchesX86Tab tabText = true)
    (hparse : ExecRead.parseExecOcl arm expectedOcl = .ok (execDefs, execSpec))
    (hbytes : (expectedOcl == embeddedOcl) = true)
    (hshape : X86ExecDefs.ShapeNew execDefs)
    (hspec : execSpec = execOrder arm)
    (hclosed : closedDefs execDefs execSpec.outExpr = true)
    (hpure : verdictAll pieces (execDefs ++ extraDefs) pureFns = none)
    (hver : verifyExec (execDefs ++ extraDefs) features execSpec
      (pureFns.map fun f => (f.name, f.contract)) startProg ep = .ok ()) :
    ExecMeaning tabText pieces pureFns startProg arm := by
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
  exact RunsExec.weaken (fun code io hp => exec_observed htab hshape hp)
    (hmeets input s0 hmax hload hclear hent)

def exec_receive
    (tabText : String) (pieces : List Piece) (features : List (String × List String)) (arm : Bool)
    (expectedOcl embeddedOcl : ByteArray) (extraDefs : List Def)
    (pureFns : List Fn) (startProg : Program) (ep : ExecProof) :
    Except String (PLift (ExecMeaning tabText pieces pureFns startProg arm)) := do
  if htab : tabMatchesX86Tab tabText = true then
    if hbytes : (expectedOcl == embeddedOcl) = true then
      match hparse : ExecRead.parseExecOcl arm expectedOcl with
      | .error e => throw s!"ocl: {e}"
      | .ok (execDefs, execSpec) =>
        if hshape : X86ExecDefs.checkShapeNew execDefs = true then
          if hspec : execSpec = execOrder arm then
            if hclosed : closedDefs execDefs execSpec.outExpr = true then
              match hver : verifyExec (execDefs ++ extraDefs) features execSpec
                  (pureFns.map fun f => (f.name, f.contract)) startProg ep with
              | .error e => throw s!"exec: {e}"
              | .ok () =>
                if hpure : verdictAll pieces (execDefs ++ extraDefs) pureFns = none then
                  return ⟨exec_certify htab hparse hbytes (X86ExecDefs.checkShapeNew_sound hshape)
                    hspec hclosed hpure hver⟩
                else throw "pure-proof"
            else throw "open-defs"
          else throw "header"
        else throw "equations"
    else throw "ocl-bytes"
  else throw "x86-tab"

end X86DecodeExec

/-! ## Native recipient CLI: `x86-decode-receipt TABLE ARCH MANIFEST`

Each row of `MANIFEST` is tab-separated:
- `one\tLABEL\tTAB_PATH\tSYM\tSTATEMENT\tPROOF`
- `exec\tLABEL\tTAB_PATH\tEXPECTED_OCL\tEMBEDDED_OCL\tSTATEMENT\tPROOF`
-/

private def checkOneItem (tab : Ode.MachineTable) (arm : Bool)
    (tabPath : System.FilePath) (sym : String) (stmtPath proofPath : System.FilePath) : IO (Bool × String) := do
  let tabText ← IO.FS.readFile tabPath
  let job0 ← match ← Job.readFile tab false {} stmtPath with
    | .ok j => pure j
    | .error e => return (false, s!"different statement: {e}")
  let job1 ← match ← Job.readFile tab true job0 proofPath with
    | .ok j => pure j
    | .error e => return (false, s!"different proof-read: {e}")
  let job ← match job1.finishChecked with
    | .ok j => pure j
    | .error e => return (false, s!"different proof-finish: {e}")
  match X86DecodeExec.one_receive tabText job sym arm with
  | .ok _ => return (true, "x86_decode_one matches")
  | .error reason => return (false, s!"different {reason}")

private def checkExecItem (tab : Ode.MachineTable) (arm : Bool)
    (tabPath expectedPath embeddedPath statementPath proofPath : System.FilePath) : IO (Bool × String) := do
  let tabText ← IO.FS.readFile tabPath
  if !X86Tab.tabMatchesX86Tab tabText then
    return (false, "different x86-tab")
  let expectedBytes ← IO.FS.readBinFile expectedPath
  let embeddedBytes ← IO.FS.readBinFile embeddedPath
  if expectedBytes != embeddedBytes then
    return (false, "different ocl-bytes")
  let (execDefs, execSpec) ← match Ode.ExecRead.parseExecOcl arm expectedBytes with
    | .ok ds => pure ds
    | .error e => return (false, s!"different ocl: {e}")
  if !(X86ExecDefs.checkShapeNew execDefs) then
    return (false, "different equations")
  if !(decide (execSpec = X86DecodeExec.execOrder arm)) then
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
  match X86DecodeExec.exec_receive tabText pureJob.pieces tab.features arm expectedBytes embeddedBytes
      job0.defs pureJob.fns startProg ep with
  | .ok _ => return (true, "x86_decode_exec matches")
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
    | ["one", label, tabP, sym, stmtP, pfP] =>
      let (ok, msg) ← checkOneItem tab arm tabP sym stmtP pfP
      IO.println s!"{label}\t{msg}"
      if !ok then allOk := false
    | ["exec", label, tabP, expP, embP, stmtP, pfP] =>
      let (ok, msg) ← checkExecItem tab arm tabP expP embP stmtP pfP
      IO.println s!"{label}\t{msg}"
      if !ok then allOk := false
    | _ => return 2
  return if allOk then 0 else 1

#print axioms X86Tab.x86_decode_prefix_agree
#print axioms X86Tab.x86_decode_sound_of_tab
#print axioms X86Tab.x86_decode_complete_of_tab
#print axioms X86Tab.x86_decode_zero_iff_of_tab
#print axioms X86TextModel.x86DecodeVerdict_sound_of_tab
#print axioms X86OneBridge.f0_gives
#print axioms X86OneBridge.f6_gives_shifted
#print axioms X86ExecBridge.f0_gives
#print axioms X86DecodeExec.one_observed
#print axioms X86DecodeExec.one_certify
#print axioms X86DecodeExec.one_receive
#print axioms X86DecodeExec.exec_observed
#print axioms X86DecodeExec.exec_certify
#print axioms X86DecodeExec.exec_receive
