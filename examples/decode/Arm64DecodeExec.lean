import SoundExec
import ExecReader
import Arm64ExecBridge

/-!
# Recipient soundness receipt for `arm64_decode_word` and `arm64-decode-check`

Anchors BOTH proof-carrying artifacts directly to the LIVE `arm64/arm64.tab` file
(`Arm64Tab.checkTabText`) inside Lean 4:
1. `word_receive`: checks `arm64_decode.o` (`xnm6bewo...`) via `Ode.verify_all_sound`,
   all 14 canonical equations (`Arm64WordBridge.f0_gives`), and the universal `2^32`
   soundness / completeness / pairwise-disjointness / round-trip theorem
   (`Arm64Tab.arm64_decode_word_sound_of_tab`).
2. `exec_receive`: checks standalone zero-libc `arm64-decode-check` (`jghzchug...`) via
   `ExecRead.parseExecOcl`, all 25 canonical equations (`Arm64ExecBridge.f0_gives`),
   `Ode.verify_all_sound`, `Ode.SoundExec.verifyExecBytes_sound_closed`, and
   `Arm64TextModel.arm64DecodeVerdict_sound_of_tab`.
-/

namespace Arm64DecodeExec
open Ode Ode.ExecVerify Ode.SoundExec Ode.ExecReader
open DecodeEval Arm64Tab Arm64TextModel

deriving instance DecidableEq for Ode.Kind
deriving instance DecidableEq for Ode.Ensure
deriving instance DecidableEq for Ode.EnsureW
deriving instance DecidableEq for Ode.StackBits
deriving instance DecidableEq for Ode.ValArraySpec
deriving instance DecidableEq for Ode.Contract
deriving instance DecidableEq for Ode.ExecSpec

/-! ## Component 1: Standalone word decoder `arm64_decode_word` (`xnm6bewo...`) -/

def wordCid : String := "xzgksctipdev4glhyadsgoz5pv2x64yrj7ewe4vyzxiase5fhtbq"
def wordSym : String := "accord_" ++ wordCid

def wordOrder (arm : Bool) : Contract :=
  { arm64 := arm,
    args := [("a0", .out 32), ("a1", .number)],
    returns := none,
    bounds := [("a1", 4294967296)],
    ensures := [{ run := "a0", lo := .num 0, hi := .num 32,
                  value := .call "f0" (.cons (.name "a1") .nil) }],
    stack := 256 }

def wordOutBytes (arm : Bool) (initial final : State) : List Nat :=
  (List.range 32).map fun k => (final.mem (initial.reg (if arm then 0 else 7) + k)).val

def wordIn (arm : Bool) (initial : State) : Nat :=
  initial.reg (if arm then 1 else 6)

def WordSoundOut (tabText : String) (arm : Bool) (initial final : State) : Prop :=
  let w := wordIn arm initial
  parseArm64Tab tabText = .ok specRows ∧
  wordOutBytes arm initial final = decWordOut w ∧
  (decOpcode w = 0 → ∀ r ∈ specRows, rowMatches r w = false) ∧
  (decOpcode w ≠ 0 →
    ∃ r ∈ specRows,
      r.id = decOpcode w ∧
      rowMatches r w = true ∧
      (∀ r' ∈ specRows, rowMatches r' w = true → r' = r) ∧
      specEncode r (decOps w r.id) = some w ∧
      decNeeds r.id = r.needs ∧
      decFlags r.id = r.flags ∧
      decNops r.id = r.fields.length)

private theorem word_pre_lt {arm : Bool} {pr : Program} {initial : State}
    (hpre : (wordOrder arm).pre pr initial) : wordIn arm initial < 4294967296 :=
  hpre.2.2.2.2.2.2.2.2.2.1 "a1" 4294967296 (List.Mem.head _) (if arm then 1 else 6)
    (by cases arm <;> decide)

theorem word_observed {tabText : String} {arm : Bool} {ds : List Def} {initial final : State}
    (htab : checkTabText tabText = true)
    (sh : Arm64WordDefs.ShapeNew ds)
    (hw : wordIn arm initial < 4294967296)
    (post : (wordOrder arm).post ds initial final) :
    WordSoundOut tabText arm initial final := by
  have hpre : (wordOrder arm).preVals ds initial := by
    intro x r l ch el hm
    cases arm <;> simp [wordOrder, Contract.valArrays, valArraysIn, Contract.argRegs, argRegsX86, argRegsArm] at hm
  have hens := (post.2.2.2.2.2.2.1 hpre).1 _ (List.Mem.head _)
  rcases hens with ⟨r, n, a, b, l, hout, hlo, hhi, hval, ha0, hlen, _, hmem⟩
  have hr : r = (if arm then 0 else 7) ∧ n = 32 := by
    cases arm <;> simp [wordOrder, Contract.outs, outsIn, Contract.argRegs, argRegsX86, argRegsArm] at hout <;>
      exact ⟨hout.1, hout.2⟩
  have ha : a = 0 := Val.int.inj (hlo.unique (Value.num (by decide)))
  have hb : b = 32 := Val.int.inj (hhi.unique (Value.num (by decide)))
  have hllen : l.length = 32 := by omega
  have ha1 : Value Arm64WordDefs.expectedDefs ((wordOrder arm).envAfter initial final) (.name "a1")
      (.int (wordIn arm initial)) := by
    apply Value.name; cases arm <;> rfl
  have hval' := Arm64WordDefs.liftValueNew sh (by decide) (by decide) (by decide) hval
  have hf0 := Arm64WordBridge.f0_gives (Arm64WordBridge.checkShape_sound (ds := Arm64WordDefs.expectedDefs) (by decide)) (.cons ha1 .nil)
  have hl_eq : l = decWordOut (wordIn arm initial) := bytes_inj (hval'.unique hf0)
  subst hl_eq
  have hout_eq : wordOutBytes arm initial final = decWordOut (wordIn arm initial) := by
    apply List.ext_getElem
    · simp [wordOutBytes, decWordOut, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide, u32LE]
    · intro k hk1 hk2
      have hk32 : k < 32 := by simp [wordOutBytes] at hk1; exact hk1
      have hmk := hmem k (by omega)
      rw [hr.1, ha] at hmk
      simp only [Int.toNat_zero, Nat.add_zero] at hmk
      simp only [wordOutBytes, List.getElem_map, List.getElem_range]
      exact hmk
  have ⟨htp, hz, hnz⟩ := arm64_decode_word_sound_of_tab tabText htab (wordIn arm initial) hw
  exact ⟨htp, hout_eq, hz, hnz⟩

def WordMeaning (tabText : String) (job : Job) (name : String) (arm : Bool) : Prop :=
  ∀ world, Linked world job.fns → ∃ pr, findProgram world name = some pr ∧
    ∀ initial, Loaded job.pieces initial → (wordOrder arm).clear world job.pieces initial →
      (wordOrder arm).pre pr initial →
      RunsPlain world ((wordOrder arm).perm job.pieces initial) pr (fun final =>
        (wordOrder arm).post job.defs initial final ∧ WordSoundOut tabText arm initial final) initial

theorem word_certify {tabText : String} {job : Job} {f : Fn} {name : String} {arm : Bool}
    (htab : checkTabText tabText = true)
    (sh : Arm64WordDefs.ShapeNew job.defs)
    (last : job.fns.getLast? = some f)
    (symbol : f.name = name)
    (contract : f.contract = wordOrder arm)
    (proof : verdictAll job.pieces job.defs job.fns = none) :
    WordMeaning tabText job name arm := by
  intro world link
  obtain ⟨pr, found, meets⟩ := verify_all_sound world _ _ _ link proof f (List.mem_of_getLast? last)
  rw [symbol] at found
  rw [contract] at meets
  refine ⟨pr, found, ?_⟩
  intro initial loaded clear pre
  exact runsPlain_mono (fun _ post => ⟨post, word_observed htab sh (word_pre_lt pre) post⟩)
    (meets initial loaded clear pre)

def word_receive (tabText : String) (job : Job) (name : String) (arm : Bool) :
    Except String (PLift (WordMeaning tabText job name arm)) := do
  if htab : checkTabText tabText = true then
    job.checkSections none
    match last : job.fns.getLast? with
    | none => throw "no-entry"
    | some f =>
      if hsh : Arm64WordDefs.checkShapeNew job.defs = true then
        if header : f.name = name ∧ f.contract = wordOrder arm then
          if proof : verdictAll job.pieces job.defs job.fns = none then
            return ⟨word_certify htab (Arm64WordDefs.checkShapeNew_sound hsh) last header.1 header.2 proof⟩
          else throw "proof"
        else throw "header"
      else throw "equations"
  else throw "arm64-tab"

/-! ## Component 2: Standalone zero-libc `arm64-decode-check` executable (`jghzchug...`) -/

def execOrder (arm : Bool) : ExecSpec :=
  { arm64 := arm,
    stack := 1777664,
    maxStdin := some 1769472,
    outExpr := .call "f0" (.cons (.name "stdin") .nil),
    needs := [] }

def ExecSoundProcess (tabText : String) (input : List Byte) (code : Nat) (io : IoState) : Prop :=
  parseArm64Tab tabText = .ok specRows ∧
  if io.failed then 1 ≤ code ∧ code < 256
  else
    code = 0 ∧ io.stdin = [] ∧
    io.stdout.map (·.val) = arm64DecodeVerdict (input.map (·.val)) ∧
    (io.stdout.map (·.val) = [49, 10] → ValidArm64TextElf (input.map (·.val)))

theorem exec_observed {tabText : String} {arm : Bool} {defs : List Def}
    {input : List Byte} {code : Nat} {io : IoState}
    (htab : checkTabText tabText = true)
    (sh : Arm64ExecDefs.ShapeNew defs)
    (hpost : ExecPost (execOrder arm) defs input code io) :
    ExecSoundProcess tabText input code io := by
  refine ⟨checkTabText_sound tabText htab, ?_⟩
  unfold ExecPost at hpost
  cases hfl : io.failed with
  | true =>
    simp only [hfl, ↓reduceIte] at hpost ⊢
    exact hpost
  | false =>
    simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hpost ⊢
    obtain ⟨hc0, hin0, out, hval, hout⟩ := hpost
    have hval' := Arm64ExecDefs.liftValueNew sh
      (by cases arm <;> decide) (by cases arm <;> decide) (by cases arm <;> decide) hval
    have hv := Arm64ExecBridge.f0_gives (Arm64ExecBridge.checkShape_sound (ds := Arm64ExecDefs.expectedDefs) (by decide))
      (env := [("stdin", .bytes (input.map (·.val)))])
      (args := .cons (.name "stdin") .nil) (.cons (Value.name rfl) .nil)
    have heq : out = arm64DecodeVerdict (input.map (·.val)) := bytes_inj (hval'.unique hv)
    refine ⟨hc0, hin0, hout.trans heq, fun h49 => ?_⟩
    have hb : ∀ x ∈ input.map (·.val), x < 256 := by
      intro x hx; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; exact b.isLt
    exact arm64DecodeVerdict_sound (input.map (·.val)) hb ((hout.trans heq).symm.trans h49)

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
    (htab : checkTabText tabText = true)
    (hparse : ExecRead.parseExecOcl arm expectedOcl = .ok (execDefs, execSpec))
    (hbytes : (expectedOcl == embeddedOcl) = true)
    (hshape : Arm64ExecDefs.ShapeNew execDefs)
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
  if htab : checkTabText tabText = true then
    if hbytes : (expectedOcl == embeddedOcl) = true then
      match hparse : ExecRead.parseExecOcl arm expectedOcl with
      | .error e => throw s!"ocl: {e}"
      | .ok (execDefs, execSpec) =>
        if hshape : Arm64ExecDefs.checkShapeNew execDefs = true then
          if hspec : execSpec = execOrder arm then
            if hclosed : closedDefs execDefs execSpec.outExpr = true then
              match hver : verifyExec (execDefs ++ extraDefs) features execSpec
                  (pureFns.map fun f => (f.name, f.contract)) startProg ep with
              | .error e => throw s!"exec: {e}"
              | .ok () =>
                if hpure : verdictAll pieces (execDefs ++ extraDefs) pureFns = none then
                  return ⟨exec_certify htab hparse hbytes (Arm64ExecDefs.checkShapeNew_sound hshape)
                    hspec hclosed hpure hver⟩
                else throw "pure-proof"
            else throw "open-defs"
          else throw "header"
        else throw "equations"
    else throw "ocl-bytes"
  else throw "arm64-tab"

end Arm64DecodeExec

/-! ## Native recipient CLI: `decode-receipt TABLE ARCH MANIFEST`

Each row of `MANIFEST` is tab-separated:
- `word\tLABEL\tTAB_PATH\tSYM\tSTATEMENT\tPROOF`
- `exec\tLABEL\tTAB_PATH\tEXPECTED_OCL\tEMBEDDED_OCL\tSTATEMENT\tPROOF`
-/

private def checkWordOne (tab : Ode.MachineTable) (arm : Bool)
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
  match Arm64DecodeExec.word_receive tabText job sym arm with
  | .ok _ => return (true, "arm64_decode_word matches")
  | .error reason => return (false, s!"different {reason}")

private def checkExecOne (tab : Ode.MachineTable) (arm : Bool)
    (tabPath expectedPath embeddedPath statementPath proofPath : System.FilePath) : IO (Bool × String) := do
  let tabText ← IO.FS.readFile tabPath
  if !Arm64Tab.checkTabText tabText then
    return (false, "different arm64-tab")
  let expectedBytes ← IO.FS.readBinFile expectedPath
  let embeddedBytes ← IO.FS.readBinFile embeddedPath
  if expectedBytes != embeddedBytes then
    return (false, "different ocl-bytes")
  let (execDefs, execSpec) ← match Ode.ExecRead.parseExecOcl arm expectedBytes with
    | .ok ds => pure ds
    | .error e => return (false, s!"different ocl: {e}")
  if !(Arm64ExecDefs.checkShapeNew execDefs) then
    return (false, "different equations")
  if !(decide (execSpec = Arm64DecodeExec.execOrder arm)) then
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
  match Arm64DecodeExec.exec_receive tabText pureJob.pieces tab.features arm expectedBytes embeddedBytes
      job0.defs pureJob.fns startProg ep with
  | .ok _ => return (true, "arm64_decode_exec matches")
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
    | ["word", label, tabP, sym, stmtP, pfP] =>
      let (ok, msg) ← checkWordOne tab arm tabP sym stmtP pfP
      IO.println s!"{label}\t{msg}"
      if !ok then allOk := false
    | ["exec", label, tabP, expP, embP, stmtP, pfP] =>
      let (ok, msg) ← checkExecOne tab arm tabP expP embP stmtP pfP
      IO.println s!"{label}\t{msg}"
      if !ok then allOk := false
    | _ => return 2
  return if allOk then 0 else 1

#print axioms Arm64Tab.arm64_decode_word_sound_of_tab
#print axioms Arm64Tab.rows_pairwise_disjoint
#print axioms Arm64Tab.decode_encode_roundtrip
#print axioms Arm64TextModel.arm64DecodeVerdict_sound_of_tab
#print axioms Arm64WordBridge.f0_gives
#print axioms Arm64ExecBridge.f0_gives
#print axioms Arm64DecodeExec.word_observed
#print axioms Arm64DecodeExec.word_certify
#print axioms Arm64DecodeExec.word_receive
#print axioms Arm64DecodeExec.exec_observed
#print axioms Arm64DecodeExec.exec_certify
#print axioms Arm64DecodeExec.exec_receive
