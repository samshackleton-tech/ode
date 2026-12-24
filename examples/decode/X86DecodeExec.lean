import Receipt
import X86ExecBridge

/-!
# What the contracts of the x86-64 decoder mean

The rows of `x86.tab` say how each instruction is written in bytes (`X86Tab.parseX86Tab`). `x86_decode_one` says of a place in a buffer which row the bytes
there belong to, and how many they are, or that they belong to none; no two rows fit at one place (`OneSoundOut`). `x86-decode-check` writes `x86DecodeVerdict` of its
input. That is `1` only for a file whose code is one instruction after another, needs no more than the first byte of the input allows, and does not branch
out of the code (`X86TextModel.x86DecodeVerdict_sound_of_tab`).
-/

namespace X86DecodeExec
open Ode
open DecodeEval X86Tab X86TextModel

/-- The table that the decoder was made from. -/
def tab : String := include_str "x86.tab"

/-! ## The decoder of one instruction, `x86_decode_one` -/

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
  have hlin := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1 0 [("a0_len", 1), ("a1", -1)] (List.Mem.head _)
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

/-- The receipt for `x86_decode_one`. -/
def one (file : ByteArray) :=
  if known : tabMatchesX86Tab tab = true then
    Receipt.function oneOrder X86OneDefs.checkShapeNew (OneSoundOut tab)
      (fun same pre post => one_observed known (X86OneDefs.checkShapeNew_sound same) (one_pre_le pre) post) file
  else .error "another table"

/-! ## The program `x86-decode-check` -/

def execOrder (arm : Bool) : ExecSpec :=
  { arm64 := arm,
    stack := 1777664,
    maxStdin := some 1769472,
    outExpr := .call "f0" (.cons (.name "stdin") .nil),
    needs := [] }

/-- What the equations come to. -/
theorem says {defs : List Def} (known : X86ExecDefs.checkShapeNew defs = true) {input out : List Nat} (bytes : ∀ b ∈ input, b < 256)
    (value : Value defs [("stdin", .bytes input)] (.call "f0" (.cons (.name "stdin") .nil)) (.bytes out)) : out = x86DecodeVerdict input :=
  bytes_inj ((X86ExecDefs.liftValueNew (X86ExecDefs.checkShapeNew_sound known) (by decide) (by decide) (by decide) value).unique
    (X86ExecBridge.f0_gives (X86ExecBridge.checkShape_sound (ds := X86ExecDefs.expectedDefs) (by decide)) bytes (.cons (Value.name rfl) .nil)))

/-- The receipt for `x86-decode-check`: it writes `x86DecodeVerdict` of its input, about the rows of this table. -/
def program (file : ByteArray) :=
  if known : tabMatchesX86Tab tab = true then
    Receipt.program execOrder X86ExecDefs.expectedDefsNew (fun input code io => parseX86Tab tab = .ok specWays ∧ Receipt.Writes x86DecodeVerdict input code io)
      (fun _ post => ⟨tabMatchesX86Tab_sound known, Receipt.writes (fun bytes => says (by decide) bytes) post⟩) file
  else .error "another table"

end X86DecodeExec

#print axioms X86Tab.x86_decode_complete_of_tab
#print axioms X86TextModel.x86DecodeVerdict_sound_of_tab
receipts X86DecodeExec.one, X86DecodeExec.program
