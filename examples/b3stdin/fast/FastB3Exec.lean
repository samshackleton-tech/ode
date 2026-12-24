import Receipt
import FastB3Arm
import FastB3X86

/-!
# What the contracts of the fast `b3stdin` mean

There are two, `carol_b3stdin_fast_x86_64.acc` and `carol_b3stdin_fast_arm64.acc`: each names the steps of its own code. Both mean the same: the program
reads its whole input, of at most 2⁶⁴ − 1 bytes, writes its BLAKE3-256 hash in 64 hexadecimal digits and a new line
(`FastBlakeModel.b3stdinOutput`, by the text of the specification of BLAKE3), and ends with the status 0; or it ends with another status after an error of
the system.
-/

namespace FastB3Exec
open Ode
open FastBlakeModel FastB3Eval FastB3CommonDefs FastB3ArmDefs FastB3X86Defs FastB3Common

def execOrder (arm : Bool) : ExecSpec :=
  { arm64 := arm,
    stack := 163840,
    maxStdin := some 18446744073709551615,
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

theorem says {arm : Bool} {defs : List Def} (known : checkExecShape arm defs = true) {input out : List Nat} (short : input.length < 2 ^ 64)
    (bytes : ∀ b ∈ input, b < 256) (value : Value defs [("stdin", .bytes input)] FastB3Common.outExpr (.bytes out)) : out = b3stdinOutput input := by
  have ⟨common, own⟩ := checkExecShape_sound known
  cases arm with
  | true => exact Val.bytes_inj (value.unique (FastB3Arm.outExpr_gives common own input bytes short))
  | false => exact Val.bytes_inj (value.unique (FastB3X86.outExpr_gives common own input bytes short))

/-- The receipt for one of the two contracts: the program writes the BLAKE3 hash of its input. -/
def receive (arm : Bool) := Receipt.program (fun _ => execOrder arm) (checkExecShape arm) (Receipt.Writes b3stdinOutput) fun known most =>
  Receipt.writes (says known (by have := most _ rfl; simp only [List.length_map]; omega))

def x86_64 := receive false
def arm64 := receive true

end FastB3Exec

#print axioms FastBlakeModel.vector_blake3_0
#print axioms FastBlakeModel.vector_blake3_abc
#print axioms FastBlakeModel.vector_blake3_zeros1025
receipts FastB3Exec.x86_64, FastB3Exec.arm64
