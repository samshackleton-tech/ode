import Receipt
import Arith256Model
import Arith256Bridge3

/-!
# What the contract of `arith256-verify` means (`carol_arith256_verify.acc`)

The program writes one byte, `streamOk` of its input. It is 1 only if every group of the input is a refutation, by the rules that Ode's own verifier has for
arithmetic (`Ode.Arithmetic.refutes`), so that its premises hold for no integers (`Arith256Model.streamOk_sound`).
-/

namespace Arith256Exec
open Ode Ode.Arithmetic
open Arith256Eval Arith256Spec Arith256Model Arith256Bridge

def execOrder (arm : Bool) : ExecSpec :=
  { arm64 := arm,
    stack := 1200128,
    maxStdin := some 1048576,
    outExpr := .call "f0" (.cons (.name "stdin") .nil),
    needs := [] }

/-- The receipt: a program with this contract writes one byte, `streamOk` of its input. -/
def receive := Receipt.program execOrder Arith256Defs.expectedDefs (Receipt.Writes execOut) fun _ =>
  Receipt.writes fun _ value => Val.bytes_inj (value.unique (f0_gives (checkShape_sound (by decide)) _))

end Arith256Exec

#print axioms Arith256Model.streamOk_sound
receipts Arith256Exec.receive
