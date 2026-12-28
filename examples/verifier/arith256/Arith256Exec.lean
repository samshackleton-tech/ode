import Receipt
import Arith256Model

/-!
# What the contract of `arith256-verify` means (`carol_arith256_verify.acc`)

The program writes one byte, `streamOk` of its input. It is 1 only if every group of the input is a refutation, by the rules that Ode's own verifier has for
arithmetic (`Ode.Arithmetic.refutes`), so that its premises hold for no integers (`Arith256Model.streamOk_sound`).
-/

namespace Arith256Exec
open Ode InLean Arith256Spec

/-- The receipt: a program with this contract writes one byte, `streamOk` of its input. -/
def receive := Receipt.program order text (Receipt.Writes execOut) fun _ => Receipt.writes fun _ value =>
  Val.bytes_inj (Is.of_value (fun _ => f63.said _ (cons_ (name_ rfl) nil_)) value)

end Arith256Exec

#print axioms Arith256Model.streamOk_sound
receipts Arith256Exec.receive
