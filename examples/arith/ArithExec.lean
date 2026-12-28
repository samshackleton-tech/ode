import Receipt
import ArithStream

/-!
# What the contract of `arith-verify` means (`carol_arith_verify.acc`)

The program writes `verdictLine (streamTag input)`. That is `1` only if every group of its input is a refutation, by the rules that Ode's own verifier has
for arithmetic (`Ode.Arithmetic.refutes`), so that its premises hold for no integers (`ArithStream.verdictLine_sound`).
-/

namespace ArithExec
open Ode ArithStream InLean

/-- The receipt: a program with this contract writes the verdict on its input, `1` or `0` and a new line. -/
def receive := Receipt.program order text (Receipt.Writes fun input => verdictLine (streamTag input)) fun _ => Receipt.writes fun _ value =>
  Val.bytes_inj (Is.of_value (fun _ => f10.said _ (cons_ (f50.said _ (cons_ (name_ rfl) nil_)) nil_)) value)

end ArithExec

#print axioms ArithStream.verdictLine_sound
receipts ArithExec.receive
