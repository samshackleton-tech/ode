import Receipt
import ArithExecBridge3

/-!
# What the contract of `arith-verify` means (`carol_arith_verify.acc`)

The program writes `verdictLine (streamTag input)`. That is `1` only if every group of its input is a refutation, by the rules that Ode's own verifier has
for arithmetic (`Ode.Arithmetic.refutes`), so that its premises hold for no integers (`ArithStream.verdictLine_sound`).
-/

namespace ArithExec
open Ode ArithStream ArithExecBridge

def execOrder (arm : Bool) : ExecSpec :=
  { arm64 := arm,
    stack := 147456,
    maxStdin := some 32768,
    outExpr := .call "verdict_line" (.cons (.call "f0" (.cons (.name "stdin") .nil)) .nil),
    needs := [] }

/-- What the equations come to. -/
theorem says {defs : List Def} (known : checkShapeNew defs = true) {input out : List Nat}
    (value : Value defs [("stdin", .bytes input)] (.call "verdict_line" (.cons (.call "f0" (.cons (.name "stdin") .nil)) .nil)) (.bytes out)) :
    out = verdictLine (streamTag input) :=
  Val.bytes_inj ((liftValueNew (checkShapeNew_sound known) (by decide) (by decide) (by decide) value).unique
    (verdict_gives (ds := expectedDefs) (by decide) input))

/-- The receipt: a program with this contract writes the verdict on its input, `1` or `0` and a new line. -/
def receive := Receipt.program execOrder checkShapeNew (Receipt.Writes fun input => verdictLine (streamTag input)) fun known _ => Receipt.writes fun _ => says known

end ArithExec

#print axioms ArithStream.verdictLine_sound
receipts ArithExec.receive
