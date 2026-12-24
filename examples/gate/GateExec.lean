import Receipt
import GateExecBridge

/-!
# What the contract of `gate-check` means (`carol_gate_check.acc`)

The program writes `gateExecVerdict` of its input. That is `1` only if the first 52 bytes of its input are the ID of the contract in the object file that follows them, and this object is fit to be
linked (`GateElf.ValidElf64ETRel`). The contract's 79 equations are those of the three parts (`Gate.lean`), with other names. (`gateExecVerdict_sound`)
-/

namespace GateExec
open Ode

def execOrder (arm : Bool) : ExecSpec :=
  { arm64 := arm,
    stack := 1064960,
    maxStdin := some 1048576,
    outExpr := .call "gate_exec_verdict" (.cons (.name "stdin") .nil),
    needs := [] }

/-- The receipt: a program with this contract writes `gateExecVerdict` of its input. -/
def receive := Receipt.program execOrder expectedExecDefsNew (Receipt.Writes gateExecVerdict) fun _ => Receipt.writes fun _ => says (by decide)

end GateExec

#print axioms GateExec.gateExecVerdict_sound
receipts GateExec.receive
