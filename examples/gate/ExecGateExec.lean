import Receipt
import ExecGateExecBridge

/-!
# What the contract of `exec-gate-check` means (`carol_exec_gate_check.acc`)

The program writes `execGateVerdict` of its input. That is `1` only if the first 52 bytes of its input are the ID of the contract in the program that follows them, and this program is fit to be
started (`GateExecElf.ValidElf64ETExec`). The contract has 82 equations. (`execGateVerdict_sound`)
-/

namespace ExecGateExec
open Ode

def execOrder (arm : Bool) : ExecSpec :=
  { arm64 := arm,
    stack := 1785856,
    maxStdin := some 1769472,
    outExpr := .call "exec_gate_verdict" (.cons (.name "stdin") .nil),
    needs := [] }

/-- The receipt: a program with this contract writes `execGateVerdict` of its input. -/
def receive := Receipt.program execOrder expectedExecDefsNew (Receipt.Writes execGateVerdict) fun _ => Receipt.writes fun _ => says (by decide)

end ExecGateExec

#print axioms ExecGateExec.execGateVerdict_sound
receipts ExecGateExec.receive
