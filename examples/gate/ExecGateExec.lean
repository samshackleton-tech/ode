import Receipt
import ExecGateModel
import B3HdrModel
import B32Model

/-!
# What the contract of `exec-gate-check` means (`carol_exec_gate_check.acc`)

The program writes `execGateVerdict` of its input. That is `1` only if the first 52 bytes of its input are the ID of the contract in the program that follows them, and this program is fit to be
started (`GateExecElf.ValidElf64ETExec`). (`execGateVerdict_sound`)
-/

namespace ExecGateExec
open Ode InLean

/-! ## What the contract says: of its 82 definitions 79 are those of the three parts -/

definitions_of (include_str "carol_exec_gate_check.acc") "f10 refusalByte f36 refusal f81 execGateVerdict"

theorem execGateVerdict_sound (inp : List Nat) (hbytes : ∀ b ∈ inp, b < 256)
    (h49 : execGateVerdict inp = [49, 10]) :
    52 ≤ inp.length ∧
    ∃ accordOff accordSz,
      GateExecElf.ValidElf64ETExec (inp.drop 52) accordOff accordSz ∧
      inp.take 52 = GateB32.rfc4648Lower32
        (GateBlake3.blake3_256 (((inp.drop 52).drop accordOff).take accordSz)) := by
  unfold execGateVerdict at h49
  split at h49
  · exact absurd h49 (by decide)
  · rename_i long
    rw [show inp.extract 52 inp.length = inp.drop 52 from List.take_of_length_le (by rw [List.length_drop]; omega)] at h49
    have ⟨hflag, hcid⟩ := GateB32.verdictLine_sound _ _ _ (show (inp.take 52).length = 52 by rw [List.length_take]; omega) h49
    have hvalid := GateExecElf.execGateOut_sound (inp.drop 52) hflag
    have hacc := hvalid.accord_section_bounds
    have hb3 := GateB3Hdr.b3HdrBytes_eq_blake3 (inp.drop 52) (GateExecElf.execGateOut (inp.drop 52))
      (fun x hx => hbytes x (List.mem_of_mem_drop hx)) hacc.2.2.2.2.2.2 hacc.2.2.2.2.2.1
    exact ⟨by omega, _, _, hvalid, hcid.trans (congrArg GateB32.rfc4648Lower32 hb3)⟩

/-- The receipt: a program with this contract writes `execGateVerdict` of its input. -/
def receive := Receipt.program order text (Receipt.Writes execGateVerdict) fun _ => Receipt.writes fun _ value =>
  Val.bytes_inj (Is.of_value (fun _ => f81.said _ (cons_ (name_ rfl) nil_)) value)

end ExecGateExec

#print axioms ExecGateExec.execGateVerdict_sound
receipts ExecGateExec.receive
