import Receipt
import ElfModel
import B3HdrModel
import B32Model

/-!
# What the contract of `gate-check` means (`carol_gate_check.acc`)

The program writes `gateExecVerdict` of its input. That is `1` only if the first 52 bytes of its input are the ID of the contract in the object file that follows them, and this object is fit to be
linked (`GateElf.ValidElf64ETRel`). (`gateExecVerdict_sound`)
-/

namespace GateExec
open Ode InLean

/-! ## What the contract says: of its 79 definitions 76 are those of the three parts -/

definitions_of (include_str "carol_gate_check.acc") "f12 refusalByte f39 refusal f78 gateExecVerdict"

theorem gateExecVerdict_sound (inp : List Nat) (hbytes : ∀ b ∈ inp, b < 256)
    (h49 : gateExecVerdict inp = [49, 10]) :
    52 ≤ inp.length ∧
    ∃ accordOff accordSz,
      GateElf.ValidElf64ETRel (inp.drop 52) (inp.take 52) accordOff accordSz ∧
      inp.take 52 = GateB32.rfc4648Lower32
        (GateBlake3.blake3_256 (((inp.drop 52).drop accordOff).take accordSz)) := by
  unfold gateExecVerdict at h49
  split at h49
  · exact absurd h49 (by decide)
  · rename_i long
    have hwlen : (inp.take 52).length = 52 := by rw [List.length_take]; omega
    rw [show inp.extract 52 inp.length = inp.drop 52 from List.take_of_length_le (by rw [List.length_drop]; omega)] at h49
    have ⟨hflag, hcid⟩ := GateB32.verdictLine_sound _ _ _ hwlen h49
    have hvalid := GateElf.elfGateOut_sound (inp.drop 52) (inp.take 52) hwlen hflag
    have hacc := hvalid.accord_section_bounds
    have hb3 := GateB3Hdr.b3HdrBytes_eq_blake3 (inp.drop 52) (GateElf.elfGateOut (inp.drop 52) (inp.take 52))
      (fun x hx => hbytes x (List.mem_of_mem_drop hx)) hacc.2.2.2.2.2.2 hacc.2.2.2.2.2.1
    exact ⟨by omega, _, _, hvalid, hcid.trans (congrArg GateB32.rfc4648Lower32 hb3)⟩

/-- The receipt: a program with this contract writes `gateExecVerdict` of its input. -/
def receive := Receipt.program order text (Receipt.Writes gateExecVerdict) fun _ => Receipt.writes fun _ value =>
  Val.bytes_inj (Is.of_value (fun _ => f78.said _ (cons_ (name_ rfl) nil_)) value)

end GateExec

#print axioms GateExec.gateExecVerdict_sound
receipts GateExec.receive
