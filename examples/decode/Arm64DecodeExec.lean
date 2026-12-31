import Receipt
import Arm64TextModel

/-!
# What the contracts of the AArch64 decoder mean

The rows of `arm64.tab` say which words are instructions and what their fields are (`Arm64Tab.parseArm64Tab`). `arm64_decode_word` finds for every word of
32 bits the one row that it belongs to, or none, and the fields; to write these fields into this row gives the word again (`WordSoundOut`).
`arm64-decode-check` writes `arm64DecodeVerdict` of its input. That is `1` only for a file in which each word of the code belongs to a row, needs no more
than the first byte of the input allows, and does not branch out of the code (`Arm64TextModel.arm64DecodeVerdict_sound`).
-/

namespace Arm64DecodeExec
open Ode Arm64Tab Arm64TextModel
open InLean (Is cons_ nil_ name_)

/-- The table that the decoder was made from. -/
def tab : String := include_str "arm64.tab"

/-! ## The decoder of one word, `arm64_decode_word` -/

def wordOutBytes (arm : Bool) (initial final : State) : List Nat :=
  (List.range 32).map fun k => (final.mem (initial.reg (if arm then 0 else 7) + k)).val

def wordIn (arm : Bool) (initial : State) : Nat :=
  initial.reg (if arm then 1 else 6)

def WordSoundOut (tabText : String) (arm : Bool) (initial final : State) : Prop :=
  let w := wordIn arm initial
  parseArm64Tab tabText = .ok specRows ∧
  wordOutBytes arm initial final = decWordOut w ∧
  (decOpcode w = 0 → ∀ r ∈ specRows, rowMatches r w = false) ∧
  (decOpcode w ≠ 0 →
    ∃ r ∈ specRows,
      r.id = decOpcode w ∧
      rowMatches r w = true ∧
      (∀ r' ∈ specRows, rowMatches r' w = true → r' = r) ∧
      specEncode r (decOps w r.id) = some w ∧
      decNeeds r.id = r.needs ∧
      decFlags r.id = r.flags ∧
      decNops r.id = r.fields.length)

private theorem word_pre_lt {arm : Bool} {pr : Program} {initial : State}
    (hpre : (Arm64Tab.order arm).pre pr initial) : wordIn arm initial < 4294967296 := by
  obtain ⟨x, y, ⟨fx, vx⟩, ⟨fy, vy⟩, hlt⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2 _ (List.Mem.head _)
  cases fx; · cases vx
  cases fy; · cases vy
  cases arm <;> simp [Arm64Tab.order, evalSpec, Contract.env, envIn, Contract.argRegs, argRegsArm, argRegsX86, List.lookup] at vx vy <;>
    subst vx vy <;> simp [binop] at hlt <;> simp [wordIn] <;> omega

theorem word_observed {tabText : String} {arm : Bool} {initial final : State} (htab : checkTabText tabText = true) (hw : wordIn arm initial < 4294967296)
    (post : (Arm64Tab.order arm).post Arm64Tab.text initial final) : WordSoundOut tabText arm initial final := by
  have ⟨htp, hz, hnz⟩ := arm64_decode_word_sound_of_tab tabText htab (wordIn arm initial) hw
  exact ⟨htp, Receipt.leaves post (.head _) (by cases arm <;> decide)
    (Is.of_value fun _ => Arm64Tab.f13.said _ (by cases arm <;> exact cons_ (name_ rfl) nil_)), hz, hnz⟩

/-- The receipt for `arm64_decode_word`. -/
def word (file : ByteArray) :=
  if known : checkTabText tab = true then
    Receipt.function Arm64Tab.order Arm64Tab.text (WordSoundOut tab) (fun pre => word_observed known (word_pre_lt pre)) file
  else .error "another table"

/-! ## The program `arm64-decode-check` -/

/-- The receipt for `arm64-decode-check`: it writes `arm64DecodeVerdict` of its input, about the rows of this table. -/
def program (file : ByteArray) :=
  if known : checkTabText tab = true then
    Receipt.program Arm64TextModel.order Arm64TextModel.text (fun input code io => parseArm64Tab tab = .ok specRows ∧ Receipt.Writes arm64DecodeVerdict input code io)
      (fun _ post => ⟨checkTabText_sound tab known, Receipt.writes (fun _ value =>
        Val.bytes_inj (Is.of_value (fun _ => Arm64TextModel.f24.said _ (cons_ (name_ rfl) nil_)) value)) post⟩) file
  else .error "another table"

end Arm64DecodeExec

#print axioms Arm64Tab.rows_pairwise_disjoint
#print axioms Arm64Tab.decode_encode_roundtrip
#print axioms Arm64TextModel.arm64DecodeVerdict_sound
receipts Arm64DecodeExec.word, Arm64DecodeExec.program
