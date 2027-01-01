import Receipt
import X86TextModel

/-!
# What the contracts of the x86-64 decoder mean

The rows of `x86.tab` say how each instruction is written in bytes (`X86Tab.parseX86Tab`). `x86_decode_one` says of a place in a buffer which row the bytes
there belong to, and how many they are, or that they belong to none; no two rows fit at one place (`OneSoundOut`). `x86-decode-check` writes `x86DecodeVerdict` of its
input. That is `1` only for a file whose code is one instruction after another, needs no more than the first byte of the input allows, and does not branch
out of the code (`X86TextModel.x86DecodeVerdict_sound_of_tab`).
-/

namespace X86DecodeExec
open Ode X86Tab X86TextModel
open InLean (Is cons_ nil_ name_ bytes_)

/-- The table that the decoder was made from. -/
def tab : String := include_str "x86.tab"

/-! ## The decoder of one instruction, `x86_decode_one` -/

def oneInBuf (arm : Bool) (initial : State) : List Nat :=
  (List.range (initial.reg (if arm then 1 else 6))).map fun k =>
    (initial.mem (initial.reg (if arm then 0 else 7) + k)).val

def oneInAt (initial : State) : Nat :=
  initial.reg 2

def OneSoundOut (tabText : String) (arm : Bool) (initial final : State) : Prop :=
  let b := oneInBuf arm initial
  let at_ := oneInAt initial
  parseX86Tab tabText = .ok specWays ∧
  final.reg 0 = decOne b at_ ∧
  (decOne b at_ = 0 ↔
    ∀ w ∈ specWays, ∀ bnd enc,
      encodeWay w bnd = some enc →
      at_ + enc.length ≤ b.length →
      (b.drop at_).take enc.length ≠ enc) ∧
  (decOne b at_ ≠ 0 →
    ∃ w ∈ specWays, ∃ bnd enc,
      decOne b at_ = packRes w.rowId w.wayId w.need enc.length ∧
      1 ≤ enc.length ∧ enc.length ≤ 15 ∧
      at_ + enc.length ≤ b.length ∧
      encodeWay w bnd = some enc ∧
      (b.drop at_).take enc.length = enc ∧
      (∀ w' ∈ specWays, ∀ bnd' enc',
        encodeWay w' bnd' = some enc' →
        at_ + enc'.length ≤ b.length →
        (b.drop at_).take enc'.length = enc' →
        w' = w ∧ enc' = enc))

private theorem oneInBuf_lt256 (arm : Bool) (initial : State) :
    ∀ x ∈ oneInBuf arm initial, x < 256 := by
  intro x hx
  unfold oneInBuf at hx
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
  exact (initial.mem _).isLt

theorem one_observed {tabText : String} {arm : Bool} {initial final : State} (htab : tabMatchesX86Tab tabText = true)
    (post : (X86Tab.order arm).post X86Tab.text initial final) : OneSoundOut tabText arm initial final := by
  have hb := oneInBuf_lt256 arm initial
  exact ⟨tabMatchesX86Tab_sound htab,
    Receipt.returns post rfl (Is.of_value fun _ => X86Tab.f23.said _ _ (by cases arm <;> exact cons_ (bytes_ rfl) (cons_ (name_ rfl) nil_))),
    (x86_decode_zero_iff_of_tab tabText htab (at_ := oneInAt initial) hb).2, fun h => (x86_decode_sound_of_tab tabText htab hb h).2⟩

/-- The receipt for `x86_decode_one`. -/
def one (file : ByteArray) :=
  if known : tabMatchesX86Tab tab = true then
    Receipt.function X86Tab.order X86Tab.text (OneSoundOut tab) (fun _ => one_observed known) file
  else .error "another table"

/-! ## The program `x86-decode-check` -/

/-- The receipt for `x86-decode-check`: it writes `x86DecodeVerdict` of its input, about the rows of this table. -/
def program (file : ByteArray) :=
  if known : tabMatchesX86Tab tab = true then
    Receipt.program X86TextModel.order X86TextModel.text (fun input code io => parseX86Tab tab = .ok specWays ∧ Receipt.Writes x86DecodeVerdict input code io)
      (fun _ post => ⟨tabMatchesX86Tab_sound known, Receipt.writes (fun _ value =>
        Val.bytes_inj (Is.of_value (fun _ => X86TextModel.f43.said _ (cons_ (name_ rfl) nil_)) value)) post⟩) file
  else .error "another table"

end X86DecodeExec

#print axioms X86Tab.x86_decode_complete_of_tab
#print axioms X86TextModel.x86DecodeVerdict_sound_of_tab
receipts X86DecodeExec.one, X86DecodeExec.program
