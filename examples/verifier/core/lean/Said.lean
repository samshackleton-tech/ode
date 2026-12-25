import FromText
/-!
# `ode_verify` answers `fn_verify.answer`

The first definition of the contract's text is what the output is. It says what `fn_verify.answer` says in `Definitions.lean`.
-/

namespace OdeVerify

open Ode (Value)

set_option maxRecDepth 100000 in
definitions_of_text

theorem answer_said {input out : List Nat} (h : Value Text.theDefs [("stdin", .bytes input)] (.call "f0" (.cons (.name "stdin") .nil)) (.bytes out)) : out = fn_verify.answer input := by
  obtain ⟨k, h⟩ := h
  have e := Text.call_ (f := "f0") rfl Text.found.f0 (Text.cons_ (Text.name_ rfl) Text.nil_) (fun m _ => Text.all_of Text.every m _ Text.mem.f0 input) k (Nat.le_refl k) _ h
  exact Ode.Val.bytes_inj e

end OdeVerify
