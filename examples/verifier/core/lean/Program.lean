import Receipt
import Verdict
/-!
# The program

`Verdict.lean` says what follows if the answer is the one that the contract of `ode_verify` asks for. Here is what the program in a file does, if `accord-verify-lean` accepts this file: it reads its input, and writes `1 00` only if the input is as
`Verified` says.
-/

namespace OdeVerify

open Ode (Byte ExecSpec IoState)
open InLean (cons_ nil_ name_)

/-- What the contract says of the output is `fn_verify.answer`. -/
theorem answer_said {input out : List Nat} (h : Ode.Value text [("stdin", .bytes input)] (.call "f252" (.cons (.name "stdin") .nil)) (.bytes out)) : out = fn_verify.answer input :=
  Ode.Val.bytes_inj (InLean.Is.of_value (fun _ => f252.said input (cons_ (name_ rfl) nil_)) h)

/-- It reads all of its input and ends with the status 0. If it has written `1 00`, the input is as `Verified` says. Or it ends with another status, after an error of the system. -/
def Answers (input : List Byte) (code : Nat) (io : IoState) : Prop :=
  if io.failed then 1 ≤ code ∧ code < 256
  else code = 0 ∧ io.stdin = [] ∧ (io.stdout.map (·.val) = nums "1 00\n".toUTF8 → Verified (bytesOf (input.map (·.val))))

theorem answers {defs : List Ode.Def} {spec : ExecSpec} {input : List Byte} {code : Nat} {io : IoState}
    (said : ∀ {out}, Ode.Value defs [("stdin", .bytes (input.map (·.val)))] spec.outExpr (.bytes out) → out = fn_verify.answer (input.map (·.val))) (post : Ode.ExecPost spec defs input code io) : Answers input code io := by
  have w := Ode.Receipt.writes (fun _ => said) post
  unfold Ode.Receipt.Writes at w
  unfold Answers
  split
  · rwa [ite_eq_left ‹_›] at w
  · rw [ite_eq_right ‹_›] at w
    refine ⟨w.1, w.2.1, fun h => one_object ?_⟩
    rw [nums_bytesOf fun x hx => by obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; exact b.isLt]
    exact w.2.2.symm.trans h

/-- The receipt: a program with this contract, for either processor, `Answers`. `order` is what else the contract asks, besides its equations: the stack that there has to be, and that there is no more than 1 MiB to read. -/
def receive := Ode.Receipt.program order text Answers fun _ => answers answer_said

end OdeVerify

receipts OdeVerify.receive
