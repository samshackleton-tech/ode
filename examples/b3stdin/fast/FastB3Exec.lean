import Receipt
import FastB3Arm
import FastB3X86

/-!
# What the contracts of the fast `b3stdin` mean

There are two, `carol_b3stdin_fast_x86_64.acc` and `carol_b3stdin_fast_arm64.acc`: each names the steps of its own code. Both mean the same: the program
reads its whole input, of at most 2⁶⁴ − 1 bytes, writes its BLAKE3-256 hash in 64 hexadecimal digits and a new line
(`FastBlakeModel.b3stdinOutput`, by the text of the specification of BLAKE3), and ends with the status 0; or it ends with another status after an error of
the system.
-/

namespace FastB3Exec
open Ode FastBlakeModel
open InLean (Is cons_ nil_ name_ bytes_of_)

theorem short {l : List Byte} (h : l.length ≤ 18446744073709551615) : (l.map (·.val)).length < 2 ^ 64 := by rw [List.length_map]; omega

def x86_64 := Receipt.program FastX86.order FastX86.text (Receipt.Writes b3stdinOutput) fun most => Receipt.writes fun bytes value =>
  (Val.bytes_inj (Is.of_value (fun _ => FastX86.f27.said _ (cons_ (bytes_of_ (FastX86.f55.said _ (cons_ (name_ rfl) nil_))) nil_)) value)).trans (FastX86.x86_64 bytes (short (most _ rfl)))
def arm64 := Receipt.program Fast.order Fast.text (Receipt.Writes b3stdinOutput) fun most => Receipt.writes fun bytes value =>
  (Val.bytes_inj (Is.of_value (fun _ => Fast.f31.said _ (cons_ (bytes_of_ (Fast.f48.said _ (cons_ (name_ rfl) nil_))) nil_)) value)).trans (Fast.arm64 bytes (short (most _ rfl)))

end FastB3Exec

#print axioms FastBlakeModel.vector_blake3_0
#print axioms FastBlakeModel.vector_blake3_abc
#print axioms FastBlakeModel.vector_blake3_zeros1025
receipts FastB3Exec.x86_64, FastB3Exec.arm64
