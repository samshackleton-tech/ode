import Receipt
import FastB3Common

/-!
# What the contract of `b3_compress_in_place.ode` means (`carol_compress_arm64.acc`)

The function compresses one block of BLAKE3 in place, with the arguments of `blake3_servil_hybrid_c1`, which BLAKE3-Servil calls on AArch64. Its Lean proofs about
the Rust code of `hash` assume of that kernel what they call `C1` (`tools/verify/api/Kernel.lean`): for every chaining value, block, counter, length and flags,
the chaining value afterwards is that of the specification's `BLAKE3_COMPRESS`. `C1` below says the same of the registers and the memory of an AArch64
processor, and `compress` says that every file with this contract that `accord-verify-lean` accepts has a function that does it.
-/

namespace CompressExec
open Ode Blake3Words Specified
open InLean (cons_ nil_ name_)

definitions_of (include_str "carol_compress_arm64.acc") "f0 Fast.g f1 Fast.round_ f2 Fast.permute_ f3 Fast.compress16 f4 Fast.chaining_value f5 Fast.block_cv"

/-- `n` bytes of the memory from `a` on. -/
def memory (s : State) (a n : Nat) : List Nat := (List.range n).map fun k => (s.mem (a + k)).val

/-- Eight words in memory, each with its lowest byte first. -/
def stored (cv : Vector UInt32 8) : List Nat := (Blake3.bytesLE cv.toList).data.toList.map UInt8.toNat

/-- One block is compressed in place: `x0` has the address of its 64 bytes, all of which count; `x2` that of the chaining value; `x3` the counter; `x4` the flags in
its lowest byte and the length in its fourth. (The model of the processor has `x4` under the number 31.) -/
def C1 (s s' : State) : Prop :=
  ∀ (cv : Vector UInt32 8) (n f : Nat), n < 256 → f < 256 → memory s (s.reg 2) 32 = stored cv → s.reg 31 = n * 2 ^ 24 + f →
    memory s' (s.reg 2) 32 = stored (Blake3.first8 (Blake3.BLAKE3_COMPRESS cv (Blake3.wordsLE (message (memory s (s.reg 0) 64)) 0 16) (s.reg 3).toUInt64 n.toUInt32 f.toUInt32))

theorem stored_eq (cv : Vector UInt32 8) : stored cv = Fast.held (H cv) := by
  obtain ⟨⟨l⟩, e⟩ := cv
  match l, e with
  | [x0, x1, x2, x3, x4, x5, x6, x7], _ =>
    have b : ∀ x : UInt32, [x.toUInt8.toNat, (x >>> 8).toUInt8.toNat, (x >>> 16).toUInt8.toNat, (x >>> 24).toUInt8.toNat] =
        [(W x).val % 256, (W x).val / 256 % 256, (W x).val / 65536 % 256, (W x).val / 16777216 % 256] := fun x => by simp [W, Nat.shiftRight_eq_div_pow]
    let q := fun x : UInt32 => [x.toUInt8.toNat, (x >>> 8).toUInt8.toNat, (x >>> 16).toUInt8.toNat, (x >>> 24).toUInt8.toNat]
    have r : ∀ x, q x = _ := b
    rw [Fast.held_serialize]
    show q x0 ++ (q x1 ++ (q x2 ++ (q x3 ++ (q x4 ++ (q x5 ++ (q x6 ++ (q x7 ++ []))))))) = _
    simp only [r]
    rfl

theorem says {p : Program} {s s' : State} (pre : (order true).pre p s) (post : (order true).post text s s') : C1 s s' := by
  intro cv n f hn hf before packed
  have out : memory s' (s.reg 2) 32 = Fast.block_cv (memory s (s.reg 2) 32) (memory s (s.reg 0) 64) (s.reg 3) (s.reg 31 / 16777216) (s.reg 31 &&& 255) :=
    Receipt.leaves post (.head _) (by decide) (InLean.Is.of_value fun _ => f5.said _ _ _ _ _
      (cons_ (name_ rfl) (cons_ (name_ rfl) (cons_ (name_ rfl) (cons_ (InLean.div_ (name_ rfl) (InLean.num_ rfl)) (cons_ (InLean.and_ (name_ rfl) (InLean.num_ rfl)) nil_))))))
  have small : ∀ b ∈ memory s (s.reg 0) 64, b < 256 := fun b m => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp m; exact (s.mem _).isLt
  obtain ⟨l, hl⟩ : ∃ l, l = memory s (s.reg 0) 64 := ⟨_, rfl⟩
  have len : l.length = 64 := by rw [hl]; simp [memory]
  rw [← hl] at small out ⊢
  have a := Fast.At.all small
  rw [len] at a
  have w := Specified.block_eq l small 0 64 0 (by omega) (by omega)
  have whole : (message l).extract 0 64 = message l := by
    apply ByteArray.ext; rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by rw [show (message l).data.size = l.length from message_size l]; omega)
  rw [whole] at w
  have t : s.reg 3 < 2 ^ 64 := pre.2.1 3
  rw [out, before, stored_eq, packed, show (n * 2 ^ 24 + f) / 16777216 = n by omega, show (n * 2 ^ 24 + f) &&& 255 = f from (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (by omega), stored_eq, step_eq,
    show Blake3.wordsLE (message l) 0 16 = Blake3.wordsLE (message l) (64 * 0) 16 from rfl, w, show n.toUInt32.toNat = n by simp [Nat.toUInt32]; omega, show f.toUInt32.toNat = f by simp [Nat.toUInt32]; omega]
  exact Fast.block_cv_eq (H cv) a.block t (by omega) (by omega)

/-- The receipt. -/
def compress := Receipt.function order text (fun arm s s' => arm = true → C1 s s') fun pre post arm => by subst arm; exact says pre post

end CompressExec

receipts CompressExec.compress
