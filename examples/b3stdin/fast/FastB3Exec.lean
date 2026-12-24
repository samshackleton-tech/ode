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
open Ode
open FastBlakeModel FastB3Eval FastB3CommonDefs FastB3Common
open FastB3ArmDefs (ArmShape checkArmShape checkArmShape_sound)
open FastB3X86Defs (X86Shape checkX86Shape checkX86Shape_sound)

def execOrder (arm : Bool) : ExecSpec :=
  { arm64 := arm,
    stack := 163840,
    maxStdin := some 18446744073709551615,
    outExpr := FastB3Common.outExpr,
    needs := if arm then [] else ["avx512"] }

/-- The definitions of the two contracts, by the names of the source files. -/
def definitions (arm : Bool) : List Def :=
  [d_m2__g, d_m2__round, d_m2__permute, d_m2__compress16, d_chaining_value, d_block_cv, d_parent_value, d_byte_at, d_padded, d_chain, d_leaf_at,
    d_small, d_empty_state, d_slot_byte, d_slot_bytes, d_slot_parent, d_carry_cv, d_target_lvl, d_merge_root, d_put_state_byte, d_put_state,
    d_step128_tgt, d_side64_spec, d_carry_prev_spec, d_store128_spec, d_finish_carry_merge, d_finish128_spec, d_b3_state128, d_b3_hash, d_hex_digit,
    d_hex64_byte, d_hex64_nl] ++
  if arm then open FastB3ArmDefs in
    [d_m3__lane4, d_m3__group4_block, d_m3__cols4, d_m3__step4, d_m3__four_blocks, d_m3__leaves4, d_m3__untranspose4, d_m3__leaves4_flat, d_merge4_leaves,
    d_group4, d_group8_arm, d_group16_arm, d_group32_arm, d_arm_tree_at, d_block128_l64, d_block128_r64, d_tail_cv_spec]
  else open FastB3X86Defs in
    [d_m3__lane, d_m3__group, d_m4__reverse, d_m4__side, d_m4__dual, d_m4__chain2, d_m4__chain4, d_m4__chain8, d_m4__leaves, d_m4__parents, d_m4__pairs,
    d_columns, d_compress_group, d_four_steps, d_leaves, d_parent_lane, d_parent_row, d_end_pair, d_group32, d_group_value_at, d_wide_tree_at,
    d_block128_l64, d_block128_r64, d_tail_cv_spec]

def ExecShape (arm : Bool) (ds : List Def) : Prop :=
  CommonShape ds ∧ if arm then ArmShape ds else X86Shape ds

def checkExecShape (arm : Bool) (ds : List Def) : Bool :=
  checkCommonShape ds && if arm then checkArmShape ds else checkX86Shape ds

theorem checkExecShape_sound {arm : Bool} {ds : List Def} (h : checkExecShape arm ds = true) :
    ExecShape arm ds := by
  unfold checkExecShape at h
  simp only [Bool.and_eq_true] at h
  refine ⟨checkCommonShape_sound h.1, ?_⟩
  cases arm
  · exact checkX86Shape_sound h.2
  · exact checkArmShape_sound h.2

theorem says {arm : Bool} {defs : List Def} (known : checkExecShape arm defs = true) {input out : List Nat} (short : input.length < 2 ^ 64)
    (bytes : ∀ b ∈ input, b < 256) (value : Value defs [("stdin", .bytes input)] FastB3Common.outExpr (.bytes out)) : out = b3stdinOutput input := by
  have ⟨common, own⟩ := checkExecShape_sound known
  cases arm with
  | true => exact Val.bytes_inj (value.unique (FastB3Arm.outExpr_gives common own input bytes short))
  | false => exact Val.bytes_inj (value.unique (FastB3X86.outExpr_gives common own input bytes short))

theorem definitions_ok : ∀ arm, checkExecShape arm (definitions arm) = true := by decide

/-- The receipt for one of the two contracts: the program writes the BLAKE3 hash of its input. -/
def receive (arm : Bool) := Receipt.program (fun _ => execOrder arm) (definitions arm) (Receipt.Writes b3stdinOutput) fun most =>
  Receipt.writes (says (definitions_ok arm) (by have := most _ rfl; simp only [List.length_map]; omega))

def x86_64 := receive false
def arm64 := receive true

end FastB3Exec

#print axioms FastBlakeModel.vector_blake3_0
#print axioms FastBlakeModel.vector_blake3_abc
#print axioms FastBlakeModel.vector_blake3_zeros1025
receipts FastB3Exec.x86_64, FastB3Exec.arm64
