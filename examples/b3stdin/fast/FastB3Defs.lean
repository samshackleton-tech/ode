import FastBlakeModel
import InLean

/-! # What the two contracts say

`definitions_of` makes Lean's definitions from the text of each contract, with these names. The first contract is the one for AArch64. The one for x86-64 has 28 of its
definitions too, and Lean makes these once. -/

namespace Fast
definitions_of (include_str "carol_b3stdin_fast_arm64.acc")
  "f2 hex_digit f1 hex64_byte f0 hex64_nl f11 g f10 round_ f12 permute_ f9 compress16 f8 chaining_value f7 block_cv f6 parent_value f14 slot_byte f13 slot_bytes f5 slot_parent f18 merge4_leaves f20 untranspose4 f25 lane4 f24 group4_block f26 cols4 f23 step4 f22 four_blocks f21 leaves4 f19 leaves4_flat f17 group4 f30 byte_at f29 padded f28 chain f27 leaf_at f16 tree_at f15 tail_cv f32 merge_root f31 finish_carry_merge f33 small f4 finish128 f37 put_state_byte f36 put_state f39 target_lvl f38 step128_tgt f35 store128 f41 carry_cv f40 carry_prev f46 group8 f45 group16 f44 group32 f43 block128_r64 f47 block128_l64 f42 side64 f48 empty_state f34 b3_state128 f3 b3_hash"
end Fast

namespace FastX86
definitions_of (include_str "carol_b3stdin_fast_x86_64.acc")
  "f19 reverse f23 lane16 f22 group16_block f24 columns f21 step16 f20 four_steps f18 leaves16 f27 parent_lane f26 parent_row f25 end_pair f17 group_value f36 side f35 dual f34 chain2 f33 chain4 f32 chain8 f31 leaves32 f30 parents f29 pairs f28 group32 f16 tree_at f15 tail_cv f4 finish128 f53 block128_r64 f54 block128_l64 f52 side64 f44 b3_state128 f3 b3_hash"
end FastX86
