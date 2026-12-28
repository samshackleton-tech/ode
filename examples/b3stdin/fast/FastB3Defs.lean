import FastBlakeModel
import InLean

/-! # What the two contracts say

`definitions_of` makes Lean's definitions from the text of each contract, with these names. The first contract is the one for AArch64. The one for x86-64 has 28 of its
definitions too, and Lean makes these once. -/

namespace Fast
definitions_of (include_str "carol_b3stdin_fast_arm64.acc") "f0 hex_digit f13 hex64_byte f31 hex64_nl f1 g f2 round_ f3 permute_ f5 compress16 f14 chaining_value f15 block_cv f16 parent_value f8 slot_byte f18 slot_bytes f19 slot_parent f17 merge4_leaves f27 untranspose4 f4 lane4 f6 group4_block f9 cols4 f10 step4 f25 four_blocks f26 leaves4 f28 leaves4_flat f29 group4 f35 byte_at f36 padded f37 chain f39 leaf_at f40 tree_at f41 tail_cv f20 merge_root f22 finish_carry_merge f38 small f42 finish128 f11 put_state_byte f12 put_state f23 target_lvl f24 step128_tgt f30 store128 f21 carry_cv f32 carry_prev f33 group8 f34 group16 f43 group32 f45 block128_r64 f44 block128_l64 f46 side64 f7 empty_state f47 b3_state128 f48 b3_hash"
end Fast

namespace FastX86
definitions_of (include_str "carol_b3stdin_fast_x86_64.acc") "f1 reverse f5 lane16 f28 group16_block f18 columns f34 step16 f35 four_steps f36 leaves16 f16 parent_lane f17 parent_row f15 end_pair f37 group_value f30 side f31 dual f32 chain2 f33 chain4 f44 chain8 f45 leaves32 f29 parents f46 pairs f47 group32 f48 tree_at f51 tail_cv f52 finish128 f50 block128_r64 f49 block128_l64 f53 side64 f54 b3_state128 f55 b3_hash"
end FastX86
