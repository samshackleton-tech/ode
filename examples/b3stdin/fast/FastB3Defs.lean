import FastBlakeModel
import Specified
import InLean

/-! # What the two contracts say

`definitions_of` makes Lean's definitions from the text of each contract, with these names. The first contract is the one for AArch64. The one for x86-64 has 28 of its
definitions too, and Lean makes these once. -/

namespace Fast
definitions_of (include_str "carol_b3stdin_fast_arm64.acc") "f0 hex_digit f13 hex64_byte f33 hex64_nl f1 g f2 round_ f3 permute_ f5 compress16 f15 chaining_value f16 block_cv f17 parent_value f8 slot_byte f14 slot_bytes f34 slot_parent f18 merge4_leaves f22 untranspose4 f4 lane4 f6 group4_block f9 cols4 f10 step4 f21 four_blocks f23 leaves4 f24 leaves4_flat f26 group4 f40 byte_at f41 padded f42 chain f43 leaf_at f44 tree_at f45 tail_cv f38 merge_root f39 finish_carry_merge f46 small f47 finish128 f11 put_state_byte f12 put_state f19 target_lvl f20 step128_tgt f25 store128 f35 carry_cv f36 carry_prev f27 group8 f28 group16 f29 group32 f31 block128_r64 f30 block128_l64 f32 side64 f7 empty_state f37 b3_state128 f48 b3_hash"
end Fast

namespace FastX86
definitions_of (include_str "carol_b3stdin_fast_x86_64.acc") "f1 reverse f5 lane16 f27 group16_block f12 columns f33 step16 f34 four_steps f35 leaves16 f22 parent_lane f23 parent_row f17 end_pair f36 group_value f29 side f30 dual f31 chain2 f32 chain4 f44 chain8 f45 leaves32 f28 parents f46 pairs f47 group32 f49 tree_at f50 tail_cv f51 finish128 f48 block128_r64 f52 block128_l64 f53 side64 f54 b3_state128 f55 b3_hash"
end FastX86
