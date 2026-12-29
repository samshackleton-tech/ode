import InLean
/-!
# What the contract of `./accord-verify-ode` says

Its definitions, made from its text, under the names of the specification: `facts.le` is `le` of `facts_spec.ode`. (`make_lean.py` writes this file.)
-/

namespace OdeVerify

/-! The constants of the specification: names for numbers. -/

macro "fn_tokens.NAME" : term => `((22 : Nat))
macro "cfg_verify.REG" : term => `((16 : Nat))
macro "fn_tokens.STACK" : term => `((16 : Nat))
macro "cfg_verify.PC" : term => `((905 : Nat))
macro "fn_tokens.SPEC" : term => `((12 : Nat))
macro "fn_contract.PARAM" : term => `((12 : Nat))
macro "fn_tokens.BAD" : term => `((2 : Nat))
macro "cfg_verify.LOOP" : term => `((2 : Nat))
macro "fn_contract.SUM" : term => `((2 : Nat))
macro "fn_tokens.CLOSE" : term => `((2 : Nat))
macro "fn_proof.VARIABLES" : term => `((2 : Nat))
macro "fn_prog.READ" : term => `((1001 : Nat))
macro "fn_tokens.IN" : term => `((17 : Nat))
macro "cfg_verify.ASIDE" : term => `((128 : Nat))
macro "fn_tokens.CONTRACT" : term => `((14 : Nat))
macro "fn_tokens.FN" : term => `((13 : Nat))
macro "fn_proof.FACT" : term => `((8 : Nat))
macro "fn_tokens.MINUS" : term => `((8 : Nat))
macro "fn_tokens.TOKEN" : term => `((8 : Nat))
macro "fn_contract.RESULT" : term => `((8 : Nat))
macro "cfg_verify.STACK" : term => `((911 : Nat))
macro "cfg_verify.WANT" : term => `((910 : Nat))
macro "fn_tokens.EQUAL" : term => `((9 : Nat))
macro "cfg_verify.MACH" : term => `((908 : Nat))
macro "cfg_verify.HEAD" : term => `((909 : Nat))
macro "fn_proof.B" : term => `((20 : Nat))
macro "fn_tokens.NAT" : term => `((20 : Nat))
macro "fn_tokens.DOTS" : term => `((11 : Nat))
macro "fn_tokens.LINE" : term => `((25 : Nat))
macro "cfg_verify.GOES_ON" : term => `((896 : Nat))
macro "fn_tokens.COMMA" : term => `((5 : Nat))
macro "cfg_verify.RIGHT" : term => `((5 : Nat))
macro "fn_contract.STACK" : term => `((5 : Nat))
macro "facts.COUNT" : term => `((3 : Nat))
macro "fn_proof.FACTS" : term => `((3 : Nat))
macro "fn_tokens.BEGIN" : term => `((3 : Nat))
macro "fn_contract.KIND" : term => `((3 : Nat))
macro "fn_tokens.COLON" : term => `((6 : Nat))
macro "fn_contract.PARAMS" : term => `((6 : Nat))
macro "facts.FAR" : term => `((4611686018427387904 : Nat))
macro "cfg_verify.ON" : term => `((906 : Nat))
macro "cfg_verify.SP_THEN" : term => `((912 : Nat))
macro "fn_tokens.RESULT" : term => `((21 : Nat))
macro "facts.FACT" : term => `((80 : Nat))
macro "fn_prog.COUNT" : term => `((1000 : Nat))
macro "fn_contract.NONE" : term => `((4294967297 : Nat))
macro "cfg_verify.THEN" : term => `((928 : Nat))
macro "fn_tokens.VARTIME" : term => `((18 : Nat))
macro "facts.MOST" : term => `((1099511627775 : Nat))
macro "fn_tokens.PLUS" : term => `((7 : Nat))
macro "facts.ZERO" : term => `((32 : Nat))
macro "fn_proof.KEPT" : term => `((32 : Nat))
macro "cfg_verify.SLOT" : term => `((32 : Nat))
macro "fn_contract.DEF" : term => `((32 : Nat))
macro "facts.NONE_ADDED" : term => `((1099511627776 : Nat))
macro "facts.STAY" : term => `((4398046511104 : Nat))
macro "cfg_verify.TOP" : term => `((907 : Nat))
macro "fn_proof.READ" : term => `((0 : Nat))
macro "cfg_verify.NEXT" : term => `((0 : Nat))
macro "fn_contract.BAD" : term => `((0 : Nat))
macro "fn_tokens.COUNT" : term => `((0 : Nat))
macro "cfg_verify.WHY" : term => `((904 : Nat))
macro "fn_tokens.END" : term => `((4 : Nat))
macro "cfg_verify.LEFT" : term => `((4 : Nat))
macro "fn_contract.VALUE" : term => `((4 : Nat))
macro "fn_proof.VARIABLE" : term => `((4 : Nat))
macro "fn_tokens.U64" : term => `((19 : Nat))
macro "fn_tokens.ENSURES" : term => `((15 : Nat))
macro "cfg_verify.SP" : term => `((1 : Nat))
macro "fn_contract.AT" : term => `((1 : Nat))
macro "fn_proof.PLACE" : term => `((1 : Nat))
macro "fn_tokens.OPEN" : term => `((1 : Nat))
macro "fn_tokens.READ" : term => `((1 : Nat))
macro "fn_tokens.NUMBER" : term => `((23 : Nat))
macro "fn_tokens.ARROW" : term => `((10 : Nat))

definitions_of (include_str "accord-verify-ode.acc") "f0 facts.clean f1 fn_proof.old_name f2 facts.opposite f3 fn_verify.elf_at f4 b32_verdict.b32_idx f5 fn_object.zeros f6 fn_proof.relation f7 elf.eq_cid_at f8 elf.rd_u16 f9 b3_slice.b3_rotr7 f10 b3_slice.b3_rotr8 f11 fn_contract.def_type f12 fn_code.arm64_reg f13 facts.sym f14 fn_code.hop f15 elf.is_ode_cid_name f16 words.at f17 cfg_verify.verdict f18 cfg_verify.is_variable f19 fn_object.up8 f20 fn_object.sym_at f21 fn_object.called_at f22 fn_tokens.is_digit f23 facts.least f24 words.zero f25 words.clear f26 b3_slice.b3_zero32_bytes f27 b3_slice.b3_split_chunks f28 cfg_verify.link_bytes f29 facts.reach f30 facts.num f31 facts.known f32 fn_code.x86_cond f33 fn_prog.pack f34 b32_verdict.b32_char f35 fn_tokens.is_letter f36 fn_tokens.run_end f37 cfg_verify.cell f38 b3_slice.b3_xor_out_byte f39 b3_slice.b3_xor_out_bytes f40 cfg_verify.both f41 fn_contract.here f42 b3_slice.b3_byte_of_u32 f43 fn_object.name_ok f44 b3_slice.b3_rotr12 f45 fn_contract.arg_reg f46 facts.cell f47 facts.number f48 cfg_verify.returned f49 fn_object.acc_at f50 b32_verdict.b32_char_eq f51 b32_verdict.b32_chunk4 f52 b32_verdict.b32_chunks_ok f53 b3_slice.b3_perm_idx f54 fn_proof.find f55 cfg_verify.outlives_call f56 fn_verify.copy52 f57 b3_slice.b3_perm_byte f58 b3_slice.b3_perm_bytes f59 b3_slice.b3_add32 f60 fn_contract.in_type f61 fn_contract.result_fits f62 fn_tokens.token f63 fn_tokens.start f64 fn_tokens.kind f65 fn_contract.next f66 fn_contract.after_atom f67 fn_tokens.length f68 fn_contract.digit f69 cfg_verify.grower f70 fn_tokens.symbol2 f71 b3_slice.b3_iv_word f72 b3_slice.b3_iv_byte f73 b3_slice.b3_iv_bytes f74 b3_slice.b3_rotr16 f75 b3_slice.b3_g_word f76 cfg_verify.is_kept f77 cfg_verify.as_then f78 cfg_verify.as_then_n f79 fn_prog.starts_at f80 elf.rd_u32 f81 b3_slice.b3_init_st_word f82 b3_slice.b3_init_st_byte f83 fn_object.some_name_ok f84 b3_slice.b3_init_st_bytes f85 b3_slice.b3_col_word f86 b3_slice.b3_col_byte f87 b3_slice.b3_col_bytes f88 fn_prog.byte_at f89 fn_prog.bytes_at f90 fn_code.arm64_cond f91 fn_code.ins f92 fn_code.arm64_sp f93 fn_code.arm64_rri f94 fn_code.arm64_rrr f95 fn_code.arm64_sel f96 fn_code.x86_rr f97 fn_code.arm64_ins f98 fn_code.x86_ri f99 fn_code.x86_num f100 fn_code.x86_sel f101 fn_code.x86_stack f102 fn_code.x86_wide f103 fn_code.x86_ins f104 b3_slice.b3_slice_byte f105 b3_slice.b3_block64 f106 b3_slice.b3_cat64_byte f107 b3_slice.b3_cat64_bytes f108 b3_slice.b3_diag_word f109 b3_slice.b3_diag_byte f110 b3_slice.b3_diag_bytes f111 b3_slice.b3_round_bytes f112 b3_slice.b3_rounds7 f113 b3_slice.b3_compress_bytes f114 b3_slice.b3_chunk_bytes f115 b3_slice.b3_tree_node f116 b3_slice.b3_tree_root f117 b3_slice.b3_slice_digest f118 acc_cid_gate.acc_cid_ok f119 fn_contract.dec_val f120 fn_prog.ins_at f121 fn_prog.count_calls f122 facts.far f123 facts.nothing f124 fn_proof.digits f125 fn_tokens.letter f126 fn_tokens.letters f127 fn_proof.register f128 fn_proof.named f129 fn_proof.side f130 fn_tokens.word_at f131 facts.just f132 cfg_verify.kept f133 cfg_verify.kept_n f134 cfg_verify.fixed f135 cfg_verify.wanted f136 cfg_verify.side f137 fn_contract.number f138 fn_contract.atom f139 words.put f140 cfg_verify.set f141 facts.step f142 facts.round f143 facts.rounds f144 fn_proof.variable f145 cfg_verify.no_flags f146 cfg_verify.end_path f147 cfg_verify.entry_n f148 fn_proof.fact f149 facts.most f150 facts.le f151 cfg_verify.arg_ok f152 cfg_verify.args_ok_n f153 cfg_verify.fail f154 cfg_verify.step_load f155 cfg_verify.step_up f156 cfg_verify.set_new f157 cfg_verify.renew f158 cfg_verify.renew_n f159 cfg_verify.lose_n f160 cfg_verify.step_pop f161 fn_proof.keep_one f162 cfg_verify.copy_one f163 cfg_verify.copy_n f164 cfg_verify.put_aside f165 facts.learn f166 cfg_verify.entry_param f167 fn_tokens.add f168 fn_prog.scan_step f169 fn_prog.scan_n f170 cfg_verify.new_slots_n f171 fn_contract.bad f172 fn_contract.read_range f173 fn_contract.define f174 fn_contract.add_atom f175 cfg_verify.add_number f176 fn_proof.keep_n f177 fn_proof.keep f178 cfg_verify.step_push f179 facts.shown f180 cfg_verify.fact_ok f181 cfg_verify.facts_ok_n f182 cfg_verify.step_select f183 cfg_verify.step_return f184 cfg_verify.step_down f185 cfg_verify.step_compare f186 cfg_verify.step_again f187 facts.suppose f188 cfg_verify.one_way f189 cfg_verify.step_branch f190 cfg_verify.suppose_one f191 cfg_verify.suppose_n f192 cfg_verify.step_enter f193 fn_proof.measure f194 fn_proof.read_line f195 fn_proof.read_next f196 fn_proof.read_n f197 fn_proof.read_proof f198 cfg_verify.entry_params_n f199 cfg_verify.begin f200 cfg_verify.step_call f201 fn_contract.take f202 fn_contract.read_end f203 fn_contract.read_more f204 fn_contract.read_more_n f205 fn_contract.read_expr f206 fn_contract.read_ensures f207 fn_contract.read_def_value f208 fn_contract.read_stack f209 fn_contract.read_mode f210 fn_contract.read_param f211 fn_contract.read_params_n f212 fn_contract.read_head f213 fn_contract.read_def_name f214 fn_contract.read_def f215 fn_contract.read_defs_n f216 fn_contract.read_tokens f217 cfg_verify.step_bits f218 cfg_verify.step_store f219 cfg_verify.add_cell f220 cfg_verify.step_add f221 cfg_verify.step_plain f222 cfg_verify.step_at f223 cfg_verify.take_up f224 cfg_verify.step f225 cfg_verify.steps f226 cfg_verify.verify_cfg f227 fn_verify.follow f228 fn_tokens.symbol f229 fn_tokens.read_one f230 fn_tokens.read_n f231 fn_contract.read_contract f232 elf.rd_u64 f233 fn_object.section_names_ok f234 fn_object.header_ok f235 fn_object.sec_ok f236 fn_object.first_secs_ok f237 fn_prog.has_rel f238 fn_object.last_secs_ok f239 fn_object.relocs_ok f240 fn_object.symbol_ok f241 fn_object.symbols_ok f242 fn_object.object_ok f243 fn_prog.op_of f244 fn_prog.lower_one f245 fn_prog.lower_n f246 fn_verify.verify_code f247 fn_verify.verify_parts f248 fn_verify.verify_sized f249 fn_verify.verify_object f250 fn_verify.verdict_of_two f251 fn_verify.verdict_of f252 fn_verify.answer"

abbrev b3_slice.b3_rd_u16 := elf.rd_u16
abbrev b3_slice.b3_zero32_byte := words.zero
abbrev b3_slice.b3_rd_u32 := elf.rd_u32

end OdeVerify
