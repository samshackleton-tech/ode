# Crucible 11 Automated Post-Mortem Archive (`crucible11-huff-x25519-zfd-c239`)

- **Date (UTC):** 2026-12-09 03:34 UTC
- **Run ID:** `crucible11-huff-x25519-zfd-c239` (pre-registration commit `21eb3a4fe214c19ba1fa06c168a71677e9fa2f74`)
- **Post-Mortem Pipeline:** `crucible.py postmortem` (4 parallel zero-history read-only tool-using sub-agents, `openai/gpt-6.2-sol`, `$2.6560` total)
- **Gate Verdict:** `POSTMORTEM_GATE_OK` (**53/53** required failure clusters and stragglers explicitly resolved; **0 open**)

## Sub-Agent Summary

| Sub-Agent | Scope | Cost | Top Actionable Findings & Landed Disposition |
| --- | --- | ---: | --- |
| `pm_step45_meta_speedup` | Steps 4–5 harness bugs, speedups, `other` buckets | `$0.6958` | All 7 slowest cells were `gpt-6.2-sol` API generation (86–94% of cell time); `exp_selfload` was faster on 13/18 matched pairs (264.7s vs 294.4s) but 0/18 vs 2/18 strict passes; strict native gate still accepted `"skipped"` (fixed in `431ae7cf`); all 6 `other` rounds mapped to 4 missing classifiers (`spec_fact_form`, `spec_name_scope`, `statement:`, fixed in `431ae7cf`); `crucible_postmortem.py` preferred clipped 600-char JSON previews over `.diag.txt` (fixed in `431ae7cf`). |
| `pm_step7_prover_compiler` | Step 7 prover, compiler, lowering | `$0.6388` | Confirmed zero verifier soundness or parity defects; isolated nested read-only loop `writes` frontier loss (`place_error_c130d978`, fixed in `62e3b10e` with dual-ISA causal tests); isolated 255-byte prefix + explicit byte 255 tail store (`arith_need_entail_463fc73e`, proposed in `paper/PROPOSALS/prefix-plus-tail-ensures.md`); confirmed `DEEP=8` depth refusals stem from inline XXH64 nesting rather than missing verifier support. |
| `pm_step8_docs_diagnostics` | Step 8 diagnostics & `docs/QUICKSTART.md` | `$0.6090` | Haiku R5 submitted pure prose that reached `pack` (fixed in `431ae7cf`: `no_candidate` gate before `pack`); return-bound hint blindly recommended widening `below N` (fixed in `62e3b10e`: tighten path/callee bound, never widen a fixed contract); added `lt or ge is expected` hint, `stack var` hint, `inline fn` `: type` hint, missing-contract `stack` inferred wording, and word-neutral Quickstart edits (`3,485` words, 5 pages, `62e3b10e`). |
| `pm_step9_language_design` | Step 9 passing-code workarounds & proposals | `$0.7124` | Both passing programs repeated full traversals (`x25519` 32 ladder + 16 inversion calls; `zstd_frame_decode` separate payload walk + checksum rebuild); proposed fixed-layout buffer pilot and optional checked return-projection bound (`paper/PROPOSALS/packed-return-projection-bound.md`); ranked outer `writes` inheritance across read-only inner loops #2 (landed in `62e3b10e`). |

## Landed Closure Commits & Proposals

- **Commit 241 (`431ae7cf`) + `run_suite.py` literal classifier sync:** Steps 4–5 harness, `no_candidate` prose gate, strict native-skip gate, exact 4-pattern `other` classifiers, and `crucible_postmortem.py` full-diagnostic clustering + `--c-abi` replay parity (5/5 causal fault kills).
- **Commit 242 (`62e3b10e`):** Steps 7–8 outer `writes` inheritance across read-only inner loops (`ode_hl.py`, dual-ISA verified on `x86_64` and `arm64`), fixed return-bound and `lt or ge` diagnostics (`ode_tool.py`), improved `hl_alloc`/`hl_inline`/`ode_unified` diagnostics, and word-neutral `docs/QUICKSTART.md` + `paper/quickstart.pdf` refresh (4/4 causal fault kills).
- **Proposals:** `paper/PROPOSALS/prefix-plus-tail-ensures.md` and `paper/PROPOSALS/packed-return-projection-bound.md`.

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:arith_need_entail_ec3721c9` | `arith_need_entail` | 3 (2) | `model_limit` | Two distinct model proof gaps merged by variable normalization: Huffman rank_table repeated count/prefix sums instead of |
| `cluster:spec_depth_limit_b4753884` | `spec_depth_limit` | 9 (1) | `model_limit` | Candidate opened nested XXH64 stripe/final definitions past DEEP=8 instead of factoring contracted lane/stripe/hash help |
| `cluster:output_token_limit_12148469` | `output_token_limit` | 5 (1) | `fixed` | `431ae7cf` — Truncation retry prompt updated to recommend small contracted `fn` helpers instead of `inline fn`/`unroll` expansion; Ha |
| `cluster:arith_need_entail_1d1263a8` | `arith_need_entail` | 2 (1) | `model_limit` | Candidate helper allowed `nw = 0` while needing `nw <= 0` on a path lacking a guard; source proof gap (reference verifie |
| `cluster:arith_need_entail_457ce54a` | `arith_need_entail` | 2 (1) | `model_limit` | Candidate x25519 51-bit limb arithmetic lacked intermediate carry/bound decomposition; passing Astra arm64 and reference |
| `cluster:arith_need_entail_463fc73e` | `arith_need_entail` | 2 (1) | `proposal` | `paper/PROPOSALS/prefix-plus-tail-ensures.md` — Loop certified [0,255) prefix with explicit byte 255 store after loop; proposed prefix-plus-bounded-tail check in symEns |
| `cluster:arith_need_entail_5bc0dff8` | `arith_need_entail` | 2 (1) | `proposal` | `paper/PROPOSALS/packed-return-projection-bound.md` — Helper returned packed scalar giving only coarse n < 512 bound against entry below 258; fixed misleading widen-contract  |
| `cluster:arith_need_entail_99310c28` | `arith_need_entail` | 2 (1) | `model_limit` | Candidate helper missing 0/1 flag bound in loop maintains; source invariant omission. |
| `cluster:compile_or_parse_error_8c44ff5d` | `compile_or_parse_error` | 2 (1) | `fixed` | `62e3b10e` — Candidate listed `rsz` in grouped `stack(...)` without declaring it; improved hl_alloc diagnostic to point to `stack var |
| `cluster:place_error_c130d978` | `place_error` | 2 (1) | `fixed` | `62e3b10e` — Outer `writes out[.. expr]` frontier lost across read-only inner counting loop; fixed `ode_hl.py:_carry_unmodified_write |
| `cluster:arith_need_compare_1cfaf3b6` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate accumulated 550 linear facts without decomposing helper contract; comparison facts lost across monolithic cont |
| `cluster:arith_need_compare_9ec94291` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate wrapped `blks_pack` and length projection in one helper, losing block-kind relation to zero; returning `blks_p |
| `cluster:arith_need_compare_b81494f9` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate proved a local `rankbyte` wrapper instead of `zhl_rs_lo`/`zhl_rs_hi` directly; direct helper contracts dischar |
| `cluster:arith_need_compare_fe817816` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate omitted loop/branch comparison guard needed by spec; source proof omission. |
| `cluster:arith_need_entail_0b34de01` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate `while p + 3 <= n` lacked `p <= n` bound preventing exact `+ 3` overflow check; source loop invariant omission |
| `cluster:arith_need_entail_104b111d` | `arith_need_entail` | 1 (1) | `fixed` | `431ae7cf` — Truncated 600-char JSON preview clipped the goal; fixed `crucible_postmortem.py` to prefer full saved `.rN.diag.txt` for |
| `cluster:arith_need_entail_1ba57be0` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate missing input-length bound `tp + v0 + 1 >= sn` on early-return path; source proof omission. |
| `cluster:arith_need_entail_93060ad9` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate x25519 mod-p reduction omitted intermediate `19 * carry` range fact; passing Astra arm64 and reference verify  |
| `cluster:arith_need_entail_a1715659` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate x25519 ladder step omitted carry-reduction invariant for `+ 19` term; source proof gap. |
| `cluster:arith_need_entail_c02c91b8` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate shifted/indexed without proving bound `>= 16` on 0..31 local; source invariant omission. |
| `cluster:arith_need_entail_c4bc533b` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate buffer read lacked `sn >= off + 3` guard before access; source bounds check omission. |
| `cluster:arith_need_entail_ffc22083` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate returned non-zero count on empty-input branch; source bug. |
| `cluster:compile_or_parse_error_21ab3fe6` | `compile_or_parse_error` | 1 (1) | `fixed` | `431ae7cf` — Haiku expanded `fe_mul` past 8,192 inline statements; updated truncation advice and QUICKSTART to direct repeated branch |
| `cluster:compile_or_parse_error_2ba79367` | `compile_or_parse_error` | 1 (1) | `fixed` | `62e3b10e` — Candidate called `pl_byte` inside eager `select`; added explicit no-calls-inside-select rule to QUICKSTART (compiler dia |
| `cluster:compile_or_parse_error_96de8d7c` | `compile_or_parse_error` | 1 (1) | `fixed` | `62e3b10e` — Candidate omitted postcondition on helper `fn wfull`; updated missing-contract message in `ode_unified.py` to stop imply |
| `cluster:compile_or_parse_error_bddc9e08` | `compile_or_parse_error` | 1 (1) | `fixed` | `62e3b10e` — Candidate wrote `inline fn` parameter missing `: type` `w`; improved `hl_inline.py` error to show `w: u64` directly and  |
| `cluster:compile_or_parse_error_c659c979` | `compile_or_parse_error` | 1 (1) | `fixed` | `431ae7cf` — Haiku emitted pure Markdown prose declining to submit code; fixed `run_suite.py` to reject prose replies before `pack` a |
| `cluster:concrete_counterexample_a4492c5e` | `concrete_counterexample` | 1 (1) | `model_limit` | Candidate `shl_pk` falsely promised `x * 2048` for all `k` (returns `x` at `k = 0`) and `zfill` wrote without writable c |
| `cluster:concrete_counterexample_bb4dadc0` | `concrete_counterexample` | 1 (1) | `model_limit` | Candidate x25519 `bit_at` read raw bytes without RFC 7748 clamping at bit 254; genuine bug caught by concrete counterexa |
| `cluster:place_error_bb6cc26e` | `place_error` | 1 (1) | `model_limit` | Candidate `zero_fill` loop omitted `writes out[.. i] = ...` invariant altogether; source omission. |
| `cluster:reg_alloc_no_free_reg_562eabfc` | `reg_alloc_no_free_reg` | 1 (1) | `model_limit` | Real call-live register pressure across 4 byte lookups on x86_64; compiler already tested and suggested exact `stack(x86 |
| `cluster:spec_depth_limit_0f350515` | `spec_depth_limit` | 1 (1) | `fixed` | `431ae7cf` — Clipped JSON preview split depth cluster into `refused: definitions opened one`; fixed `crucible_postmortem.py` to read  |
| `cluster:spec_depth_limit_b80f37a6` | `spec_depth_limit` | 1 (1) | `fixed` | `431ae7cf` — Clipped JSON preview split depth cluster into `refused: de`; fixed `crucible_postmortem.py` to read full `.diag.txt` (un |
| `cluster:arith_need_entail_dcd6530b` | `arith_need_entail` | 6 (0) | `model_limit` | Intermediate round overflow bound `18*v0 <= 2^64-1` in x25519 limb reduction; model resolved in later round on passing a |
| `cluster:arith_need_entail_aff55f56` | `arith_need_entail` | 5 (0) | `model_limit` | Intermediate round arithmetic equality gap in x25519/Huffman helper; source invariant omission. |
| `cluster:arith_need_compare_7e2c95cc` | `arith_need_compare` | 3 (0) | `model_limit` | Intermediate round missing comparison fact in 88-inequality context; source branch guard omission. |
| `cluster:arith_need_entail_043465df` | `arith_need_entail` | 3 (0) | `model_limit` | Intermediate round missing `sn >= 8` header-size guard before 8-byte read; source bounds omission. |
| `cluster:arith_need_entail_d7adf2bb` | `arith_need_entail` | 3 (0) | `model_limit` | Intermediate round missing `2*v0 + v1 <= 2^64-1` bound before exact addition; source invariant omission. |
| `cluster:other_4aaa96c7` | `other` | 3 (0) | `fixed` | `431ae7cf` — Candidate used inequality on `spec.def` call in `join maintains`; added exact `spec_fact_form` classifier in `run_suite. |
| `cluster:arith_need_compare_b7c5a723` | `arith_need_compare` | 2 (0) | `model_limit` | Intermediate round missing comparison guard in 89-inequality context; source invariant omission. |
| `cluster:arith_need_entail_a81a8653` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate round missing `v0 >= v1` subtraction guard; source invariant omission. |
| `cluster:place_error_84632a61` | `place_error` | 2 (0) | `model_limit` | Intermediate round loop omitted `writes` invariant on `out`; source omission. |
| `cluster:place_error_c578f4af` | `place_error` | 2 (0) | `fixed` | `62e3b10e` — Intermediate round nested loop lost `writes` frontier on `dst`; fixed outer `writes` inheritance across read-only inner  |
| `cluster:place_error_c7e88c1b` | `place_error` | 2 (0) | `model_limit` | Intermediate round loop omitted `writes` invariant on `dst`; source omission. |
| `cluster:reg_alloc_no_free_reg_848be748` | `reg_alloc_no_free_reg` | 2 (0) | `model_limit` | Intermediate round exceeded 10 call-preserved arm64 scalar regs; compiler tested and suggested explicit `stack(arm64)` p |
| `cluster:other_7cb813c5` | `other` | 1 (0) | `fixed` | `431ae7cf` — Candidate declared variable-length writable `dst: n bytes`; classified `statement:` rejections under `compile_or_parse_e |
| `cluster:other_92733612` | `other` | 1 (0) | `fixed` | `431ae7cf` — Candidate wrote `maintains true`; classified `a fact that is no comparison` under `spec_fact_form` in `run_suite.py`. |
| `cluster:other_a51888a0` | `other` | 1 (0) | `fixed` | `431ae7cf` — Candidate referenced out-of-scope parameter `scalar` in spec; classified `stands for nothing here` under `spec_name_scop |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | 545.6s API generation (86% of cell wall time) across 5 full-history rounds (`prompt` grew to 65k tokens); evaluate `hist |
| `straggler:x25519__gpt-6.2-sol__x86_64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | 553.3s API generation (92% of cell wall time) across 5 full-history rounds; evaluate `history_mode: latest` in next pres |
| `straggler:zstd_huffman_literals__gpt-6.2-sol__arm64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | 496.3s API generation (91% of cell wall time) on Sol across 5 rounds; evaluate compact repair history + balanced wave la |
| `straggler:zstd_huffman_literals__gpt-6.2-sol__arm64__exp_selfload` | `meta_speedup` | 5 (0) | `deferred` | 489.5s API generation (91% of cell wall time) on Sol across 5 rounds + 2 LOAD turns; evaluate single batched LOAD + comp |
| `straggler:zstd_huffman_literals__gpt-6.2-sol__x86_64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | 497.2s API generation (94% of cell wall time) on Sol R1-R5 (R1 alone 159s API / 0.19s pack); evaluate compact history +  |
