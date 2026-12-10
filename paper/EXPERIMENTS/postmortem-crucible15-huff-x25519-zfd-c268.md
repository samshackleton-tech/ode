# Crucible 15 Automated Post-Mortem Archive (`crucible15-huff-x25519-zfd-c268`)

- **Date (UTC):** 2026-12-10 06:22 UTC
- **Run ID:** `crucible15-huff-x25519-zfd-c268` (pre-registration Commit 269 `a575de945d147dd0756865a7f974cac6f2cc1048`)
- **Baseline:** `paper/EXPERIMENTS/results-crucible14-huff-x25519-zfd-c264.json` (`2/36`, `$25.92`, `179` rounds)
- **Post-Mortem Pipeline:** `crucible.py postmortem --baseline ...` (4 parallel zero-history read-only tool-using sub-agents, `openai/gpt-6.2-sol`, `$2.4733` total, `346` tool calls, `0` tool errors)
- **Outer-Loop Sub-Agent Telemetry:**
  - `pm_step45_meta_speedup`: 14 turns, 79 calls (0 errs), 100.2 s API, `$0.6339`
  - `pm_step7_prover_compiler`: 14 turns, 96 calls (0 errs), 112.2 s API, `$0.5260`
  - `pm_step8_docs_diagnostics`: 14 turns, 79 calls (0 errs), 106.2 s API, `$0.5654`
  - `pm_step9_language_design`: 14 turns, 92 calls (0 errs), 113.6 s API, `$0.7480`
- **Gate Verdict:** `POSTMORTEM_GATE_OK` (**45/45** required failure clusters, stragglers, and category surges resolved: `20` fixed, `22` model_limit, `3` deferred, **0 open**)

## Landed Closure Commit

- **Commit 270 (`2f29c0deb3a8db88de80531afc94e2049bee8a90`):** Steps 4–9 compiler, diagnostic, docs, and harness closure with zero verifier growth (`Core.lean = +0`, `Sound*.lean = +0`, `verify2-rs = +0`):
  - `lang/ode_unified.py`: tracked `inline fn` `var`-param and `ExprStmt` mutations in `_infer_fn_ret_below` (ending false `below 2` injection onto `x25519` `inverse`; live dual-ISA replay turns both saved Round-3 `arm64` and `x86_64` failures into dual-verified `shown`); recorded `inferred_ret_below`, reported missing `returns <spec_expr>` across all scalar `-> u64/u32/u8` helpers, demangled early HL errors, and diagnosed fused `use<alias> =`.
  - `lang/ode_hl.py`, `lang/hl_inline.py`, `lang/hl_ast.py`: reported unknown callees (with unique suffix hint) ahead of the ABI arg-count limit, stored readable `writes` clauses on loop metadata, listed formal parameter names on inline arity mismatches, and added diagnostics for fused `stepN` and bare boolean literals in conditions.
  - `lang/ode_tool.py` & `lang/ode_audit.py`: required operand-level variable matching in `_matching_spec_comparisons` (labeled heuristic text match), formatted `writes` clauses and nested-loop notes on loop-header `need below` obligations without blaming `maintains` on `writes`-only loops, distinguished inferred vs explicit `below N`, and led `ode pack` failures with search-budget notes before the open obligation (`not a counterexample`).
  - `docs/QUICKSTART.md` (`3,497/3,500` words), `paper/quickstart.{typ,pdf}` (5 pages), `paper/ode.typ`, `paper/ODE.pdf` (21 pages), `paper/facts.json`: refreshed docs, PDFs, and pinned `lang/ode_audit.py` digest.
  - `paper/EXPERIMENTS/{run_suite,crucible,crucible_postmortem}.py`: classified `a byte of what is no run of bytes` under `spec_operand_kind` (`0` `other` on Crucible 15), routed malformed `writes` clauses to `compile_or_parse_error`, instructed models never to withhold `.ode` code in prose, broadened reasoning-share step-down (`>= 0.85`), raised `gpt-6.2-sol` LPT weight to `55`, tracked cumulative retry `api_s`, scoped clustering to primary diagnostics without `NOTE:`/`hint:` lines, flagged native timing outliers, and reported `rounds=` instead of `wall=0.0s` in `prereg` markdown.
  - `lang/test_prover_effort.py`: updated stale `REFUSED` fixture after fixed byte-read support to use a permanent trace-policy refusal.
  - Verified: `127/127` build-host tests (`ODE_PROOF_CACHE=0`, `11/11` `paper/test_paper.py`), dual-ISA live C15 `x25519` R3 replays (`odeverify` + `verify2` `shown`), and `7/7` isolated clean-`/tmp` causal fault kills (`PRISTINE_AGAIN: GREEN`).

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:arith_need_entail_4946cef3` | `arith_need_entail` | 5 (2) | `model_limit` | Haiku and early-round Astra zstd_frame_decode emitted a 4-byte magic check whose early-return branch did not settle the  |
| `cluster:arith_need_entail_920aa9cf` | `arith_need_entail` | 3 (2) | `fixed` | `2f29c0deb3a8db88de80531afc94e2049bee8a90` — Fixed two misleading diagnostics in lang/ode_tool.py and lang/ode_hl.py: operand-level `_matching_spec_comparisons` stop |
| `cluster:place_error_7dabea84` | `place_error` | 2 (2) | `model_limit` | Haiku R5 on x25519 x86-64 and zstd_huffman_literals arm64 indexed a scalar/computed pointer not rooted in the frame or a |
| `cluster:no_candidate_1bb6891c` | `no_candidate` | 7 (1) | `fixed` | `2f29c0deb3a8db88de80531afc94e2049bee8a90` — All 7 rounds were claude-haiku-5.5 withholding `.ode` code in prose to ask for manual verification. Updated SYSTEM_PROMP |
| `cluster:arith_need_entail_99310c28` | `arith_need_entail` | 4 (1) | `fixed` | `2f29c0deb3a8db88de80531afc94e2049bee8a90` — Root cause was _infer_fn_ret_below in lang/ode_unified.py ignoring inline fn var-param and ExprStmt mutations, injecting |
| `cluster:place_error_84632a61` | `place_error` | 4 (1) | `model_limit` | Haiku candidates returned from an `ensures` function without proving every byte of output buffer `a0` was written on all |
| `cluster:arith_need_entail_21b80418` | `arith_need_entail` | 3 (1) | `fixed` | `2f29c0deb3a8db88de80531afc94e2049bee8a90` — Fixed loop-header `need below` reporting and operand-level spec comparison matching in lang/ode_tool.py so `sn >= 8` quo |
| `cluster:arith_need_compare_c5159bf1` | `arith_need_compare` | 2 (1) | `deferred` | Step 7 identified a bounded case-split fallback for `need compare` when linear arithmetic cannot prove a single ordering |
| `cluster:arith_need_entail_781eb5bd` | `arith_need_entail` | 2 (1) | `fixed` | `2f29c0deb3a8db88de80531afc94e2049bee8a90` — Fixed `ode pack` diagnostic ordering in lang/ode_tool.py and lang/ode_audit.py to lead with the search-budget note befor |
| `cluster:arith_need_entail_9c34b9f4` | `arith_need_entail` | 2 (1) | `model_limit` | Haiku arm64 zstd_huffman_literals omitted the loop upper-bound invariant relating counter `v0` to `nt`, leaving `v0 + 1  |
| `cluster:arith_need_compare_082f3b6c` | `arith_need_compare` | 1 (1) | `fixed` | `2f29c0deb3a8db88de80531afc94e2049bee8a90` — Stripped `NOTE:` search-summary lines from cluster signatures in crucible_postmortem.py and tightened early-return `need |
| `cluster:arith_need_compare_09e01eb9` | `arith_need_compare` | 1 (1) | `model_limit` | Haiku x86-64 x25519 R5 omitted intermediate field-reduction invariants needed to decide the specification's carry compar |
| `cluster:arith_need_compare_1a94b720` | `arith_need_compare` | 1 (1) | `fixed` | `2f29c0deb3a8db88de80531afc94e2049bee8a90` — Scoped diagnostic clustering and classification to the primary failure block via `extract_primary_diagnostic` in run_sui |
| `cluster:arith_need_compare_37f09471` | `arith_need_compare` | 1 (1) | `model_limit` | Sol arm64 zstd_huffman_literals R5 left 293 context facts in a monolithic decoder without establishing the spec's branch |
| `cluster:arith_need_compare_4caa6e3c` | `arith_need_compare` | 1 (1) | `model_limit` | Astra x86-64 prompt zstd_frame_decode R5 omitted a header-size guard matching the spec's comparison order; Astra selfloa |
| `cluster:arith_need_compare_6b84f318` | `arith_need_compare` | 1 (1) | `fixed` | `2f29c0deb3a8db88de80531afc94e2049bee8a90` — Stripped `NOTE:` lines from cluster signatures in crucible_postmortem.py and kept single concise split guidance in lang/ |
| `cluster:arith_need_compare_7076d5c6` | `arith_need_compare` | 1 (1) | `model_limit` | Sol x86-64 selfload x25519 R5 omitted a bit/carry bound needed to decide `v0 == 1` vs `<` or `>` in field reduction; Ast |
| `cluster:arith_need_compare_ac094707` | `arith_need_compare` | 1 (1) | `fixed` | `2f29c0deb3a8db88de80531afc94e2049bee8a90` — Stripped `NOTE:` search-summary lines from cluster signatures in crucible_postmortem.py and improved loop-header/budget  |
| `cluster:arith_need_compare_ff73824f` | `arith_need_compare` | 1 (1) | `fixed` | `2f29c0deb3a8db88de80531afc94e2049bee8a90` — Reordered `ode pack` CLI failure output in lang/ode_tool.py and lang/ode_audit.py so search-budget-exceeded notes appear |
| `cluster:arith_need_entail_1b512014` | `arith_need_entail` | 1 (1) | `model_limit` | Astra x86-64 prompt zstd_huffman_literals R5 omitted an index upper bound on a stack buffer read, leaving `rsp + v0` poi |
| `cluster:arith_need_entail_1d1263a8` | `arith_need_entail` | 1 (1) | `fixed` | `2f29c0deb3a8db88de80531afc94e2049bee8a90` — Fixed operand-level spec comparison matching and writes-only loop header reporting in lang/ode_tool.py; underlying zstd_ |
| `cluster:arith_need_entail_2278aa4f` | `arith_need_entail` | 1 (1) | `fixed` | `2f29c0deb3a8db88de80531afc94e2049bee8a90` — Fixed operand-level spec comparison matching and nested-loop/writes-only loop-header reporting in lang/ode_tool.py; unde |
| `cluster:arith_need_entail_9f7f6e5b` | `arith_need_entail` | 1 (1) | `model_limit` | Sol x86-64 prompt x25519 R5 omitted the shift-index upper bound (`v0 + 1 >= lim`) in its scalar-bit extraction loop. |
| `cluster:arith_need_entail_a504b6bb` | `arith_need_entail` | 1 (1) | `model_limit` | Haiku arm64 prompt zstd_frame_decode R5 added 4 to a 64-bit length/offset without proving `v0 <= 2^64 - 4` against 64-bi |
| `cluster:arith_need_entail_c43387fe` | `arith_need_entail` | 1 (1) | `model_limit` | Haiku x86-64 selfload zstd_frame_decode R5 added two 64-bit offsets without proving `v0 + v1 <= 2^64 - 1` against overfl |
| `cluster:calling_syntax_error_5af3b2c9` | `calling_syntax_error` | 1 (1) | `fixed` | `2f29c0deb3a8db88de80531afc94e2049bee8a90` — Misclassified malformed `writes` clause syntax error under `calling_syntax_error`. Fixed classify_failure in paper/EXPER |
| `cluster:compile_or_parse_error_c24e1583` | `compile_or_parse_error` | 1 (1) | `fixed` | `2f29c0deb3a8db88de80531afc94e2049bee8a90` — Updated `extract_spec` in lang/ode_unified.py to aggregate missing postconditions across all functions and tell scalar ` |
| `cluster:other_d8a77cb4` | `other` | 1 (1) | `fixed` | `2f29c0deb3a8db88de80531afc94e2049bee8a90` — Sole `other` round in Crucible 15 (`a byte of what is no run of bytes` on scalar passed to byte index). Classified under |
| `cluster:arith_need_entail_93060ad9` | `arith_need_entail` | 4 (0) | `model_limit` | Sol x25519 early rounds lacked the limb-carry equivalence (`v0 + v1 >= v2 + 19*v3`) in field reduction; Astra solved the |
| `cluster:output_token_limit_625e8a61` | `output_token_limit` | 4 (0) | `fixed` | `2f29c0deb3a8db88de80531afc94e2049bee8a90` — All 4 rounds were Haiku R1 exhausting 32,768 completion tokens on reasoning (one at 31,589/32,768 missed the 64-token ma |
| `cluster:arith_need_entail_aff55f56` | `arith_need_entail` | 3 (0) | `model_limit` | Intermediate Astra/Sol x25519 rounds missed a limb-sum lower bound (`v0 + v1 >= v2 + v3`) during carry propagation; Astr |
| `cluster:arith_need_entail_ec3721c9` | `arith_need_entail` | 3 (0) | `model_limit` | Intermediate Sol x25519 rounds omitted a byte-ordering guard (`v0 >= v1`) before subtracting two byte values. |
| `cluster:arith_need_entail_043465df` | `arith_need_entail` | 2 (0) | `model_limit` | Astra x86-64 selfload zstd_frame_decode omitted `sn >= 8` on rounds 2 and 4 before trailing checksum read, then fixed th |
| `cluster:arith_need_entail_263292ff` | `arith_need_entail` | 2 (0) | `model_limit` | Astra x86-64 x25519 round 2 omitted shift-count bound (`v0 + 1 >= n`) and self-corrected to strict PASS on both x86-64 a |
| `cluster:arith_need_entail_853f8da2` | `arith_need_entail` | 2 (0) | `model_limit` | Sol zstd_frame_decode rounds 1 and 4 omitted a non-zero header-length invariant (`v0 <= 0`) before branching on frame fi |
| `cluster:arith_need_entail_904092e6` | `arith_need_entail` | 2 (0) | `model_limit` | Astra arm64 x25519 early rounds omitted shift-count bound (`v0 + 1 >= n`); selfload arm self-corrected to strict PASS on |
| `cluster:arith_need_entail_a81a8653` | `arith_need_entail` | 2 (0) | `model_limit` | Astra x86-64 x25519 round 1 omitted an initial limb-comparison bound (`v0 >= v1`) and self-corrected to strict PASS on b |
| `cluster:compile_or_parse_error_18cddf68` | `compile_or_parse_error` | 2 (0) | `fixed` | `2f29c0deb3a8db88de80531afc94e2049bee8a90` — Two Sol R3 rounds emitted fused `usexxh_lib = ...` without a space after `use`. Added a specific fused-`use` syntax diag |
| `cluster:place_error_0e2f73d3` | `place_error` | 2 (0) | `model_limit` | Haiku arm64 zstd_frame_decode round 2 attempted to store into a read-only input buffer parameter; verifier soundly refus |
| `cluster:spec_fact_form_7cc5733f` | `spec_fact_form` | 2 (0) | `model_limit` | Sol x25519 round 1 wrote an inline list expression directly in a callee `ensures` instead of calling a named list-produc |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_prompt` | `meta_speedup` | 5 (0) | `fixed` | `2f29c0deb3a8db88de80531afc94e2049bee8a90` — Cell took 698.9s (512.7s provider API + 186.1s prover search). Increased LPT weight for `gpt-6.2-sol` to 55 in run_suite |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_selfload` | `meta_speedup` | 5 (0) | `fixed` | `2f29c0deb3a8db88de80531afc94e2049bee8a90` — Cell took 634.8s (450.5s provider API + 184.2s prover search). Increased LPT scheduling weight for `gpt-6.2-sol` to 55 i |
| `surge:arith_need_compare` | `arith_need_compare` | 37 (0) | `deferred` | Jumped 25 -> 37 (+12) largely because eliminating `spec_depth_limit` (8 -> 0), `spec_need_open` (7 -> 2), and `place_err |
| `surge:arith_need_entail` | `arith_need_entail` | 66 (0) | `deferred` | Jumped 58 -> 66 (+8) as earlier compile/depth/place blockers cleared (lifting strict passes 2 -> 5); 4 x25519 rounds fix |
| `surge:no_candidate` | `no_candidate` | 7 (0) | `fixed` | `2f29c0deb3a8db88de80531afc94e2049bee8a90` — Jumped 1 -> 7 (+6), all from claude-haiku-5.5 withholding `.ode` code in prose while asking for manual runs. Updated SYS |

### Automated Smell Hits
- `call_buf_not_words`: 6 files
- `framerun_join_or_multibyte`: 3 files
