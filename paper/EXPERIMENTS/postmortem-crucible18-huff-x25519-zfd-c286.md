# Crucible 18 Automated Post-Mortem Archive (`crucible18-huff-x25519-zfd-c286`)

- **Date (UTC):** 2026-12-10 14:40 UTC
- **Run ID:** `crucible18-huff-x25519-zfd-c286` (pre-registration Commit 287 `a67ecc7f1e2fe0e779f54a415b4dcf324a12f994`)
- **Baseline:** `paper/EXPERIMENTS/results-crucible17-huff-x25519-zfd-c278.json` (`7/36`, `$24.61`, `170` rounds, `20.7 min`)
- **Post-Mortem Pipeline:** `crucible.py postmortem --no-repro` (4 zero-history read-only tool-using sub-agents, `openai/gpt-6.2-sol`, `$2.7568` total, `332` tool calls, `0` tool errors)
- **Outer-Loop Sub-Agent Telemetry:**
  - `pm_step45_meta_speedup`: 14 turns, 70 calls (0 errs), 139.6 s API, `$0.6891`
  - `pm_step7_prover_compiler`: 14 turns, 113 calls (0 errs), 190.8 s API, `$0.6607`
  - `pm_step8_docs_diagnostics`: 14 turns, 63 calls (0 errs), 116.9 s API, `$0.5466`
  - `pm_step9_language_design`: 14 turns, 86 calls (0 errs), 201.2 s API, `$0.8604`
- **Gate Verdict:** `POSTMORTEM_GATE_OK` (**52/52** required failure clusters, stragglers, and category surges resolved: `12` fixed, `12` deferred, `28` model_limit, **0 open**)

## Landed Closure Commit

- **Commit 288 (`93277d339be83163d687de146fb0b376760e6234`):** Steps 4–9 compiler, diagnostic, Quickstart, and harness closure with zero verifier growth (`Core.lean = +0`, `Sound*.lean = +0`, `verify2-rs = +0`):
  - `lang/ode_hl.py`: kept loop-invariant named registers in inner loop `place` headers even when an inherited `fact R == ...` line exists (fixes outer `writes` cursor preservation across read-only inner loops; flips frozen C18 Sol `make_ranks` to `shown` under both verifiers; dual-ISA regression `test_10` in `proof-core/test_framed_output_loops.py`).
  - `lang/ode_tool.py`, `lang/ode_audit.py`, `lang/hl_ast.py`, `lang/hl_inline.py`: removed stale read-only-loop clearing warning (while still flagging later loops writing a different output run), gated `_local_wrapper_def_hint` on `need entail`/`need below`, printed named obligations before search-budget notes, refined `need compare` against `0` when already `>= 0`, extended `_matching_spec_comparisons` to multi-variable linear goals, added `prev`/`now` cursor-equality context, `a byte of what is no run of bytes`, `word` vs number shift note, offending-token/fused-`if` parser hint, and `inline fn` `var`-param binding hint.
  - `paper/EXPERIMENTS/run_suite.py`, `paper/EXPERIMENTS/crucible_postmortem.py`: extended heavy-reasoning effort step-down to `output_token_limit_partial`, recorded `submitted_utc` on every cell, and matched `exp_selfload`/`exp_prompt` twins by full model ID with separate `wall_s`.
  - `docs/QUICKSTART.md` (`3,481/3,500` words), `paper/quickstart.{typ,pdf}` (`5` pages), `paper/facts.json`, `paper/ode.typ`, `paper/ODE.pdf` (`21` pages): added straight-line `join` output-store guidance and refreshed the pinned `lang/ode_audit.py` BLAKE3 digest.
  - Verified: `121/121` build-host tests (`ODE_PROOF_CACHE=0`, both `odeverify` and `ode-verify2`, `11/11` `paper/test_paper.py`) and `3/3` isolated clean-`/tmp` causal mutation kills (`PRISTINE_AGAIN: GREEN`).

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:arith_need_entail_4946cef3` | `arith_need_entail` | 4 (1) | `model_limit` | Candidate header-size word-bound inequality (`byte + 256*byte + ... >= ...`) in zstd_frame_decode; all 4 Astra zstd_fram |
| `cluster:compile_or_parse_error_a9ce1ea4` | `compile_or_parse_error` | 4 (1) | `model_limit` | Haiku omitted `= f(args)` after `writes out[.. i]`; parser diagnostic already states the exact required syntax `writes o |
| `cluster:arith_need_entail_c1ca8cc1` | `arith_need_entail` | 3 (1) | `fixed` | `93277d33` — Gated `_local_wrapper_def_hint` in `lang/ode_tool.py` (`93277d33`) so other earlier helper calls (`read_lane`) no lo |
| `cluster:arith_need_entail_1d1263a8` | `arith_need_entail` | 2 (1) | `deferred` | Huffman `nw <= 0` wall in `sorted_table`/`make_symbols` (`Core.lean:filled` calls `numberV` instead of `specGoal` on `.t |
| `cluster:no_candidate_1bb6891c` | `no_candidate` | 2 (1) | `model_limit` | Haiku emitted prose-only reply without an `.ode` code block on x25519 arm64 R2/R5; harness correctly recorded `no_candid |
| `cluster:place_error_b8872801` | `place_error` | 2 (1) | `fixed` | `93277d33` — Removed stale read-only-loop clearing warning from `lang/ode_tool.py` (`93277d33`) and noted straight-line `join` drop i |
| `cluster:place_error_c7e88c1b` | `place_error` | 2 (1) | `fixed` | `93277d33` — Removed stale read-only-loop clearing warning in `lang/ode_tool.py` (`93277d33`) and documented that explicit byte store |
| `cluster:arith_need_compare_2659ad99` | `arith_need_compare` | 1 (1) | `fixed` | `93277d33` — Refined `need compare` wording in `lang/ode_tool.py` (`93277d33`) for non-negative goals (`>= 0`) and extended `_matchin |
| `cluster:arith_need_compare_29773d14` | `arith_need_compare` | 1 (1) | `model_limit` | Single final-round open spec comparison across 217 linear facts; all 4 Astra zstd_frame_decode and x25519 cells and both |
| `cluster:arith_need_compare_2f69c0b4` | `arith_need_compare` | 1 (1) | `model_limit` | Single final-round open spec comparison across 258 linear facts; both reference solutions pass. |
| `cluster:arith_need_compare_3ddd2dfc` | `arith_need_compare` | 1 (1) | `model_limit` | Single final-round X25519 Sol open spec comparison across 267 facts; all 4 Astra X25519 cells and both references pass. |
| `cluster:arith_need_compare_a7c85006` | `arith_need_compare` | 1 (1) | `deferred` | Single final-round Huffman open spec comparison across 192 linear facts; tracked under C13-C18 corpus audit. |
| `cluster:arith_need_compare_bf09c4e8` | `arith_need_compare` | 1 (1) | `deferred` | Single final-round Huffman open spec comparison across 187 linear facts; tracked under C13-C18 corpus audit. |
| `cluster:arith_need_compare_c7c2209e` | `arith_need_compare` | 1 (1) | `model_limit` | Single final-round Frame Sol open spec comparison across 128 linear facts; all 4 Astra Frame cells pass. |
| `cluster:arith_need_entail_0f36a604` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate emitted inconsistent branch bounds yielding impossible `-1 >= 0` obligation. |
| `cluster:arith_need_entail_4ba6c9e6` | `arith_need_entail` | 1 (1) | `model_limit` | Single final-round X25519 Sol carry-reduction linear equality (`x4 + v0 >= x0 + 19*c`); all 4 Astra X25519 cells pass. |
| `cluster:arith_need_entail_67395314` | `arith_need_entail` | 1 (1) | `deferred` | Huffman `4*v0 (1..12) <= 0` loop-bound obligation; tracked with `Core.lean:filled` `.tail -> specGoal` investigation. |
| `cluster:arith_need_entail_920aa9cf` | `arith_need_entail` | 1 (1) | `deferred` | Huffman `r8(nw) <= 0` wall in `sorted_table`/`make_symbols` (`Core.lean:filled` `.tail` -> `numberV` instead of `specGoa |
| `cluster:arith_need_entail_bb57342f` | `arith_need_entail` | 1 (1) | `fixed` | `93277d33` — Reordered `cmd_pack` in `lang/ode_tool.py` (`93277d33`) so the named failing obligation always prints before the search- |
| `cluster:arith_need_entail_c43387fe` | `arith_need_entail` | 1 (1) | `model_limit` | Single final-round X25519 Haiku candidate omitted 64-bit u64 overflow bound (`v0 + v1 <= 2^64 - 1`). |
| `cluster:arith_need_entail_cf0f837d` | `arith_need_entail` | 1 (1) | `deferred` | Single final-round Huffman Astra linear scaling bound (`2048*v0 + 2048 >= v1`); tracked in C13-C18 corpus audit. |
| `cluster:arith_need_entail_faccdbc8` | `arith_need_entail` | 1 (1) | `model_limit` | Single final-round Frame Sol ARM64 missing `n >= off + 8` guard before 8-byte read; all 4 Astra Frame cells pass. |
| `cluster:compile_or_parse_error_75037997` | `compile_or_parse_error` | 1 (1) | `model_limit` | Candidate wrote slice expression instead of whole-list `def` name after `=` in `writes`; parser error states exact fix. |
| `cluster:compile_or_parse_error_7e0bb09d` | `compile_or_parse_error` | 1 (1) | `model_limit` | Candidate called `rd_u32` inside short-circuit `&&`; compiler error directs explicit `if` to preserve short-circuit guar |
| `cluster:compile_or_parse_error_a86aff48` | `compile_or_parse_error` | 1 (1) | `fixed` | `93277d33` — Clarified spec `word` vs number shift rule and runtime constant shift-count requirement in `lang/ode_tool.py` (`93277d33 |
| `cluster:compile_or_parse_error_abdad466` | `compile_or_parse_error` | 1 (1) | `model_limit` | Candidate wrote `var t1: 1 bytes` instead of `buf t1[1]`; compiler diagnostic already gives exact syntax. |
| `cluster:place_error_b5c897f8` | `place_error` | 1 (1) | `fixed` | `93277d33` — Fixed `lang/ode_hl.py` (`93277d33`) so inner read-only loops `keep` outer invariant cursor registers even when `fact r = |
| `cluster:reg_alloc_no_free_reg_594929c4` | `reg_alloc_no_free_reg` | 1 (1) | `model_limit` | Single final-round Frame Haiku x86-64 exceeded 9 eligible registers without declaring `stack(x86_64)` locals; zero silen |
| `cluster:place_error_84632a61` | `place_error` | 7 (0) | `fixed` | `93277d33` — Fixed `lang/ode_tool.py` (`93277d33`) to remove stale read-only-loop clearing warning on `a byte of the run is not known |
| `cluster:arith_need_entail_ec3721c9` | `arith_need_entail` | 6 (0) | `model_limit` | Mid-round X25519 Sol byte-comparison bound (`v0 (0..255) >= v1`); all 4 Astra X25519 cells pass. |
| `cluster:arith_need_entail_a81a8653` | `arith_need_entail` | 5 (0) | `model_limit` | Mid-round X25519 Sol linear carry equality (`need same`, `v0 >= v1`); all 4 Astra X25519 cells pass. |
| `cluster:output_token_limit_625e8a61` | `output_token_limit` | 5 (0) | `fixed` | `93277d33` — Extended heavy-reasoning effort step-down in `paper/EXPERIMENTS/run_suite.py` (`93277d33`) to cover both full and partia |
| `cluster:arith_need_compare_2fa82ff1` | `arith_need_compare` | 2 (0) | `model_limit` | Early-round open spec comparison across 182 linear facts (resolved in later rounds or specific to candidate formulation) |
| `cluster:arith_need_compare_4caa6e3c` | `arith_need_compare` | 2 (0) | `model_limit` | Early-round open spec comparison across 97 linear facts. |
| `cluster:arith_need_compare_b8ba58fa` | `arith_need_compare` | 2 (0) | `model_limit` | Early-round open spec comparison across 68 linear facts. |
| `cluster:arith_need_entail_0b8c5807` | `arith_need_entail` | 2 (0) | `model_limit` | Mid-round Huffman loop upper bound (`v0 (0..63) + 1 >= lim`). |
| `cluster:arith_need_entail_3e7db01b` | `arith_need_entail` | 2 (0) | `fixed` | `93277d33` — Gated `_local_wrapper_def_hint` in `lang/ode_tool.py` (`93277d33`) so `sn >= 8` bound failures display the concrete boun |
| `cluster:arith_need_entail_48d288d1` | `arith_need_entail` | 2 (0) | `model_limit` | Mid-round Frame header flag range (`v0 (0..3) <= 1`); all 4 Astra Frame cells pass. |
| `cluster:arith_need_entail_7f763ed2` | `arith_need_entail` | 2 (0) | `model_limit` | Mid-round Frame missing `sn >= 4` guard before 4-byte read. |
| `cluster:arith_need_entail_b9a129df` | `arith_need_entail` | 2 (0) | `model_limit` | Mid-round X25519 Sol carry sum equality (`need same`); all 4 Astra X25519 cells pass. |
| `cluster:compile_or_parse_error_049ab0de` | `compile_or_parse_error` | 2 (0) | `deferred` | Non-constant scalar `*` in executable code (`scalar * takes a constant factor`); tracked in C13-C18 language-warts audit |
| `cluster:concrete_counterexample_68f2ba7e` | `concrete_counterexample` | 2 (0) | `model_limit` | Real code bugs caught immediately by concrete refuter (`expected: 0`, `refused with a proof`). |
| `cluster:reg_alloc_no_free_reg_162ca6c3` | `reg_alloc_no_free_reg` | 2 (0) | `model_limit` | Mid-round Huffman Haiku x86-64 kept 5 parameters live across calls without `stack(x86_64)`; allocator printed exact `sta |
| `cluster:reg_alloc_no_free_reg_79c2ed2d` | `reg_alloc_no_free_reg` | 2 (0) | `model_limit` | Mid-round ARM64 candidate exceeded 10 call-preserved registers without `stack(arm64)`; allocator printed exact fix. |
| `cluster:spec_fact_form_ca6c0952` | `spec_fact_form` | 2 (0) | `model_limit` | Candidate wrote inequality on `def` call inside `maintains` instead of `v == f(...)`; diagnostic quotes exact offending  |
| `cluster:output_token_limit_parti_c8d3205b` | `output_token_limit_partial` | 1 (0) | `fixed` | `93277d33` — Removed `not has_entry and` guard in `paper/EXPERIMENTS/run_suite.py` (`93277d33`) so `output_token_limit_partial` round |
| `straggler:x25519__gpt-6.2-sol__x86_64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | Upstream API latency on 5-round Sol x86-64 X25519 (`668.9s` API + `208.9s` tool); Commit 288 (`93277d33`) records `submi |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | Upstream API latency on 5-round Sol arm64 X25519 (`552.0s` API + `241.2s` tool); tracked via SSE timing telemetry. |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_selfload` | `meta_speedup` | 5 (0) | `deferred` | Upstream API latency on 5-round Sol arm64 X25519 selfload (`580.4s` API + `170.2s` tool); Commit 288 (`93277d33`) separa |
| `straggler:x25519__gpt-6.2-sol__x86_64__exp_selfload` | `meta_speedup` | 5 (0) | `deferred` | Upstream API latency on 5-round Sol x86-64 X25519 selfload (`604.6s` API + `124.5s` tool); tracked via SSE timing teleme |
| `surge:arith_need_entail` | `arith_need_entail` | 63 (0) | `deferred` | `arith_need_entail` rose 56 -> 63 (+7) because Commit 282-285 regularizations advanced Huffman and Frame candidates past |
| `surge:compile_or_parse_error` | `compile_or_parse_error` | 23 (0) | `fixed` | `93277d33` — `compile_or_parse_error` rose 18 -> 23 (+5) driven by Haiku `writes` syntax typos and parser/inline edge cases; Commit 2 |

### Automated Smell Hits
- `framerun_join_or_multibyte`: 2 files

