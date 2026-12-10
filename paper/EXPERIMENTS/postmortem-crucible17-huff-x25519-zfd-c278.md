# Crucible 17 Automated Post-Mortem Archive (`crucible17-huff-x25519-zfd-c278`)

- **Date (UTC):** 2026-12-10 09:23 UTC
- **Run ID:** `crucible17-huff-x25519-zfd-c278` (pre-registration Commit 279 `7c72ceee5ebe7a58a36506031e00e397c789afb6`)
- **Baseline:** `paper/EXPERIMENTS/results-crucible16-huff-x25519-zfd-c273.json` (`7/36`, `$23.53`, `172` rounds, `15.6 min`)
- **Post-Mortem Pipeline:** `crucible.py postmortem --baseline ...` (4 zero-history read-only tool-using sub-agents, `openai/gpt-6.2-sol`, `$2.8258` total, `334` tool calls, `0` tool errors)
- **Outer-Loop Sub-Agent Telemetry:**
  - `pm_step45_meta_speedup`: 14 turns, 66 calls (0 errs), 94.2 s API, `$0.7115`
  - `pm_step7_prover_compiler`: 14 turns, 87 calls (0 errs), 130.5 s API, `$0.6234`
  - `pm_step8_docs_diagnostics`: 14 turns, 86 calls (0 errs), 111.5 s API, `$0.5636`
  - `pm_step9_language_design`: 14 turns, 95 calls (0 errs), 119.2 s API, `$0.9273`
- **Gate Verdict:** `POSTMORTEM_GATE_OK` (**47/47** required failure clusters, stragglers, and category surges resolved: `10` fixed, `15` deferred, `22` model_limit, **0 open**)

## Landed Closure Commit

- **Commit 280 (`f96db09aa0a219a8fe56498e468d493f75fdf321`):** Steps 4–9 compiler, diagnostic, refuter, quickstart, and harness closure with zero verifier growth (`Core.lean = +0`, `Sound*.lean = +0`, `verify2-rs = +0`):
  - `lang/hl_ast.py`: pointed missing `:=` on `var`/`let` to the declaration line and added crisp `if`/`select` guidance when spec `if ... then ... else ...` appears in executable expressions.
  - `lang/ode_hl.py`, `lang/ode_unified.py`: diagnosed specification `def` calls in executable code at the exact call line before ABI arity checks, validated sliced header `writes` and unknown module aliases at the source boundary, and bounded export lists above 12 names to the 6 closest matches plus remaining count.
  - `lang/refute_conc.py`: skipped concrete quick refutation cleanly (`_missing_callees`) when a selected function calls or tail-calls a callee absent from the compiled function set (preventing false counterexamples on function-only `check --fn`).
  - `lang/ode_tool.py`, `lang/ode_audit.py`: quoted the exact `place_facts[idx]` clause on spec-fact-form refusals (requiring a `def`-call identifier in fallback scanning so `(nw + 1) / 2` is never misquoted), diagnosed forwarding/non-list `def`s on `a list is expected`, and gated search-budget branch-split boilerplate on `n_splits >= 6`.
  - `paper/EXPERIMENTS/run_suite.py`, `paper/EXPERIMENTS/crucible_postmortem.py`: guarded `base_prefix_len` updates to round 1 so late `LOAD` never pins old repair messages, persisted suite `wall_s`, recorded SSE stream timings (`ttfb_s`, `first_reasoning_s`, `first_content_s`, `provider_name`), and displayed all active categories (including zero-delta rows) in paired baseline delta tables.
  - `docs/QUICKSTART.md` (`3,468/3,500` words), `paper/quickstart.{typ,pdf}` (`5` pages), `paper/facts.json`, `paper/ode.typ`, `paper/ODE.pdf` (`21` pages): applied net-neutral Quickstart clarity edits and refreshed the pinned `lang/ode_audit.py` BLAKE3 digest.
  - Verified: `127/127` build-host tests (`ODE_PROOF_CACHE=0`, `11/11` `paper/test_paper.py`) and `9/9` isolated clean-`/tmp` causal fault kills (`PRISTINE_AGAIN: GREEN`).

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:place_error_84632a61` | `place_error` | 7 (2) | `fixed` | `f96db09a` — Tightened header `writes` vs `ensures` vs loop `writes` guidance in `docs/QUICKSTART.md` (`f96db09a`) and added source-b |
| `cluster:arith_need_compare_a07d4e93` | `arith_need_compare` | 4 (1) | `deferred` | Open spec comparison across 95 linear facts on `zstd_frame_decode` (Astra x86-64 R1/R2, Sol x86-64 R3); Astra arm64 prom |
| `cluster:arith_need_entail_ec3721c9` | `arith_need_entail` | 4 (1) | `deferred` | Word-to-byte exit boundary (`fold2_w`, `byte >= byte`) on X25519 Sol ARM64/x86-64; all 4 Astra X25519 cells and both ref |
| `cluster:spec_fact_form_82e97c5c` | `spec_fact_form` | 4 (1) | `fixed` | `f96db09a` — Improved `a list is expected` diagnostic in `lang/ode_tool.py` (`f96db09a`) to detect forwarding/non-comprehension `def` |
| `cluster:arith_need_entail_a81a8653` | `arith_need_entail` | 2 (1) | `deferred` | Linear carry equality (`need same`, `v0 >= v1`) on X25519 x86-64 (Astra R2 fixed and passed in R5; Sol R5 stalled). All  |
| `cluster:spec_fact_form_ca6c0952` | `spec_fact_form` | 2 (1) | `fixed` | `f96db09a` — Fixed `spec_fact_form` clause extraction in `lang/ode_tool.py` (`f96db09a`) to quote exact `place_facts[idx]` from `obli |
| `cluster:arith_need_compare_37f09471` | `arith_need_compare` | 1 (1) | `deferred` | Single final-round Huffman Sol ARM64 selfload R5 open spec comparison across 293 linear facts; both Huffman references p |
| `cluster:arith_need_compare_3ddd2dfc` | `arith_need_compare` | 1 (1) | `model_limit` | Single final-round X25519 Sol ARM64 prompt R5 open spec comparison across 267 facts; all 4 Astra X25519 cells and both r |
| `cluster:arith_need_compare_73f72c4f` | `arith_need_compare` | 1 (1) | `deferred` | Single final-round Huffman Sol ARM64 prompt R5 open spec comparison across 296 linear facts; both Huffman references pas |
| `cluster:arith_need_compare_7a17cb10` | `arith_need_compare` | 1 (1) | `model_limit` | Single final-round Frame Sol x86-64 selfload R5 open spec comparison across 126 facts; Sol ARM64 selfload (R2) and Astra |
| `cluster:arith_need_compare_f76dec59` | `arith_need_compare` | 1 (1) | `model_limit` | Single final-round Frame Sol ARM64 prompt R5 open spec comparison across 325 facts in a monolithic header/block decoder; |
| `cluster:arith_need_entail_5bc0dff8` | `arith_need_entail` | 1 (1) | `model_limit` | Single final-round Frame Astra ARM64 selfload R5 candidate obligation (`0..511 <= 257`) where candidate omitted an upper |
| `cluster:arith_need_entail_5edd4fc2` | `arith_need_entail` | 1 (1) | `deferred` | Huffman Astra x86-64 selfload R5 loop back-edge (`v0 (1..11) <= 1` in weight/rank table construction); both Huffman refe |
| `cluster:arith_need_entail_781eb5bd` | `arith_need_entail` | 1 (1) | `deferred` | Huffman Astra x86-64 prompt R5 (`v0 (bit 0..1) >= 1` in stream-decode loop); both Huffman references pass. Deferred to ` |
| `cluster:arith_need_entail_920aa9cf` | `arith_need_entail` | 1 (1) | `deferred` | Huffman Sol x86-64 selfload R5 (`nw <= 0` in `rank_planes` nested loop, matching the `sameUse` syntactic-vs-linear reach |
| `cluster:arith_need_entail_bba7df0c` | `arith_need_entail` | 1 (1) | `model_limit` | Single final-round Huffman Haiku ARM64 prompt R5 candidate omitted `sn >= 1` guard before reading `src[0]`. |
| `cluster:arith_need_entail_f9ecad23` | `arith_need_entail` | 1 (1) | `model_limit` | Single final-round X25519 Haiku ARM64 prompt R5 candidate omitted 64-bit addition overflow bound (`v0 + v1 <= 2^64 - 1`) |
| `cluster:compile_or_parse_error_3b3b88da` | `compile_or_parse_error` | 1 (1) | `model_limit` | Single final-round Frame Haiku ARM64 selfload R5 omitted `returns <spec_expr>` on `fn xxh_match -> u64`; diagnostic alre |
| `cluster:compile_or_parse_error_a368e5ab` | `compile_or_parse_error` | 1 (1) | `fixed` | `f96db09a` — Clarified `writes out` vs `ensures out = f(...)` vs loop `writes out[.. i] = f(...)` in `docs/QUICKSTART.md` (`f96db09a` |
| `cluster:compile_or_parse_error_ce8b42cc` | `compile_or_parse_error` | 1 (1) | `fixed` | `f96db09a` — Fixed `lang/ode_hl.py` and `lang/ode_unified.py` (`f96db09a`) to report spec `def` calls in code with the exact call lin |
| `cluster:compile_or_parse_error_e07fda82` | `compile_or_parse_error` | 1 (1) | `fixed` | `f96db09a` — Fixed `lang/ode_hl.py` and `lang/ode_unified.py` (`f96db09a`) so calling a specification `def` with >6 or >8 arguments r |
| `cluster:concrete_counterexample_bb4dadc0` | `concrete_counterexample` | 1 (1) | `fixed` | `f96db09a` — Real code bug in Haiku Frame x86-64 prompt R5 (`expected: 1`) plus hardened `lang/refute_conc.py` (`f96db09a`) to skip q |
| `cluster:place_error_0d7ebff6` | `place_error` | 1 (1) | `deferred` | Huffman Astra ARM64 prompt R5 loop-entry `writes` prefix gap (`offset 0 56:N`); Commit 277 (`fea40b6`) pinpointed exact  |
| `cluster:place_error_63c4c5f9` | `place_error` | 1 (1) | `deferred` | Huffman Astra ARM64 selfload R5 moving-start `writes` refusal (`prev=0, now=1 139:N`); deferred to PM9 #4 multi-phase bu |
| `cluster:place_error_8fd9f658` | `place_error` | 1 (1) | `fixed` | `f96db09a` — Haiku Huffman x86-64 selfload R5 omitted `writes` on output loop; clarified `writes out` vs `ensures` vs loop `writes` i |
| `cluster:reg_alloc_no_free_reg_305a5d53` | `reg_alloc_no_free_reg` | 1 (1) | `model_limit` | Single final-round Frame Haiku x86-64 selfload R5 kept >12 live scalar locals without placing any on stack; allocator al |
| `cluster:reg_alloc_no_free_reg_bbf4db39` | `reg_alloc_no_free_reg` | 1 (1) | `model_limit` | Single final-round Frame Astra x86-64 prompt R5 held 6 call-preserved registers live across calls inside `for i`; alloca |
| `cluster:trace_refusal_7560573c` | `trace_refusal` | 1 (1) | `model_limit` | Single final-round X25519 Haiku x86-64 prompt R5 passed a scalar-dependent value into a trace-visible parameter of a cal |
| `cluster:arith_need_entail_4946cef3` | `arith_need_entail` | 5 (0) | `model_limit` | Early-round Frame Astra ARM64 header word-bound inequalities (`R1`/`R4`); Astra ARM64 prompt resolved it and passed in R |
| `cluster:arith_need_entail_0f36a604` | `arith_need_entail` | 3 (0) | `model_limit` | Mid-round Frame Haiku impossible branch arithmetic (`-1 >= 0`, R3/R4) in candidates with inconsistent loop bounds. |
| `cluster:arith_need_entail_93060ad9` | `arith_need_entail` | 3 (0) | `deferred` | Early-round X25519 Sol carry-reduction linear equality (`v0 + v1 >= v2 + 19*v3`); all 4 Astra X25519 cells pass. Deferre |
| `cluster:arith_need_entail_c43387fe` | `arith_need_entail` | 3 (0) | `model_limit` | Mid-round X25519 Haiku missing 64-bit overflow bounds (`v0 + v1 <= 2^64 - 1`, R3/R4). |
| `cluster:output_token_limit_625e8a61` | `output_token_limit` | 3 (0) | `deferred` | Three Haiku R1 cells exhausted the 32,768 completion token limit in reasoning at `medium` effort before emitting code; a |
| `cluster:reg_alloc_no_free_reg_e0ff2d29` | `reg_alloc_no_free_reg` | 3 (0) | `model_limit` | Early-round x86-64 X25519 compound expression scratch exhaustion (`r10, r11, rax`, R1/R2); Astra x86-64 resolved it and  |
| `cluster:spec_need_open_4bbceaa1` | `spec_need_open` | 3 (0) | `deferred` | Mid-round Huffman `need spec` refusals (R2/R3) where nested recursive spec definitions exceeded opening depth or syntact |
| `cluster:arith_need_compare_25acefb7` | `arith_need_compare` | 2 (0) | `model_limit` | Mid-round Huffman Sol ARM64 open spec comparison across 262 facts (R2/R3). |
| `cluster:arith_need_compare_4caa6e3c` | `arith_need_compare` | 2 (0) | `model_limit` | Mid-round Frame Astra x86-64 selfload open spec comparisons across 97 facts (R2/R3); Astra resolved it and passed in R4. |
| `cluster:arith_need_compare_b7c5a723` | `arith_need_compare` | 2 (0) | `model_limit` | Mid-round Frame Haiku/Sol open spec comparisons across 89 facts (R2/R4); Sol ARM64 selfload and Astra x86-64 selfload bo |
| `cluster:arith_need_entail_5af86c9b` | `arith_need_entail` | 2 (0) | `model_limit` | Round 1 X25519 Astra ARM64 carry-reduction equality (`v0 + 19*v1 >= v2 + v3`); both Astra ARM64 cells fixed it and passe |
| `cluster:arith_need_entail_7f763ed2` | `arith_need_entail` | 2 (0) | `model_limit` | Round 1 Huffman Astra ARM64 missing `sn >= 4` input-length guard before reading header bytes; resolved by R2. |
| `cluster:arith_need_entail_904092e6` | `arith_need_entail` | 2 (0) | `model_limit` | Round 2 X25519 Astra ARM64 ladder index bound (`v0 + 1 >= n`); both Astra ARM64 cells fixed it and passed in R3 and R5. |
| `cluster:arith_need_entail_aff55f56` | `arith_need_entail` | 2 (0) | `model_limit` | Round 4 X25519 ARM64 limb sum equality (`v0 + v1 >= v2 + v3`); Astra ARM64 prompt fixed it and passed in R5. |
| `cluster:no_candidate_1bb6891c` | `no_candidate` | 2 (0) | `model_limit` | Two Haiku early-round prose-only replies (down from 4 in C16 and 7 in C15); both recovered valid `.ode` code in the next |
| `straggler:x25519__gpt-6.2-sol__x86_64__exp_selfload` | `meta_speedup` | 5 (0) | `fixed` | `f96db09a` — Slowest C17 cell (wall 800.2s: 685.8s API + 114.3s tool; 5 rounds). Commit `f96db09a` adds SSE stream telemetry (`ttfb_s |
| `straggler:x25519__gpt-6.2-sol__x86_64__exp_prompt` | `meta_speedup` | 5 (0) | `fixed` | `f96db09a` — Second slowest C17 cell (wall 685.0s: 607.0s API + 77.9s tool; 5 rounds). Commit `f96db09a` instruments SSE TTFT/reasoni |
| `surge:arith_need_compare` | `arith_need_compare` | 37 (0) | `deferred` | Category shift 24 -> 37 (+13) accompanied a -14 drop in `arith_need_entail` (70 -> 56) as `exp_selfload` candidates load |
| `surge:spec_need_open` | `spec_need_open` | 6 (0) | `deferred` | Category shift 0 -> 6 (+6) occurred entirely on Huffman rounds reaching deep recursive `def` unfolding after resolving e |

## Key Synthesized Recommendations from All Four Sub-Agents

1. **Meta & Harness (`pm_step45_meta_speedup`):** Confirmed H2 (`17/18` `exp_selfload` cells loaded `field_notes.md`, cutting zero-load cells `14/18 -> 1/18` and yielding `exp_selfload` `4/18` vs `exp_prompt` `3/18`, `$12.26` vs `$12.34`, `342.6 s` vs `381.9 s`). Found and closed late-`LOAD` `base_prefix_len` pinning, missing `wall_s` in results JSON, missing SSE TTFT/reasoning/provider breakdown, and hidden zero-delta categories (`stack_budget_exceeded: 2 -> 2`).
2. **Prover & Compiler (`pm_step7_prover_compiler`):** Verified zero verifier regressions (`Core.lean +0`, `odeverify == ode-verify2` on `7/7` passes); caught the `lang/refute_conc.py` missing-callee bug (returning `FALSE` instead of `skipped` on omitted callees during function-only `check --fn`) and the >8-arg spec-`def` call check ordering bug (`lang/ode_hl.py`). Both landed in Commit 280.
3. **Docs & Diagnostics (`pm_step8_docs_diagnostics`):** Traced concrete diagnostic regressions on `spec_fact_form_ca6c0952` (misquoting `(nw + 1) / 2`), `spec_fact_form_82e97c5c` (forwarding `ensures` `def`), sliced header `writes`, unknown module aliases, oversized export dumps, missing `:=` line numbers, and low-split search-budget noise. All landed in Commit 280 with net-neutral Quickstart replacements (`3,468/3,500` words).
4. **Language Design & Deep RCA (`pm_step9_language_design`):** Identified the two highest-leverage next structural targets behind residual `zstd_huffman_literals` (`0/12`) and `x25519`/`zstd_frame_decode` Sol failures: (a) Alice-only prover helper-fact normalization (`M1=0, M2=0`), and (b) a formal Dual-Wirth proposal for symmetric/linear `sameUse` reachability (`Core.lean:3249`) plus multi-phase output buffer `writes` composition.
