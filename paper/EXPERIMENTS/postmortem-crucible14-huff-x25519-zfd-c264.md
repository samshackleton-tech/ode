# Crucible 14 Automated Post-Mortem Archive (`crucible14-huff-x25519-zfd-c264`)

- **Date (UTC):** 2026-12-10 03:03 UTC
- **Run ID:** `crucible14-huff-x25519-zfd-c264` (pre-registration Commit 265 `a41b8a113715d3bbe936556e51eb0e4471301d79`)
- **Baseline:** `paper/EXPERIMENTS/results-crucible13-huff-x25519-zfd-c256.json` (`1/36`, `$27.27`; note: `prereg-crucible14-*.md` cited `6/36` by mistake, corrected here and prevented via automatic JSON baseline lookup in Commit 266)
- **Post-Mortem Pipeline:** `crucible.py postmortem --baseline ...` (4 parallel zero-history read-only tool-using sub-agents, `openai/gpt-6.2-sol`, `$2.7311` total, `344` calls, `0` tool errors)
- **Outer-Loop Sub-Agent Telemetry:**
  - `pm_step45_meta_speedup`: 14/14 (`HIT_TURN_CAP`), 73 calls (0 errs), 105.03 s API, 1.13 s tool, 106.18 s wall, `$0.6942`
  - `pm_step7_prover_compiler`: 14/14 (`HIT_TURN_CAP`), 98 calls (0 errs), 102.30 s API, 2.23 s tool, 104.55 s wall, `$0.6538`
  - `pm_step8_docs_diagnostics`: 14/14 (`HIT_TURN_CAP`), 81 calls (0 errs), 110.77 s API, 1.31 s tool, 112.09 s wall, `$0.6034`
  - `pm_step9_language_design`: 14/14 (`HIT_TURN_CAP`), 92 calls (0 errs), 110.48 s API, 1.50 s tool, 111.99 s wall, `$0.7797`
- **Gate Verdict:** `POSTMORTEM_GATE_OK` (**51/51** required failure clusters, stragglers, and category surges resolved: `19` fixed, `29` model_limit, `3` deferred, **0 open**)

## Landed Closure Commit

- **Commit 266 (`ab2f7ea92ab4d7ee5cd9dcb09ee4c2916c7ab113`):** Steps 4–9 prover, compiler, diagnostic, docs, and harness closure with zero verifier growth (`Core.lean = +0`, `Sound*.lean = +0`, `verify2-rs = +0`):
  - `proof-core/prove.py`: added `_SpecDepthHit` across both `cands` and `open_order` in `need spec` so hitting the 8-deep def-nesting limit prunes dead-end `t open` subtrees in `O(1)` and advances while keeping `too many deep` out of `SPEC_LOCAL_REFUSALS` (clears all 8 `zstd_frame_decode` depth refusals on build-host replay).
  - `lang/ode_hl.py`: upgraded `_carry_unmodified_writes` with `ForStmt` post-store prefix advancement (`v` -> `v + step` after the final store before a trailing read-only loop; clears both `make_column` x86-64 and `rank_table` arm64 refusals); tightened constant-shift diagnostic to name the shift expression and `0..63` range.
  - `lang/hl_ast.py` & `lang/ode_unified.py`: folded file-level scalar u64 `const` declarations into HL expressions with lexical param/local shadowing; captured full multi-word return type spans (`-> 4 u64`) with caller-buffer guidance; labeled generated contract `ode.Spec` errors with generated spec line and snippet.
  - `lang/ode_tool.py`: filtered `need compare` spec matches by `goal_vars` and tightened the compare hint; mapped `ensures-return` verifier run `a0` to the source parameter name (`out`) and suppressed scalar `returns` progress noise; quoted offending `join maintains` clauses via a depth-0 comma splitter.
  - `docs/QUICKSTART.md` (`3,486/3,500` words) & `paper/quickstart.{typ,pdf}` (5 pages): clarified `returns E` / multi-word output buffers and `maintains` numeric/def-equality forms.
  - `paper/EXPERIMENTS/{run_suite,crucible,crucible_postmortem}.py`: routed frame-read refusal -> `place_error` and return-type parse errors -> `compile_or_parse_error`, preserved attempted verify2/native state on non-passing cells, steered the prompt toward small contracted helper `fn`s, auto-embedded exact baseline JSON counts in `crucible.py prereg`, and added `Slowest Rounds` and tail `other` clusters to triage dossiers.
  - Verified: `134/134` build-host tests (`ODE_PROOF_CACHE=0`, `11/11` `paper/test_paper.py`), live Crucible 14 repros (`zfd_r5`, `huff_astra_r5`, `huff_sol_r5`), and `7/7` isolated clean-`/tmp` causal fault kills (`PRISTINE_AGAIN: GREEN`).

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:arith_need_entail_4946cef3` | `arith_need_entail` | 5 (2) | `model_limit` | Sol and Haiku zstd_frame_decode omitted byte-width upper bounds when decoding multi-byte LE frame headers, leaving heade |
| `cluster:spec_depth_limit_b4753884` | `spec_depth_limit` | 8 (1) | `fixed` | `ab2f7ea92ab4d7ee5cd9dcb09ee4c2916c7ab113` — Added _SpecDepthHit pruning in proof-core/prove.py across cands and open_order so 8-deep def hits prune in O(1) and adva |
| `cluster:place_error_84632a61` | `place_error` | 7 (1) | `fixed` | `ab2f7ea92ab4d7ee5cd9dcb09ee4c2916c7ab113` — Mapped verifier run a0 -> source parameter name (out) and suppressed scalar returns progress noise on ensures-return byt |
| `cluster:arith_need_entail_93060ad9` | `arith_need_entail` | 4 (1) | `model_limit` | Sol x25519 field arithmetic helper lacked exact limb carry equivalence (v0 + v1 >= v2 + 19*v3); Astra solved the same sp |
| `cluster:arith_need_entail_1d1263a8` | `arith_need_entail` | 3 (1) | `model_limit` | Astra and Sol zstd_huffman_literals arm64 omitted guard/invariant ruling out nw == 0 before table construction, leaving  |
| `cluster:compile_or_parse_error_049ab0de` | `compile_or_parse_error` | 3 (1) | `model_limit` | Haiku arm64 attempted variable-by-variable scalar multiply on zstd_huffman_literals; Ode ISA tables intentionally omit m |
| `cluster:arith_need_entail_0f36a604` | `arith_need_entail` | 2 (1) | `model_limit` | Haiku zstd_frame_decode passed an off-by-one guard producing an unsatisfiable -1 >= 0 obligation on both x86_64 and arm6 |
| `cluster:arith_need_entail_3e7db01b` | `arith_need_entail` | 2 (1) | `model_limit` | Astra and Sol zstd_frame_decode arm64 omitted sn >= 8 precondition/guard before 8-byte checksum/header read. |
| `cluster:arith_need_entail_faec03ce` | `arith_need_entail` | 2 (1) | `model_limit` | Astra and Sol zstd_huffman_literals x86_64 omitted loop index upper bound on local stack buffer indexing, leaving pointe |
| `cluster:spec_fact_form_ca6c0952` | `spec_fact_form` | 2 (1) | `fixed` | `ab2f7ea92ab4d7ee5cd9dcb09ee4c2916c7ab113` — Quoted exact offending join maintains clause via depth-0 comma split in ode_tool.py and clarified maintains/join maintai |
| `cluster:arith_need_compare_09e01eb9` | `arith_need_compare` | 1 (1) | `fixed` | `ab2f7ea92ab4d7ee5cd9dcb09ee4c2916c7ab113` — Filtered need compare _matching_spec_comparisons by goal_vars in ode_tool.py to remove constant-only spec guesses and ti |
| `cluster:arith_need_compare_09f135c6` | `arith_need_compare` | 1 (1) | `fixed` | `ab2f7ea92ab4d7ee5cd9dcb09ee4c2916c7ab113` — Filtered need compare spec hits by goal_vars and tightened compare hint; underlying x25519 refusal came from missing car |
| `cluster:arith_need_compare_4e9ebac4` | `arith_need_compare` | 1 (1) | `fixed` | `ab2f7ea92ab4d7ee5cd9dcb09ee4c2916c7ab113` — Filtered need compare spec hits by goal_vars and tightened compare hint; underlying x25519 refusal was model's incomplet |
| `cluster:arith_need_compare_940d69db` | `arith_need_compare` | 1 (1) | `fixed` | `ab2f7ea92ab4d7ee5cd9dcb09ee4c2916c7ab113` — Filtered need compare spec hits by goal_vars and tightened compare hint; underlying x25519 refusal was model's missing c |
| `cluster:arith_need_compare_dd027eeb` | `arith_need_compare` | 1 (1) | `fixed` | `ab2f7ea92ab4d7ee5cd9dcb09ee4c2916c7ab113` — Filtered need compare spec hits by goal_vars and tightened compare hint; Astra selfload x25519 arm64 omitted a carry bou |
| `cluster:arith_need_compare_ed793062` | `arith_need_compare` | 1 (1) | `fixed` | `ab2f7ea92ab4d7ee5cd9dcb09ee4c2916c7ab113` — Filtered need compare spec hits by goal_vars and tightened compare hint; zstd_frame_decode selfload model omitted header |
| `cluster:arith_need_entail_043465df` | `arith_need_entail` | 1 (1) | `model_limit` | Astra zstd_frame_decode x86_64 round 5 missed sn >= 8 guard on trailing checksum read after clearing earlier depth limit |
| `cluster:arith_need_entail_25bb62f3` | `arith_need_entail` | 1 (1) | `model_limit` | Astra zstd_huffman_literals arm64 round 5 omitted p + len + 1 <= sn bound before advancing input cursor. |
| `cluster:arith_need_entail_a9348130` | `arith_need_entail` | 1 (1) | `model_limit` | Sol zstd_huffman_literals x86_64 round 5 omitted tp <= sn invariant before reading table header. |
| `cluster:arith_need_entail_ec85253f` | `arith_need_entail` | 1 (1) | `model_limit` | Sol zstd_frame_decode x86_64 round 5 omitted sn >= v0 + v1 + 6 frame-bounds guard matching the spec. |
| `cluster:compile_or_parse_error_6310e1f5` | `compile_or_parse_error` | 1 (1) | `fixed` | `ab2f7ea92ab4d7ee5cd9dcb09ee4c2916c7ab113` — Clarified in docs/QUICKSTART.md and paper/quickstart.typ that every value-returning fn requires a returns E clause and m |
| `cluster:compile_or_parse_error_7616ebf1` | `compile_or_parse_error` | 1 (1) | `model_limit` | Single Haiku round used '=' instead of ':=' on a mutable var; compiler diagnostic already states exact rule cleanly and  |
| `cluster:compile_or_parse_error_8971e895` | `compile_or_parse_error` | 1 (1) | `model_limit` | Single Haiku x25519 arm64 round 5 emitted an empty fn body stub after running out of repair budget; compiler diagnostic  |
| `cluster:compile_or_parse_error_aea0f303` | `compile_or_parse_error` | 1 (1) | `fixed` | `ab2f7ea92ab4d7ee5cd9dcb09ee4c2916c7ab113` — Wrapped ode.Spec parse failures in ode_unified._validate_generated_spec to label generated spec line number and snippet  |
| `cluster:compile_or_parse_error_f6a364e4` | `compile_or_parse_error` | 1 (1) | `fixed` | `ab2f7ea92ab4d7ee5cd9dcb09ee4c2916c7ab113` — Clarified in docs/QUICKSTART.md and paper/quickstart.typ that every fn contract needs a postcondition (returns E or ensu |
| `cluster:place_error_55be0590` | `place_error` | 1 (1) | `model_limit` | Haiku x25519 x86_64 read from a local stack buf slot before initializing it on that control path; verifier soundly refus |
| `cluster:place_error_9762b16a` | `place_error` | 1 (1) | `fixed` | `ab2f7ea92ab4d7ee5cd9dcb09ee4c2916c7ab113` — Upgraded HLLower._carry_unmodified_writes with post-store ForStmt prefix advancement (v -> v + step) across trailing rea |
| `cluster:place_error_ae333916` | `place_error` | 1 (1) | `fixed` | `ab2f7ea92ab4d7ee5cd9dcb09ee4c2916c7ab113` — Upgraded HLLower._carry_unmodified_writes with post-store ForStmt prefix advancement across trailing read-only loops; cl |
| `cluster:reg_alloc_no_free_reg_9b75be57` | `reg_alloc_no_free_reg` | 1 (1) | `model_limit` | Haiku arm64 kept >14 live variables in one zstd_huffman_literals loop without stack declarations; Ode forbids silent spi |
| `cluster:spec_need_open_44cad7ad` | `spec_need_open` | 1 (1) | `model_limit` | Sol zstd_frame_decode arm64 round 5 wrote a single monolithic parser whose loop invariant did not link frame offset to s |
| `cluster:spec_need_open_5018cdf1` | `spec_need_open` | 1 (1) | `deferred` | Astra x25519 x86_64 selfload round 5 hit 1543-query search budget on a 20-branch monolithic helper; system prompt now em |
| `cluster:spec_need_open_81a4a513` | `spec_need_open` | 1 (1) | `model_limit` | Sol zstd_huffman_literals arm64 round 5 passed a misaligned slice to a word-mode callee; verifier soundly refused and di |
| `cluster:stack_budget_exceeded_b767b08f` | `stack_budget_exceeded` | 1 (1) | `model_limit` | Haiku arm64 explicitly annotated stack 0 on a helper whose lowered frame needs 16 bytes; exact stack budget checking is  |
| `cluster:output_token_limit_625e8a61` | `output_token_limit` | 5 (0) | `model_limit` | All 5 rounds were claude-haiku-5.5 hitting 32768 output tokens while emitting verbose reasoning before code; existing ad |
| `cluster:arith_need_compare_242288db` | `arith_need_compare` | 3 (0) | `fixed` | `ab2f7ea92ab4d7ee5cd9dcb09ee4c2916c7ab113` — Filtered need compare spec hits by goal_vars and tightened compare hint; Haiku x25519 arm64 repeatedly missed field-redu |
| `cluster:arith_need_entail_aff55f56` | `arith_need_entail` | 3 (0) | `model_limit` | Astra x25519 rounds 2-3 missed intermediate limb-sum carry equation and self-corrected on round 4 (arm64 PASS) and round |
| `cluster:arith_need_entail_ec3721c9` | `arith_need_entail` | 3 (0) | `model_limit` | Sol x25519 rounds 3-4 lacked byte subtraction lower bound in bit/byte decoding helper. |
| `cluster:compile_or_parse_error_2d3cd056` | `compile_or_parse_error` | 3 (0) | `fixed` | `ab2f7ea92ab4d7ee5cd9dcb09ee4c2916c7ab113` — Clarified returns/ensures requirement in Quickstart and strengthened constant-shift diagnostic in ode_hl.py (naming offe |
| `cluster:arith_need_entail_17550a27` | `arith_need_entail` | 2 (0) | `model_limit` | Astra and Sol zstd_huffman_literals arm64 intermediate rounds omitted src + p + off pointer-wrap bound before tightening |
| `cluster:arith_need_entail_263292ff` | `arith_need_entail` | 2 (0) | `model_limit` | Astra x25519 x86_64 rounds 2-3 missed shift-count upper bound (v0 + 1 <= n) and self-corrected to PASS on round 5. |
| `cluster:arith_need_entail_781eb5bd` | `arith_need_entail` | 2 (0) | `model_limit` | Astra x25519 rounds 2-3 omitted 0/1 bit branch guard (v0 >= 1) and self-corrected to PASS on both arm64 (R4) and x86_64  |
| `cluster:arith_need_entail_a81a8653` | `arith_need_entail` | 2 (0) | `model_limit` | Astra x25519 round 1 had initial limb-equality mismatch in fe helper and self-corrected in later rounds to PASS. |
| `cluster:arith_need_entail_b6577086` | `arith_need_entail` | 2 (0) | `model_limit` | Astra zstd_frame_decode arm64 rounds 1-2 omitted n >= 8 guard before 8-byte read. |
| `cluster:reg_alloc_no_free_reg_c653791b` | `reg_alloc_no_free_reg` | 2 (0) | `model_limit` | Haiku x86_64 kept >6 live scalars in a single zstd_frame_decode function without stack vars; explicit stack allocation i |
| `cluster:spec_fact_form_7cc5733f` | `spec_fact_form` | 2 (0) | `model_limit` | Sol x25519 round 1 wrote an inline list comprehension directly in ensures instead of calling a named list-producing def; |
| `cluster:other_92c66b6c` | `other` | 1 (0) | `fixed` | `ab2f7ea92ab4d7ee5cd9dcb09ee4c2916c7ab113` — Classified frame-read refusal ('a read that is neither of the frame nor of a run given') under place_error in run_suite. |
| `cluster:output_token_limit_parti_c8d3205b` | `output_token_limit_partial` | 1 (0) | `model_limit` | Single claude-haiku-5.5 arm64 round 1 truncated mid-file at 32768 output tokens; existing adaptive effort downgrade and  |
| `straggler:x25519__gpt-6.2-astra__arm64__exp_selfload` | `meta_speedup` | 5 (0) | `deferred` | 795.7s total (382.2s provider API across 5 rounds + 413.5s prover search on 536-fact monolithic ladder); prompt updated  |
| `surge:compile_or_parse_error` | `compile_or_parse_error` | 24 (0) | `fixed` | `ab2f7ea92ab4d7ee5cd9dcb09ee4c2916c7ab113` — Closed 4 surge drivers: file-level scalar const folding in hl_ast/ode_unified, multi-word return type span (-> 4 u64) +  |
| `surge:spec_fact_form` | `spec_fact_form` | 8 (0) | `fixed` | `ab2f7ea92ab4d7ee5cd9dcb09ee4c2916c7ab113` — Closed join maintains offending-clause quoting in ode_tool.py and clarified maintains/join maintains fact forms (numeric |
| `surge:spec_need_open` | `spec_need_open` | 7 (0) | `deferred` | Spec_need_open rose 2 -> 7 primarily because fixing earlier compile/word-mode refusals let Sol and Astra reach deeper zs |
