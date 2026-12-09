# Crucible 13 Automated Post-Mortem Archive (`crucible13-huff-x25519-zfd-c256`)

- **Date (UTC):** 2026-12-09 21:01 UTC
- **Run ID:** `crucible13-huff-x25519-zfd-c256` (pre-registration Commit 257 `912c97d4ae583f1089583b78566d955626955f21`)
- **Baseline:** `paper/EXPERIMENTS/results-crucible12-huff-x25519-zfd-c247.json`
- **Post-Mortem Pipeline:** `crucible.py postmortem --baseline ...` (4 parallel zero-history read-only tool-using sub-agents, `openai/gpt-6.2-sol`, `$2.5149` total)
- **Outer-Loop Sub-Agent Telemetry:**
  - `pm_step45_meta_speedup`: 14/14 (`HIT_TURN_CAP`), 68 calls (1 err — `run.log` located in `run_dir.parent`, fixed in `794b769`), 102.7s API, 14.9s tool, 117.6s wall, `$0.6168`
  - `pm_step7_prover_compiler`: 14/14 (`HIT_TURN_CAP`), 135 calls (0 errs, 20 HEAD replays), 153.9s API, 158.7s tool, 312.6s wall, `$0.6874`
  - `pm_step8_docs_diagnostics`: 14/14 (`HIT_TURN_CAP`), 76 calls (0 errs), 106.4s API, 119.0s tool, 225.4s wall, `$0.6397`
  - `pm_step9_language_design`: 14/14 (`HIT_TURN_CAP`), 81 calls (0 errs, 7 HEAD replays), 117.3s API, 75.6s tool, 193.0s wall, `$0.5710`
- **Gate Verdict:** `POSTMORTEM_GATE_OK` (**40/40** required failure clusters and category surges resolved; **0 open**)

## Landed Closure Commits & Proposals

- **Commit 258 (`6d895a82`):** Steps 7–8 prover, parser, diagnostic, and doc closure: normalized non-unit single-variable rows (`|a| > 1`) and added immediate `lb[v] > ub[v]` check in `proof-core/prove.py:derive_divmod` Step 1 (clearing `fold()` on 3/3 saved X25519 R1 files); made `kind` contextual in `kcheck/ode.py`; excluded `__call_*` temporaries from self-spill hints and labeled partial spill trials accurately (`trial:`) in `lang/hl_alloc.py` and `lang/ode_hl.py`; rejected misplaced parameter keywords (`writes`) and variable-length writable byte outputs at the signature line in `lang/ode_unified.py`; added phase-aware `ensures-return` byte-coverage hints, variable-overlap filtering on `need below` spec matches, implicit-`ret` function-exit site notes, exact offending clause printing on `spec_fact_form`, and named-`def` list hints in `lang/ode_tool.py`; updated `docs/QUICKSTART.md` (`3,491/3,500` words), `paper/quickstart.typ`, `paper/quickstart.pdf` (5 pages, 0 layout flags), and `paper/facts.json`; filed `paper/PROPOSALS/word-stores-to-byte-ensures.md`. Verified: 63/63 `ODE_PROOF_CACHE=0` tests + 5/5 isolated clean-`/tmp` AssertionError fault kills (`PRISTINE_AGAIN: GREEN`).
- **Commit 259 (`794b769f`):** Steps 4–5 harness, classifier, reasoning-retry, telemetry, and post-mortem toolset closure: classified `writes a run of bytes for its caller and does more` into `call_write_contract` (eliminating Crucible 13's sole `other`), moved `a list is expected` into `spec_fact_form`, added `--effort-by-model` and automatic `effort` step-down (`high -> medium -> low`) on reasoning-only `output_token_limit` retries, logged `pack_queue_s`/`pack_exec_s`/`effort_used` on round records, and resolved `run_dir:run.log` in either `run_dir` or `run_dir.parent` while preserving the path jail. Verified: 36/36 `test_run_suite.py` tests + 3/3 isolated clean-`/tmp` AssertionError fault kills (`PRISTINE_AGAIN: GREEN`).
- **Filed Proposal (`paper/PROPOSALS/word-stores-to-byte-ensures.md`):** Compares Option 1 (contract-aware `storeByteMode`) vs Option 2 (bounded `wroteW` fallback in `filled`) for aligned constant `.u32`/`.u64` stores into byte-list `ensures` (root cause of 6 `place_error` rounds including two Round-5 final cells across `x25519` and `zstd_frame_decode`). Held pending review under the Proposal-First Rule (`Core.lean = +0`, `verify2-rs = +0`).

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:arith_need_entail_aff55f56` | `arith_need_entail` | 9 (3) | `fixed` | `6d895a8` — Mixed cluster: Haiku arm64 prompt R3-R5 wrote zero-filled x25519 placeholder; Astra x86_64 selfload R5 hit function-exit |
| `cluster:place_error_84632a61` | `place_error` | 4 (3) | `fixed` | `6d895a8` — Haiku R5 stubs either returned without writing x25519 output or wrote Huffman zeros in a loop with no writes clause. Add |
| `cluster:output_token_limit_625e8a61` | `output_token_limit` | 7 (2) | `fixed` | `794b769` — All 7 Haiku truncations spent all 32,768 completion tokens on reasoning with no code emitted. Added --effort-by-model CL |
| `cluster:spec_depth_limit_b4753884` | `spec_depth_limit` | 5 (2) | `model_limit` | Astra and Sol prompt zstd_frame_decode R4-R5 opened nested XXH64 tail and avalanche specs past DEEP=8 instead of factori |
| `cluster:place_error_b8872801` | `place_error` | 2 (2) | `proposal` | `paper/PROPOSALS/word-stores-to-byte-ensures.md` — Both R5 arm64 selfload cells (x25519 and zstd_frame_decode) wrote aligned constant out.u64 stores into byte-list ensures |
| `cluster:arith_need_entail_dcd6530b` | `arith_need_entail` | 7 (1) | `fixed` | `6d895a8` — Prover bug in prove.py derive_divmod Step 1: non-unit single-variable rows (18*v51 - 2^64 >= 0) were skipped and lb[v] > |
| `cluster:arith_need_entail_48d288d1` | `arith_need_entail` | 3 (1) | `model_limit` | Haiku arm64 selfload Huffman R2/R5 and Astra R2 omitted branch narrowing on 2-bit block/header kind (0..3 <= 1) before e |
| `cluster:arith_need_entail_de59c504` | `arith_need_entail` | 2 (1) | `fixed` | `6d895a8` — Astra x86_64 prompt Huffman R3/R5 make_widths lacked weight-count bound while ode_tool.py highlighted other matching spe |
| `cluster:arith_need_entail_ec85253f` | `arith_need_entail` | 2 (1) | `model_limit` | Sol x86_64 selfload frame decode R3/R5 checked q <= sn without isolating the last-block blks_pack return equality in a c |
| `cluster:compile_or_parse_error_049ab0de` | `compile_or_parse_error` | 2 (1) | `model_limit` | Deliberate scalar language limit: Haiku arm64 selfload X25519 R2/R5 multiplied two runtime scalar variables; compiler al |
| `cluster:spec_fact_form_ca6c0952` | `spec_fact_form` | 2 (1) | `fixed` | `6d895a8` — Astra arm64 selfload Huffman R5 and Sol x86_64 prompt R4 wrote inequalities directly against a spec def call (Core.lean  |
| `cluster:arith_need_compare_3a012f12` | `arith_need_compare` | 1 (1) | `model_limit` | Sol arm64 prompt X25519 R5 add_fe left a 1-bit carry selector split (v134 == 1 vs < 1) open across 267 inequalities at n |
| `cluster:arith_need_compare_987bdc62` | `arith_need_compare` | 1 (1) | `model_limit` | Sol x86_64 prompt Huffman R5 tree_info failed loop back-edge comparison preservation across 241 inequalities on weight-m |
| `cluster:arith_need_compare_bd2f9f23` | `arith_need_compare` | 1 (1) | `model_limit` | Astra x86_64 selfload Huffman R5 build_tab kept sel (0..3) branching inside loop so return context knew only 0..3; split |
| `cluster:arith_need_compare_bff69336` | `arith_need_compare` | 1 (1) | `model_limit` | Sol x86_64 selfload X25519 R5 normalize left carry bit comparison (v183 vs 1) open across 424 inequalities at pack exit; |
| `cluster:arith_need_entail_0e97b4c2` | `arith_need_entail` | 1 (1) | `model_limit` | Sol arm64 selfload frame decode R5 block_kind used (b0 >> 1) & 3 against spec ((b0 + 256*b1 + 65536*b2) / 2) % 4 creatin |
| `cluster:arith_need_entail_2278aa4f` | `arith_need_entail` | 1 (1) | `model_limit` | Astra arm64 prompt Huffman R5 rank_table loop lacked weight-count positivity invariant (n > 0) across 316 inequalities;  |
| `cluster:arith_need_entail_2a6bbc24` | `arith_need_entail` | 1 (1) | `model_limit` | Astra arm64 prompt frame decode R5 checksum_full while-loop lacked sn >= b + 3 block-header extent guard in loop maintai |
| `cluster:arith_need_entail_3e7db01b` | `arith_need_entail` | 1 (1) | `model_limit` | Sol arm64 prompt frame decode R5 checksum_byte1 omitted sn >= 8 frame-header precondition before calling hash_step_byte; |
| `cluster:arith_need_entail_65daad4f` | `arith_need_entail` | 1 (1) | `model_limit` | Sol arm64 prompt Huffman R5 build_symbols nested while-loop lacked tight byte-index bound in maintains across 357 inequa |
| `cluster:arith_need_entail_9a150e0a` | `arith_need_entail` | 1 (1) | `model_limit` | Astra arm64 prompt X25519 R5 zrhs tail call to plusw omitted intermediate carry-combination bound across 396 inequalitie |
| `cluster:arith_need_entail_bc615273` | `arith_need_entail` | 1 (1) | `model_limit` | Sol arm64 selfload Huffman R5 called a power helper guaranteeing <= 2048 at a site requiring <= 1024; tightening the hel |
| `cluster:arith_need_entail_ec3721c9` | `arith_need_entail` | 1 (1) | `model_limit` | Sol x86_64 prompt X25519 R5 reduced_pack repeated byte store lacked final reduced-limb byte equality across 482 inequali |
| `cluster:place_error_c7e88c1b` | `place_error` | 1 (1) | `deferred` | Sol x86_64 selfload Huffman R5 stored dst[0] before a runtime loop; Core.lean clears single-byte writes at loop generali |
| `cluster:prover_fast_fail_23d78de2` | `prover_fast_fail` | 1 (1) | `model_limit` | Haiku arm64 selfload frame decode R5 expanded 256-way guarded byte writes inside a runtime scan (1,979 branch/select sit |
| `cluster:reg_alloc_no_free_reg_a12abb4f` | `reg_alloc_no_free_reg` | 1 (1) | `fixed` | `6d895a8` — Haiku x86_64 prompt frame decode R5 hit genuine x86_64 register pressure, and hl_alloc.py emitted invalid self-spill syn |
| `cluster:spec_need_open_5959991b` | `spec_need_open` | 1 (1) | `model_limit` | Astra x86_64 prompt X25519 R5 ladder exceeded the deterministic arithmetic step budget across 52 branch/select splits an |
| `cluster:stack_budget_exceeded_cbe03f1f` | `stack_budget_exceeded` | 1 (1) | `model_limit` | Correct stack-budget rejection: Haiku x86_64 selfload frame decode R5 wrote explicit stack 64 on helpers needing 96-128  |
| `cluster:arith_need_entail_043465df` | `arith_need_entail` | 3 (0) | `fixed` | `6d895a8` — Astra x86_64 frame decode R2-R4 zero-fill loop omitted valid == spec.frame_valid(src, sn) (self-repaired in passing R5), |
| `cluster:arith_need_entail_0f36a604` | `arith_need_entail` | 3 (0) | `model_limit` | Literal false termination obligation (-1 >= 0): Haiku frame decode R3-R4 set done without advancing p on stop paths desp |
| `cluster:arith_need_entail_d7adf2bb` | `arith_need_entail` | 3 (0) | `fixed` | `6d895a8` — Astra X25519 R3 carry-fed overflow bound (2*v0 + v1 <= 2^64 - 1) stemmed from the same derive_divmod Step 1 non-unit sin |
| `cluster:place_error_0e2f73d3` | `place_error` | 3 (0) | `model_limit` | Haiku arm64 selfload frame decode R1/R2/R4 attempted dynamic-index stores tmp[i] into a local stack buf; local stack buf |
| `cluster:place_error_20cc06e0` | `place_error` | 3 (0) | `proposal` | `paper/PROPOSALS/word-stores-to-byte-ensures.md` — Sol X25519 R2-R3 wrote aligned wide stores into byte-list output dst and hit the same storeByteMode vs filled byte-0 gap |
| `cluster:arith_need_entail_7f763ed2` | `arith_need_entail` | 2 (0) | `model_limit` | Astra arm64 Huffman R1-R2 guarded sn >= 3 instead of sn >= 4 before reading 4-byte header fields; genuine missing source |
| `cluster:arith_need_entail_8975c11e` | `arith_need_entail` | 2 (0) | `model_limit` | Astra x86_64 selfload R2 and Sol x86_64 prompt R1 Huffman read src[p] with only p <= n established instead of p < n; gen |
| `cluster:arith_need_entail_a81a8653` | `arith_need_entail` | 2 (0) | `model_limit` | Astra arm64 X25519 R2 normalize select branch omitted subtraction bound v0 >= v1 on intermediate round; resolved in subs |
| `cluster:no_candidate_1bb6891c` | `no_candidate` | 2 (0) | `model_limit` | Haiku submitted 2 prose-only replies without any .ode block; existing no_candidate gate caught both cleanly before pack  |
| `cluster:other_50374ab3` | `other` | 1 (0) | `fixed` | `794b769` — Sole other round in Crucible 13 (Astra x86_64 selfload frame decode R3): callee decoded_len both wrote bytes and returne |
| `surge:place_error` | `place_error` | 19 (0) | `proposal` | `paper/PROPOSALS/word-stores-to-byte-ensures.md` — place_error surged 5 -> 19 (+14) vs Crucible 12 primarily because models adopted aligned out.u64 stores highlighted in C |
| `surge:arith_need_entail` | `arith_need_entail` | 71 (0) | `fixed` | `6d895a8` — arith_need_entail rose 61 -> 71 (+10) vs Crucible 12 due to downstream progression after -19 drops in parse/reg_alloc/un |

### Automated Smell Hits
- `call_buf_not_words`: 3 files
- `spec_depth_limit`: 8 files
