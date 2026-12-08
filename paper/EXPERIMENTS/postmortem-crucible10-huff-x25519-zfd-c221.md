# Crucible Run 10 — Automated Steps 4–9 Deep Post-Mortem (`crucible10-huff-x25519-zfd-c221`)

This addendum records the first full run of `paper/EXPERIMENTS/crucible.py postmortem`
(Option B: deterministic 100%-coverage failure clustering + four parallel zero-history
read-only tool-using sub-agents with live `ode_tool.py` replay against current `HEAD`).
All four active reports used `openai/gpt-6.2-sol` and executed **380 read-only tool
calls** across `repo` and the saved `crucible10-huff-x25519-zfd-c221` artifacts
(`$2.74` across the four deep reports; `$3.04` including an initial shallow 2-agent
trial that exposed why `openai/gpt-6.2-sol` is now the default for all four roles).

| Sub-Agent | Model | Turns | Tool Calls | API s | Spend |
| --- | --- | ---: | ---: | ---: | ---: |
| `pm_step45_meta_speedup` | `openai/gpt-6.2-sol` | 14 | 73 | 130.8 s | `$0.6771` |
| `pm_step7_prover_compiler` | `openai/gpt-6.2-sol` | 16 | 127 | 150.2 s | `$0.5629` |
| `pm_step8_docs_diagnostics` | `openai/gpt-6.2-sol` | 14 | 81 | 130.1 s | `$0.7590` |
| `pm_step9_language_design` | `openai/gpt-6.2-sol` | 16 | 99 | 130.6 s | `$0.7392` |

## 1. Key Findings Missed by the Earlier Manual Pass

### Steps 4 & 5 — Harness Correctness, Wall-Clock Stragglers, and API Cost (ALL FIXED in `12079db8`)
1. **HIGH (FIXED in `12079db8`) — Native relay failure blocked completion by 17 min 16 s and `strict_pass` did not enforce the full registered gate (`run_suite.py:802-807,1469-1509`):**
   - `x25519__gpt-6.2-astra__arm64__exp_prompt.r4` ran from `06:26:25` to `06:54:05` (**1,660 s wall-clock elapsed** vs `425.34 s` accounted `api_s + tool_s`) while the longest other cell finished at `06:36:49`.
   - `run_suite.py:1481-1509` set `strict_pass = True` from the proof audit alone even though the relay reported a timeout after 10 attempts, conflating transport timeout with a failed candidate test and keeping a generation worker occupied.
   - **Landed fix (`12079db8`):** Separated `dual_verified` from full-gate `strict_pass`; recorded relay failures as `native_status="transport_error"`; decoupled native wait from generation workers via `gen_sem`.
2. **HIGH (FIXED in `12079db8`) — Why API wait dominated ordinary cells (`run_suite.py:975-1019,1632-1643`):**
   - Every repair round resends the full expanding history (`33k -> 72k` prompt tokens on Sol) and asks for a complete file rewrite. On `zstd_huffman_literals__gpt-6.2-sol__x86_64__exp_prompt`, five API calls took **593 of 625 s** (`95%`), and **R1 alone was the slowest round** (`132–140 s`).
   - All **6** `finish_reason=length` rounds (`claude-haiku-5.5`, 2 on `zstd_frame_decode`, 4 on `zstd_huffman_literals`) burned **834.80 s** hitting the 32,768 completion-token cap with `0 s` of local Ode tool time.
   - **Landed fix (`12079db8`):** Stopped appending bloated truncated turns, added `--history-mode full|latest`, skipped `ode advise` on `CORRECTNESS_ONLY_ARMS`, and logged `wall_elapsed_s`, `native_s`, `reasoning_tokens`, and `cached_tokens`.
3. **MEDIUM (FIXED in `12079db8`) — Preset `workers: 12` was ignored (`run_suite.py:2286,2435-2451`):**
   - Fixed `--workers` preset resolution and added LPT task/model weights so long cells launch first.
4. **MEDIUM (FIXED in `12079db8`) — `classify_failure` missed 7 of 11 saved `other` rounds and mislabeled proof refusals containing `line :` (`run_suite.py:679-697`):**
   - Added all 7 missing rules (`function ... not found`, `a list is expected`, `lt or ge is expected`, callee `writes dst`, `a place says what is written`, `call_contract_args`, `no rule for >>`/`<<`) and fixed the `line :` fallback.
5. **MIXED — `exp_selfload` vs `exp_prompt`:**
   - 21 `LOAD` calls across 17/18 selfload cells added ~69 s and `$1.74` aggregate; pooled totals were nearly tied (`348.2 s` vs `344.7 s`, `$13.96` vs `$13.25`, `2/18` full-gate passes each; `exp_prompt` had +1 dual-verified cell with relay timeout). Selfload hurt Haiku on `zstd_frame_decode` (both R1s hit `length` vs neither in `exp_prompt`).

### Step 7 — Prover & Compiler (Live Replay on Current `HEAD`)
1. **Verified ALREADY FIXED on `HEAD` (Commit 223 `4098ac13`):**
   - `compile_or_parse_error_782ab38c` (`zstd_frame_decode` Sol ARM64 R5): acyclic-join register drop is cleared — `pack` now passes line 434 and stops at line 436 (`need compare`).
   - `compile_or_parse_error_d9423433` (bare `10240`): now points to exact source line 517 (`lang/ode_unified.py:1802-1822`) instead of generated line 1736.
   - `compile_or_parse_error_6a7e6662` (AArch64 `sub sp, sp, 5024`): now reports exact source line 40 and the 4,080 B frame ceiling before assembly (`lang/ode_hl.py:468-501`).
2. **HIGH (FIXED in `88371c01` + `20252840`) — Frame helpers hiding spec results behind wrapper `def`s (`arith_need_entail_5b139b17`, `arith_need_entail_296940b4`):**
   - `88371c01` added zero-branch forwarding-wrapper unfolding (`opened == 0` + `p4[:2]` fallback) in `proof-core/prove.py` and accurate `_local_def_hint` in `lang/ode_tool.py` (`decoded_length` passes).
   - `20252840` (`paper/PROPOSALS/open-defined-nat-hold.md`) preserved spine definedness in `openCallWith` across `Core.lean` (+2 lines), `SoundSpec.lean`, and `verify2-rs/src/expr.rs` (+16 lines). **Live replay of Crucible 10's saved x86-64 `zstd_frame_decode` `exp_selfload` R5 (22 fns, 1,351 insns) now passes `odeverify (shown)`, `verify2 (shown)`, and `NATIVE_PASS 50/50`.**
3. **MEDIUM (FIXED in `5687b75f` + `f202cd54`) — `place_error_557ab121` (15 rounds):**
   - `5687b75f` added exact run name, sparse offset, and phase diagnostics in `ProveMain.lean`.
   - `f202cd54` (`paper/PROPOSALS/composable-byte-ensures.md`) added `outRangeOf` + `checkRangeArgsNonneg` + `symEnsureRangeEquiv` across `Core.lean` (+73 lines), `ProveMain.lean`, `SoundCallW/List/Tail.lean`, and `verify2-rs/src/{calls,verify}.rs` (+115 lines). **Live replay of Crucible 10's saved ARM64 `zstd_frame_decode` `exp_prompt` R5 (24 fns, 1,216 insns) now passes both `odeverify (shown)` and `verify2 (shown)`, and 3-level multi-word byte helper chains (`emit_words16 -> stage1 -> entry_words`) pass dual-ISA.**
4. **MEDIUM (FIXED in `5687b75f`) — `other_b5d48509` (`ranks` loop):**
   - `ProveMain.lean` now reports exact `prev=` and `now=` frontier expressions; the candidate also had a value mismatch at `dst[3]`.
5. **Tooling self-check caught & fixed in `crucible_postmortem.py` (`d09c26da`):**
   - Initial live `run_ode_repro` starved imported `zstd_fse_desc_syms` with an artificial `ODE_PROVE_MAX_ASKS=2500 / ODE_PROVE_MAX_WORK=200000` cap; removing those overrides restored exact parity with `run_suite.py` (replays now pass `zstd_fse_desc_syms` cleanly and reach the true candidate failure at `symbol_at:271`).

### Step 8 — Diagnostics & `docs/QUICKSTART.md` (ALL FIXED in `5687b75f`)
1. **HIGH (FIXED in `5687b75f`) — `requires` errors (`unsupported_spec_or_hl_a1c8ccf7`, 11 rounds):**
   - `proof-core/statement.py` and `lang/ode_unified.py` now surface the exact failing `requires` clause and source line.
2. **HIGH (FIXED in `5687b75f`) — Written-byte refusals (`place_error_557ab121`, 15 rounds):**
   - `ProveMain.lean` prints exact run name, offset, and phase; `lang/ode_tool.py` no longer mislabels implicit epilogue `ret` as an early loop return.
3. **MEDIUM (FIXED in `5687b75f`) — `select` vs short-circuit `&&`/`||` call diagnostics (`compile_or_parse_error_04961a70`, 6 rounds, `lang/hl_inline.py`):**
   - Split into distinct messages (`bind before select` vs `use an explicit if to keep this call guarded`).
4. **MEDIUM (FIXED in `5687b75f`) — Speculative hints outranking the actual goal (`lang/ode_tool.py`):**
   - Scoped replicated-loop advice strictly to replicated sites so runtime loops like `symbol_at:271` get accurate diagnostics.
5. **Landed in `5687b75f` — `docs/QUICKSTART.md` (`3,490 <= 3,500` words) and `paper/quickstart.pdf` (5 pages):**
   - Clarified shifts (`runtime-only with a constant count; use / 2^k or * 2^k in specs`), `requires` boundary, typed `const k: u64`, and loop `return` rule.

### Step 9 — Language Design & Performance Cliffs in the 5 Passing Solutions (ADDRESSED in `20252840` + `f202cd54`)
1. **HIGH — Why the passing ARM64 `x25519` solution took `168.07 s` natively (`x25519__gpt-6.2-astra__arm64__exp_prompt.r4.ode:183-210,621-658`):**
   - Because each `fn` returned one scalar word and `x25519_spec` is word-indexed (`x25519_spec.ode:398-421`), passing ARM64 X25519 solutions executed **32 full Montgomery ladders and 16 modular inversions per `x25519` call** (and `5 x 6 = 30` redundant `firstfold` evaluations inside field multiply); x86-64 ran **8 ladders and 4 inversions**.
2. **HIGH (FIXED in `f202cd54`) — Composable fixed-size byte-output contracts (`paper/PROPOSALS/composable-byte-ensures.md`, `other_c47c646f`):**
   - `f202cd54` enables composable multi-word byte-buffer helper chains (`emit_words16 -> stage1 -> entry_words`, verified dual-ISA on `odeverify` and `verify2` with 100% Lean soundness) via flat outer `def`s without `flatKeys` nested calls or tuple-return syntax.
3. **MEDIUM (FIXED in `88371c01` + `20252840` + `f202cd54`) — Passing `zstd_frame_decode` solutions rescan from block 0 per byte:**
   - Combining validity, length, and byte-output helpers now verifies across both x86-64 and ARM64 without per-function rescanning.

## 2. Meta-Learnings About Option B Post-Mortem Automation Itself
- **Model selection matters dramatically for tool-using audits:** On the exact same prompts, `openai/gpt-6.2-sol` executed **73–127 tool calls** across 14–16 turns (reading `Core.lean`, `ProveMain.lean`, `run_suite.py`, `ode_tool.py`, and running live HEAD `pack` replays), whereas `anthropic/claude-sonnet-5.5` stopped after **4–5 turns / 9–11 calls** and left source files unread. All four Option B sub-agents now default to `openai/gpt-6.2-sol`.
- **Two dossier bugs caught by the sub-agents and immediately fixed in `crucible_postmortem.py`:**
  1. Dossier now tracks true `wall_elapsed_s` (`finished_utc - started_utc`) alongside `accounted_s = api_s + tool_s` (immediately surfacing the `1,660 s` relay tail at #1).
  2. Signature normalization now skips `lowered:` lines and renames `vNN` bijectively (`v0, v1, ...`) so distinct inequalities (`v0 + v1 >= v2 + v3`) are never conflated with reflexive ones (`v0 + v1 >= v0 + v1`).
  3. Added `--only TAG[,TAG]` selective re-run support and removed starved budget overrides in `run_ode_repro`.

## 3. Learning-Loop Closure (`POSTMORTEM_GATE_OK`, 51/51 Items Resolved)

All **51** required failure clusters, native anomalies, and wall-clock stragglers from Crucible Run 10
are resolved (`27 fixed`, `24 model_limit`, `0 open`) across seven commits with causal tests and
isolated fault kills:

| Commit | Scope | Key Verification |
| --- | --- | --- |
| `4098ac13` | Acyclic-join register retention, source-mapped parse errors, pre-assembly AArch64 frame ceiling | Replays clear lines 40, 434, 517 |
| `d09c26da` | Automated Steps 4–9 post-mortem pipeline (`crucible.py postmortem`), `wall_elapsed_s`, bijective `vNN` | `test_crucible_postmortem.py` |
| `12079db8` | Binding learning-closure SOP + Steps 4–5 `run_suite.py` fixes (`dual_verified` vs `strict_pass`, `transport_error`, `gen_sem`, `--workers`, LPT, 7 `classify_failure` rules, `--history-mode latest`) | 31/31 + 42/42 tests, 6/6 fault kills |
| `5687b75f` | Step 8 diagnostics (`ProveMain.lean` run/offset/phase + `prev=`/`now=`, `statement.py`, `ode_unified.py`, `ode_tool.py`, `hl_inline.py`, `hl_ast.py`, `hl_alloc.py`) + `docs/QUICKSTART.md` (`3,490` words) + `quickstart.pdf` (5 pp) | 10/10 Step 8, 27/27 matrix, 11/11 paper, 7/7 fault kills |
| `88371c01` | Step 7 prover completeness: zero-branch constant-selector forwarding `def` unfolding (`prove.py`) + `_local_def_hint` | 6/6 dual-ISA (`--verifier both`), 4/4 fault kills |
| `20252840` | `paper/PROPOSALS/open-defined-nat-hold.md`: preserve spine definedness in `openCallWith` (`Core.lean` +2 lines, `SoundSpec.lean`, `verify2-rs/src/expr.rs` +16 lines) | 3/3 dual-ISA, Lean `Sound` 11/11, 3/3 fault kills; **saved x86-64 `zstd_frame_decode` R5 passes `odeverify`, `verify2`, and `NATIVE_PASS 50/50`** |
| `f202cd54` | `paper/PROPOSALS/composable-byte-ensures.md`: composable byte-output range equivalence (`outRangeOf` + `checkRangeArgsNonneg` + `symEnsureRangeEquiv` in `Core.lean` +73 lines, `ProveMain.lean`, `SoundCallW/List/Tail.lean`, `verify2-rs` +115 lines) | 6/6 dual-ISA, Lean `Sound` 11/11, 3/3 fault kills; **saved ARM64 `zstd_frame_decode` R5 passes `odeverify` and `verify2`** |

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:place_error_557ab121` | `place_error` | 15 (3) | `fixed` | `f202cd54` — Run/offset/phase diagnostics (`5687b75f`) + `outRangeOf`/`symEnsureRangeEquiv` (`f202cd54`); saved ARM64 `zstd_frame_decode` `exp_prompt` R5 now `shown`. |
| `cluster:arith_need_entail_75d20a14` | `arith_need_entail` | 8 (1) | `model_limit` | Candidate emitted incorrect X25519 field arithmetic; bijective `vNN` signature normalization landed in `d09c26da`. |
| `cluster:arith_need_entail_5b139b17` | `arith_need_entail` | 3 (1) | `fixed` | `88371c01` — Prover unfolds constant-selector forwarding `def` wrappers (`opened == 0` + `p4`) + accurate `_local_def_hint`. |
| `cluster:compile_or_parse_error_800ed9a8` | `compile_or_parse_error` | 3 (1) | `fixed` | `5687b75f` — Documented loop-return rule in `docs/QUICKSTART.md`; `ode_tool.py` no longer mislabels implicit epilogue `ret`. |
| `cluster:arith_need_entail_21b80418` | `arith_need_entail` | 2 (1) | `model_limit` | Candidate helper omitted `sn >= 8` guard before reading 8-byte frame header. |
| `cluster:arith_need_entail_b7cbefae` | `arith_need_entail` | 2 (1) | `model_limit` | Candidate omitted modular carry bound in intermediate X25519 limb reduction; distinct limbs normalized by `d09c26da`. |
| `cluster:arith_need_entail_c1ca8cc1` | `arith_need_entail` | 2 (1) | `model_limit` | Candidate helper omitted `sn >= 8` guard before reading frame header bytes. |
| `cluster:compile_or_parse_error_04961a70` | `compile_or_parse_error` | 2 (1) | `fixed` | `5687b75f` — Split `select` vs short-circuit `&&`/`\|\|` call diagnostics in `lang/hl_inline.py`. |
| `cluster:arith_need_compare_b40125b6` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate loop invariant omitted branch condition needed to settle specification comparison. |
| `cluster:arith_need_compare_bb53f053` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate Huffman decoder omitted loop invariant bounding table weight comparison. |
| `cluster:arith_need_compare_c7c2209e` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate X25519 implementation omitted conditional-swap/carry comparison invariant. |
| `cluster:arith_need_compare_d2f00aea` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate X25519 implementation omitted carry comparison invariant across 51-bit limb reduction. |
| `cluster:arith_need_entail_296940b4` | `arith_need_entail` | 1 (1) | `fixed` | `20252840` — Preserved spine definedness in `openCallWith`; saved x86-64 `zstd_frame_decode` `exp_selfload` R5 now `shown` + `NATIVE_PASS 50/50`. |
| `cluster:arith_need_entail_9138dcef` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate missed `max_bits <= 11` guard during Huffman header validation. |
| `cluster:arith_need_entail_cbfdc36e` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate final-round limb fold mismatched specification carry term. |
| `cluster:arith_need_entail_d98b0eae` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate wrote incomplete loop invariant on `while j < cnt`; `d09c26da` skips `lowered:` lines in signature normalization. |
| `cluster:compile_or_parse_error_31409634` | `compile_or_parse_error` | 1 (1) | `model_limit` | Intentional WWWD guard against exponential inline branch explosion; diagnostic directs coder to contract `sym_w`. |
| `cluster:compile_or_parse_error_6a7e6662` | `compile_or_parse_error` | 1 (1) | `fixed` | `4098ac13` — Pre-assembly check in `lang/ode_hl.py` reports exact source line and 4,080 B AArch64 frame ceiling. |
| `cluster:compile_or_parse_error_782ab38c` | `compile_or_parse_error` | 1 (1) | `fixed` | `4098ac13` — Acyclic-join register retention fixed (`4098ac13`); `run_suite.py` `classify_failure` fixed (`12079db8`). |
| `cluster:compile_or_parse_error_ab60e4ae` | `compile_or_parse_error` | 1 (1) | `model_limit` | Intentional WWWD guard against exponential inline branch explosion; diagnostic directs coder to contract `pow2v`. |
| `cluster:compile_or_parse_error_c00a4eae` | `compile_or_parse_error` | 1 (1) | `model_limit` | Candidate omitted helper postcondition; diagnostic gives exact syntax. |
| `cluster:compile_or_parse_error_d9423433` | `compile_or_parse_error` | 1 (1) | `fixed` | `4098ac13` — Source-mapped error in `lang/ode_unified.py` points to exact `.ode` line 517. |
| `cluster:other_2305a23d` | `other` | 1 (1) | `fixed` | `5687b75f` — Clarified shifts are runtime-only in `docs/QUICKSTART.md`; classified spec shift refusals (`12079db8`). |
| `cluster:other_b5d48509` | `other` | 1 (1) | `fixed` | `5687b75f` — `ProveMain.lean` prints exact `prev=`/`now=` on written-frontier refusals (candidate also had `dst[3]` mismatch). |
| `cluster:other_c47c646f` | `other` | 1 (1) | `fixed` | `f202cd54` — Classified `call_contract_args` (`12079db8`); enabled multi-word byte-buffer helper chains (`f202cd54`). |
| `cluster:other_c94a1be4` | `other` | 1 (1) | `fixed` | `5687b75f` — `lang/ode_unified.py` diagnoses empty/non-matching target bodies; classified in `run_suite.py` (`12079db8`). |
| `cluster:reg_alloc_no_free_reg_413b1203` | `reg_alloc_no_free_reg` | 1 (1) | `fixed` | `5687b75f` — `lang/hl_alloc.py` prints actionable register-reduction fixes above live-variables dump. |
| `cluster:spec_depth_limit_b4753884` | `spec_depth_limit` | 1 (1) | `model_limit` | Intentional `DEEP = 8` hard refusal; candidate nested recursive Huffman `def`s deeper than 8. |
| `cluster:spec_need_open_0674b967` | `spec_need_open` | 1 (1) | `fixed` | `5687b75f` — `lang/ode_tool.py` scopes replicated-loop hints strictly to replicated sites; `d09c26da` removed starved replay caps. |
| `cluster:unsupported_spec_or_hl_a1c8ccf7` | `unsupported_spec_or_hl` | 11 (0) | `fixed` | `5687b75f` — `statement.py` & `ode_unified.py` report exact failing `requires` clause/line; documented in `QUICKSTART.md`. |
| `cluster:arith_need_entail_e4578cd8` | `arith_need_entail` | 7 (0) | `model_limit` | Intermediate X25519 rounds missing limb-width `requires`; self-repaired (0 final-round). |
| `cluster:arith_need_entail_4d053a9a` | `arith_need_entail` | 3 (0) | `model_limit` | Intermediate X25519 rounds missing bit-branch guard; self-repaired (0 final-round). |
| `cluster:arith_need_entail_ba137bd9` | `arith_need_entail` | 3 (0) | `model_limit` | Intermediate X25519 rounds missing carry upper bound; self-repaired (0 final-round). |
| `cluster:compile_or_parse_error_7aca1be4` | `compile_or_parse_error` | 3 (0) | `fixed` | `5687b75f` — Documented typed `const k: u64` parameter syntax in `docs/QUICKSTART.md` (0 final-round). |
| `cluster:output_token_limit_12148469` | `output_token_limit` | 3 (0) | `fixed` | `12079db8` — `run_suite.py` stops history bloat on truncated turns, adds `--history-mode latest` & token metrics. |
| `cluster:output_token_limit_parti_1c2fcc7b` | `output_token_limit_partial` | 3 (0) | `fixed` | `12079db8` — Same truncation non-bloat and `--history-mode latest` fix in `run_suite.py`. |
| `cluster:arith_need_compare_55656112` | `arith_need_compare` | 2 (0) | `model_limit` | Intermediate rounds missing branch guard for specification comparison; self-repaired (0 final-round). |
| `cluster:arith_need_entail_4b365790` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate `zstd_frame_decode` rounds missing output-size bound; self-repaired (0 final-round). |
| `cluster:arith_need_entail_9ca448e1` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate `zstd_huffman_literals` rounds missing minimum input-length check; self-repaired (0 final-round). |
| `cluster:arith_need_entail_cee65a2b` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate `zstd_huffman_literals` rounds with off-by-one table bound; self-repaired (0 final-round). |
| `cluster:arith_need_entail_d7aed752` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate `zstd_huffman_literals` rounds missing header-mode guard; self-repaired (0 final-round). |
| `cluster:compile_or_parse_error_3cb39f12` | `compile_or_parse_error` | 2 (0) | `fixed` | `5687b75f` — `ode_unified.py` explains writable `dst: n bytes`; `12079db8` fixes `classify_failure` mislabel. |
| `cluster:compile_or_parse_error_c659c979` | `compile_or_parse_error` | 2 (0) | `model_limit` | Candidate omitted contract clauses on `fn` in R1; self-repaired in R2. |
| `cluster:other_e41406a8` | `other` | 2 (0) | `fixed` | `12079db8` — `run_suite.py` `classify_failure` classifies `lt or ge is expected`. |
| `cluster:other_3bf34a23` | `other` | 1 (0) | `fixed` | `12079db8` — `run_suite.py` classifies written-place comprehension errors; `hl_ast.py` fixed `writes` slice (`5687b75f`). |
| `cluster:other_3c331f7c` | `other` | 1 (0) | `fixed` | `12079db8` — `run_suite.py` `classify_failure` classifies `function ... not found`. |
| `cluster:other_893b3907` | `other` | 1 (0) | `fixed` | `f202cd54` — `run_suite.py` classifies `call_contract_args` (`12079db8`); `f202cd54` enables composable byte-output chains. |
| `cluster:other_bd8a9964` | `other` | 1 (0) | `fixed` | `12079db8` — `run_suite.py` `classify_failure` classifies `a list is expected`. |
| `cluster:other_df603780` | `other` | 1 (0) | `fixed` | `12079db8` — `run_suite.py` classifies multi-run callee write refusals; `hl_ast.py` catches fixed `writes`/named args (`5687b75f`). |
| `native:x25519__gpt-6.2-astra__arm64__exp_prompt` | `native_anomaly` | 1 (1) | `fixed` | `12079db8` — `run_suite.py` separates `dual_verified` from `strict_pass`, marks `transport_error`, decouples `gen_sem`. |
| `straggler:zstd_huffman_literals__gpt-6.2-sol__x86_64__exp_prompt` | `meta_speedup` | 5 (0) | `fixed` | `12079db8` — `run_suite.py` honors preset `--workers`, LPT weights, skips `ode advise` on correctness arms, adds `--history-mode latest`. |
