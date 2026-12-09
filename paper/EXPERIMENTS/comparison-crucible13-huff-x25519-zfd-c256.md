# Ode Crucible Run 13 — Controlled Learning-Closure & Proposal A/B Report (`crucible13-huff-x25519-zfd-c256`)

- **Date (UTC):** 2026-12-09 21:01 UTC
- **Run ID:** `crucible13-huff-x25519-zfd-c256`
- **Pre-Registration:** `paper/EXPERIMENTS/prereg-crucible13-huff-x25519-zfd-c256.md` (Commit 257 `912c97d4ae583f1089583b78566d955626955f21`)
- **Verbatim Results:** `paper/EXPERIMENTS/results-crucible13-huff-x25519-zfd-c256.json` & `.md`
- **Post-Mortem Archive:** `paper/EXPERIMENTS/postmortem-crucible13-huff-x25519-zfd-c256.md` (`POSTMORTEM_GATE_OK`, **40/40 resolved**, 0 open)
- **Baseline:** Crucible 12 (`paper/EXPERIMENTS/results-crucible12-huff-x25519-zfd-c247.json`, 5/36 strict passes, `$26.93`, 20.1 min)

## Executive Summary & Pre-Registered Hypothesis Verdicts

Crucible 13 reran the exact 36-cell Crucible 12 matrix (`zstd_huffman_literals`, `x25519`, `zstd_frame_decode` × `gpt-6.2-astra`, `gpt-6.2-sol`, `claude-haiku-5.5` × `x86_64`, `arm64` × `exp_prompt`, `exp_selfload`) on Commits 249–256 (Crucible 12 learning closure + `prefix-plus-tail-ensures` + zero-verifier-cost multi-word `buf` proof reuse + synchronized Quickstart docs).

| Metric | Crucible 12 (`c247`) | Crucible 13 (`c256`) | Delta | Hypothesis Verdict |
| --- | ---: | ---: | ---: | --- |
| Strict dual-verified + native passes | 5/36 (13.9%) | **1/36 (2.8%)** | **-4** | **H2 falsified** (0/5 C12 passes regressed on HEAD replay; drop driven by Quickstart wide-store shift into `place_error` + single-sample variance) |
| `exp_selfload` strict passes | 4/18 (22.2%) | **1/18 (5.6%)** | -3 | `exp_selfload` still beat `exp_prompt` (0/18) and ran faster on 12/18 pairs (376.8 s vs 431.4 s) |
| `exp_selfload` opposite-ISA loads | 0/18 | **0/18** | 0 | **H3 confirmed** (zero opposite-ISA loads, zero parity divergences, zero native transport errors) |
| `exp_selfload` zero-file loads (Astra+Sol / All) | 0/12 / 3/18 | **2/12 / 4/18** | +2 / +1 | **H3 partial** (2 Astra frame cells skipped `LOAD`; the sole passing cell was one of them) |
| Haiku tail elimination / total suite wall time | 20.1 min (5.2m Haiku tail) | **22.7 min (0m Haiku tail)** | +2.6 min | **H1 partial** (all 12 Haiku cells finished before 19.8 min; external Sol API wait jumped `+85.2%`, 244.5 s -> 452.8 s/cell) |
| `spec_unsupported_op` / `other` failure rounds | 8 / 5 | **1 / 1** (0 `other` after `794b769`) | **-7 / -4** | **H1 confirmed on diagnostics** (0 `lt or ge` probe-pollution hits; sole `other` reclassified to `call_write_contract`) |
| Suite API spend | `$26.93` | `$27.27` | `+$0.34` | Within `$45.00` cap |

### Paired Baseline Delta (`Crucible 12 -> Crucible 13`)

- **FAIL -> PASS flip (+1):**
  - `zstd_frame_decode` `gpt-6.2-astra` `x86_64` `exp_selfload` (R5, `$1.34`, 23 fns, 1,125 insns, 3,795 B, `odeverify=shown`, `ode-verify2=shown`, `NATIVE_PASS 50/50`).
- **PASS -> FAIL flips (-5, all 5 saved Crucible 12 sources still pack and verify `shown` on HEAD with `ODE_PROOF_CACHE=0`):**
  - `x25519` `gpt-6.2-astra` `arm64` `exp_selfload`: `['arith_need_entail' x4, 'passed']` -> `['arith_need_entail' x4, 'place_error']` (wrote 4 aligned `out.u64` stores into byte-list `ensures`, hitting `storeByteMode` vs `filled`).
  - `x25519` `gpt-6.2-astra` `x86_64` `exp_selfload`: `['arith_need_entail' x4, 'passed']` -> `['arith_need_entail' x5]`.
  - `zstd_frame_decode` `gpt-6.2-astra` `x86_64` `exp_prompt`: `[..., 'passed']` -> `[..., 'spec_depth_limit', 'spec_depth_limit']` (buffered XXH64 checksum hit `DEEP=8` at final join).
  - `zstd_frame_decode` `gpt-6.2-sol` `arm64` `exp_selfload`: `[..., 'passed']` -> `[..., 'arith_need_entail']` (`block_kind` `(b0 >> 1) & 3` vs 3-byte division).
  - `zstd_frame_decode` `gpt-6.2-sol` `x86_64` `exp_selfload`: `[..., 'passed']` -> `[..., 'arith_need_entail']` (`blks_pack` last-block summary).

| Failure / Round Category | Crucible 12 (`c247`) | Crucible 13 (`c256`) | Delta | Explanation |
| --- | ---: | ---: | ---: | --- |
| `place_error` | 5 | **19** | **+14** | Models adopted Quickstart wide stores (`out.u64`) into byte-list `ensures` (6 rounds incl. 2 R5 final cells) plus Haiku empty/loop stubs; tracked in `paper/PROPOSALS/word-stores-to-byte-ensures.md`. |
| `arith_need_entail` | 61 | **71** | **+10** | Downstream shift after `-19` parse/reg-alloc/probe-pollution drops plus 7 X25519 `fold()` rounds blocked by `derive_divmod` Step 1 skipping `|a| > 1` rows (fixed in `6d895a8`). |
| `reg_alloc_no_free_reg` | 24 | **17** | **-7** | Commit 249 primary-error stripping stopped secondary register errors from hiding earlier compile/stack failures. |
| `spec_unsupported_op` | 8 | **1** | **-7** | Commit 250 eliminated all 7 `lt or ge is expected` probe-pollution hits. |
| `compile_or_parse_error` | 22 | **17** | **-5** | Commit 250 `is_hl_body` / `instruction_word` guards and targeted `:=` hints reduced parse failures. |
| `other` | 5 | **1** | **-4** | Dropped to 1 mixed byte-write + scalar-return call (reclassified to `call_write_contract` in `794b769` -> 0 remaining). |
| `passed` | 5 | **1** | **-4** | Net -4 strict passes; 5/5 C12 passing sources still verify `shown` on HEAD (`ODE_PROOF_CACHE=0`). |
| `arith_need_compare` | 20 | **23** | **+3** | Conditional carry-bit (`add_fe`/`normalize`) and Huffman `sel` mode comparisons. |
| `concrete_counterexample` | 2 | **0** | **-2** | Zero concrete probe failures. |
| `spec_need_open` | 0 | **2** | **+2** | Deterministic search-step cap on large X25519 ladder contexts. |
| `output_token_limit` | 7 | **7** | **0** | All 7 were Haiku spending 32,768 tokens on reasoning with zero code emitted (retry step-down added in `794b769`). |
| `spec_depth_limit` | 8 | **8** | **0** | Nested XXH64 stripe/tail/avalanche definitions opened inline past `DEEP=8`. |

---

## Layer 1 — Meta: Setup, Spend, Concurrency & Self-Loaded Experience (Steps 1–5)

- **Steps 1–2 (Fresh-Context Bug & Two-Way Wirth 2A/2B Audits, `$0.6456`):** Ran 6 zero-history auditors over `b2ebe0de..aea9a72`. Refuted a false-positive Rust `filled_bytes` claim, caught a real `ODE_PROOF_CACHE=0` prover regression on `test_26_v15_bug_fixes` (`_drain_need_same`/`_iter_held_matches`/`t carry` discarding repairable `refused: at the ...` replies), and fixed all 4 Step 2 doc overlaps in Commit 256 (`d1475bfe`, 59/59 tests + 3/3 AssertionError fault kills).
- **Step 3 (Pre-Registration & Execution, `$27.27`):** Pre-registered in Commit 257 (`912c97d4`); passed **6/6** `--dry-run --no-ref-cache` reference controls on Linux x86-64 and Apple Silicon `MAP_JIT` (`50/50`, `56/56`, `26/26`, dual-verified). Executed 36/36 cells cleanly (`177` rounds, `EXIT_CODE=0`, zero retries).
- **Step 4 (Harness & Post-Mortem Bugs Fixed in Commit 259 `794b769f`):**
  1. Classified `writes a run of bytes for its caller and does more` into `call_write_contract`, closing Crucible 13's sole `other` round (`other_50374ab3`).
  2. Moved `a list is expected` from `spec_unsupported_op` into `spec_fact_form`.
  3. Resolved `run_dir:run.log` in either `run_dir` or `run_dir.parent` inside `crucible_postmortem.py` (preserving the path jail) and added a `run.log` availability flag to the dossier manifest so Step 4–5 audits always see dispatch and preflight logs.
- **Step 5 (Speedup, LPT Scheduling & `exp_selfload` Outcome):**
  - Raising Haiku's LPT weight (`30 -> 46`) eliminated the Haiku-only tail completely: all 12 Haiku cells finished before `19.8 min` (log line 218 of 246), and Haiku's mean API wait fell `289.0 s -> 267.8 s` (`-7.3%`). Total suite wall time rose `20.1 min -> 22.7 min` solely because external OpenRouter API wait rose **`+32.7%`** across the suite (`261.4 s -> 346.8 s/cell`), led by `gpt-6.2-sol` (`244.5 s -> 452.8 s/cell`, `+85.2%`) and `gpt-6.2-astra` (`250.7 s -> 319.9 s/cell`, `+27.6%`). Mean Ode tool time remained flat (`55.0 s -> 57.3 s/cell`).
  - All 7 Haiku truncations (`output_token_limit_625e8a61`, `1,016.8 s` aggregate API time) spent all 32,768 completion tokens on reasoning with zero code emitted. Commit 259 (`794b769f`) added `--effort-by-model` (`model=effort,...`), automatic `effort` step-down (`high -> medium -> low`) on reasoning-only length retries, and explicit `pack_queue_s` / `pack_exec_s` / `effort_used` round telemetry.
  - `exp_selfload` again beat `exp_prompt` (`1/18` vs `0/18`, faster on `12/18` pairs, `376.8 s` vs `431.4 s` mean, `$13.19` vs `$14.09`), with `0/18` opposite-ISA loads. However, the sole passing cell loaded `[]` files, indicating smaller initial prompts helped independently of loading examples.

---

## Layer 2 — Ode Toolchain Behavior: Verifiers, Compiler, Prover & Docs (Steps 6–8)

- **Step 6 (Ode Verifiers — Zero Soundness Bugs, Full Parity, Zero Changes):**
  - Both Lean 4 `odeverify` and standalone Rust `ode-verify2` agreed 100% across all 6 reference controls and the passing candidate bundle (`1/1` `shown`, `NATIVE_PASS 50/50`). All 5 Crucible 12 passing bundles were replayed on HEAD with `ODE_PROOF_CACHE=0` and still pass `pack` + `audit` (`5/5` `shown`), proving zero completeness regression in the verifier or prover. `Core.lean` and `verify2-rs` remain as-is pending review of `paper/PROPOSALS/word-stores-to-byte-ensures.md`.
- **Step 7 (Prover, Parser & Allocator Bugs Fixed in Commit 258 `6d895a82`):**
  1. **`proof-core/prove.py:derive_divmod` Step 1 (`arith_need_entail_dcd6530b` & `d7adf2bb`, 10 rounds!):** Step 1 scanned single-variable inequalities only when `|a| == 1` and omitted an immediate `lb[v] > ub[v]` contradiction check, so `18*v51 - 2^64 >= 0` (`a = 18`) was dropped during X25519 `fold()` carry proof search. Normalizing `|a| > 1` rows (`nf = norm(f + f)`) and checking `lb[v] > ub[v]` immediately cleared `fold()` on **3/3** saved X25519 R1 files (Astra arm64 prompt, Astra arm64 selfload, Sol arm64 selfload).
  2. **`kcheck/ode.py` contextual `kind`:** Treating `"kind"` as a keyword globally rejected valid runtime parameters/variables named `kind` (`zstd_huffman_literals` Astra R1 on both ISAs); restricting `kind` to top-level `kind NAME: KIND` declarations allows `kind` everywhere in specs and `writes`.
  3. **`lang/hl_alloc.py` & `lang/ode_hl.py` (`reg_alloc_no_free_reg_a12abb4f`):** Excluded compiler-generated `__call_*` temporaries from invalid self-spill declarations (`result of pay_at(...)`) and labeled partial spill checks honestly (`trial:`) so the allocator never overclaims full feasibility.
  4. **`lang/ode_unified.py` early signature checks:** Rejected misplaced parameter keywords (`writes` inside parameter lists) and variable-length writable byte outputs (`out: n bytes`) directly at the `fn` signature line instead of emitting late downstream proof errors.
- **Step 8 (Diagnostics & Quickstart — Landed in Commit 258 `6d895a82`):**
  - Made `lang/ode_tool.py`'s `ensures-return` byte-coverage diagnostic phase-aware: distinguishes aligned word-mode stores (`out.u64`/`out.u32` recorded in `wroteW`), missing stores (stub returns), and loop bodies missing `writes`.
  - Added variable-overlap filtering to `need below` spec-line matching (eliminating false matches that only shared a constant like `0`), added an implicit-`ret` function-exit site note so `ensures` failures no longer look like store-line failures, printed the exact offending `maintains` clause on `spec_fact_form`, and added a named-`def` list hint on `"a list is expected"`.
  - Tightened `docs/QUICKSTART.md` (`3,491/3,500` words), rebuilt `paper/quickstart.typ` and `paper/quickstart.pdf` (5 pages, 0 layout flags), and refreshed `paper/facts.json` (`test_paper.py` 11/11 GREEN).

---

## Layer 3 — Ode Language Learnings & Step 9 Residual Failure RCA

1. **Primary Root Cause of Crucible 13's `place_error` Surge (`Core.lean:2741-2747` `storeByteMode` vs `filled`):** Highlighting multi-word `buf` + `.u64` stores in Commit 255's Quickstart nudged models to write straight-line aligned `out.u64(0..24)` stores directly into byte-list `ensures out = bytes_fn(...)` (`place_error_b8872801` + `place_error_20cc06e0`, 6 rounds including **two Round-5 final arm64 self-load cells** on `x25519` and `zstd_frame_decode`). When offset `c % 4 == 0` with no prior 1-byte store or active `writes` range, `storeByteMode` routes the store to `s.wroteW`, whereas `filled` inspects only `s.wrote` — refusing byte 0 even though all 32 bytes were written! Filed `paper/PROPOSALS/word-stores-to-byte-ensures.md` comparing Option 1 (contract-aware `storeByteMode`) and Option 2 (bounded `wroteW` fallback in `filled`) before touching either verifier.
2. **Passing-code recomputation tax persists:** The sole passing `zstd_frame_decode` solution (`23 fns`, `1,125 insns`, `3,795 B`) still calls `raw_byte` 256 times for output emission and `2n` times across two `inspect_frame` checksum passes. A single-scan buffered implementation failed only on XXH64 `DEEP=8` (`spec_depth_limit_b4753884`), showing that proving phase-boundary equalities via contracted helpers (`finish1`/`finish4`/`finish8`) unlocks buffered single-pass decoding with zero verifier growth.
3. **Model limitations (`25/40` dispositions):** Haiku remained `0/12` (`0/48` across C10–C13), spending 32k tokens on reasoning without emitting code (7 rounds) or writing zero-fill stubs. Residual Astra/Sol failures split across conditional carry/selector comparisons (`arith_need_compare`), missing loop-invariant guards, and inline XXH64 `DEEP=8` nesting.

---

## Step 10 — Learning-Closure Gate (`POSTMORTEM_GATE_OK`, 40/40 Resolved)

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

---

## Step 11 — Automated 2D Models × Tasks Scoreboard (Crucibles 1–13)

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `claude-haiku-5.5` | `gpt-6.2-astra` | `gpt-6.2-sol` | `qwen4-max` | All models |
| --- | --- | :---: | :---: | :---: | :---: | ---: |
| Crucible 1 (c166) | `chacha20_poly1305` | — | — | 🟥🟥🟥🟥 ($0.388 · 169.5s api · 26.5s ode) | 🟥🟥🟥🟥 ($0.327 · 625.4s api · 0.0s ode) | **0/8** ($0.357 · 397.5s api · 13.2s ode) |
| Crucible 2 (c170) | `chacha20_poly1305` | — | — | 🟥🟥🟥🟥 ($0.502 · 229.6s api · 91.5s ode) | 🟥🟥🟥🟥 ($0.383 · 779.4s api · 4.4s ode) | **0/8** ($0.442 · 504.5s api · 48.0s ode) |
| Crucible 3 (c175) | `chacha20_poly1305` | — | — | 🟥🟥🟥🟥 ($0.566 · 260.9s api · 119.2s ode) | 🟥🟥🟥🟥 ($0.302 · 654.7s api · 0.0s ode) | **0/8** ($0.434 · 457.8s api · 59.6s ode) |
| Crucible 4 (c178) | `chacha20_poly1305` | — | — | 🟥🟥🟥🟥 ($0.396 · 188.5s api · 41.0s ode) | 🟥🟥🟥🟥 ($0.146 · 125.4s api · 19.7s ode) | **0/8** ($0.271 · 157.0s api · 30.3s ode) |
| Crucible 5 (c183) | `chacha20_poly1305` | — | 🟥🟥🟥🟥 ($1.318 · 204.7s api · 171.4s ode) | 🟥🟥🟥🟥 ($0.468 · 275.6s api · 66.2s ode) | 🟥🟥🟥🟥 ($0.157 · 147.7s api · 43.8s ode) | **0/12** ($0.647 · 209.3s api · 93.8s ode) |
| Crucible 6 (c196) | `chacha20_poly1305` | — | 🟩🟥🟩🟩 ($1.217 · 168.6s api · 105.6s ode) | 🟥🟥🟥🟥 ($0.364 · 185.4s api · 62.1s ode) | 🟥🟥🟥🟥 ($0.135 · 93.2s api · 33.2s ode) | **3/12** ($0.572 · 149.1s api · 67.0s ode) |
| Crucible 7 (c203) | `chacha20_poly1305` | — | 🟥🟥🟥🟥 ($1.497 · 169.3s api · 75.2s ode) | 🟥🟥🟥🟥 ($0.393 · 211.9s api · 59.2s ode) | 🟥🟥🟥🟥 ($0.133 · 113.2s api · 52.1s ode) | **0/12** ($0.674 · 164.8s api · 62.1s ode) |
| Crucible 7 (c203) | `zstd_frame_decode` | — | 🟥🟥🟥🟥 ($1.325 · 151.0s api · 28.3s ode) | 🟥🟥🟥🟥 ($0.433 · 216.6s api · 25.1s ode) | 🟥🟥🟥🟥 ($0.103 · 83.9s api · 2.5s ode) | **0/12** ($0.620 · 150.5s api · 18.6s ode) |
| Crucible 8 (c209) | `chacha20_poly1305` | — | 🟩🟩🟩🟥 ($1.061 · 173.2s api · 96.2s ode) | 🟥🟥🟥🟥 ($0.523 · 338.5s api · 39.4s ode) | 🟥🟥🟥🟥 ($0.116 · 102.9s api · 10.4s ode) | **3/12** ($0.567 · 204.9s api · 48.7s ode) |
| Crucible 8 (c209) | `zstd_compressed_block` | — | 🟩🟩🟩🟥 ($1.601 · 289.5s api · 41.4s ode) | 🟩🟩🟩🟥 ($0.546 · 272.9s api · 49.0s ode) | 🟥🟥🟥🟥 ($0.236 · 253.3s api · 9.4s ode) | **6/12** ($0.795 · 271.9s api · 33.3s ode) |
| Crucible 8 (c209) | `zstd_frame_decode` | — | 🟥🟥🟥🟩 ($1.241 · 222.0s api · 16.3s ode) | 🟥🟩🟥🟥 ($0.426 · 226.8s api · 22.1s ode) | 🟥🟥🟥🟥 ($0.110 · 103.3s api · 12.1s ode) | **2/12** ($0.593 · 184.0s api · 16.8s ode) |
| Crucible 9 (c214) | `x25519` | — | 🟥🟥🟥🟥 ($1.746 · 330.6s api · 63.4s ode) | 🟥🟥🟥🟥 ($0.545 · 402.9s api · 73.3s ode) | 🟥🟥🟥🟥 ($0.230 · 231.9s api · 4.6s ode) | **0/12** ($0.840 · 321.8s api · 47.1s ode) |
| Crucible 9 (c214) | `zstd_compressed_block` | — | 🟩🟩🟩🟩 ($1.282 · 221.5s api · 43.5s ode) | 🟩🟥🟥🟥 ($0.628 · 289.6s api · 49.3s ode) | 🟥🟥🟥🟥 ($0.208 · 195.9s api · 6.9s ode) | **5/12** ($0.706 · 235.7s api · 33.2s ode) |
| Crucible 9 (c214) | `zstd_frame_decode` | — | 🟥🟥🟥🟥 ($1.239 · 165.5s api · 21.3s ode) | 🟥🟩🟥🟥 ($0.390 · 243.5s api · 34.6s ode) | 🟥🟥🟥🟥 ($0.122 · 104.8s api · 8.0s ode) | **1/12** ($0.584 · 171.3s api · 21.3s ode) |
| Crucible 10 (c221) | `x25519` | 🟥🟥🟥🟥 ($0.018 · 75.0s api · 74.2s ode) | 🟩🟩🟩🟥 ($1.887 · 361.0s api · 95.3s ode) | 🟥🟥🟥🟥 ($0.562 · 387.6s api · 46.5s ode) | — | **3/12** ($0.822 · 274.5s api · 72.0s ode) |
| Crucible 10 (c221) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.047 · 286.0s api · 9.5s ode) | 🟥🟥🟩🟥 ($1.387 · 308.3s api · 20.6s ode) | 🟥🟥🟥🟩 ($0.415 · 223.6s api · 23.6s ode) | — | **2/12** ($0.616 · 272.6s api · 17.9s ode) |
| Crucible 10 (c221) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.048 · 292.9s api · 13.1s ode) | 🟥🟥🟥🟥 ($1.822 · 303.9s api · 64.2s ode) | 🟥🟥🟥🟥 ($0.617 · 498.6s api · 34.5s ode) | — | **0/12** ($0.829 · 365.1s api · 37.3s ode) |
| Crucible 11 (c239) | `x25519` | 🟥🟥🟥🟥 ($0.034 · 195.8s api · 23.7s ode) | 🟩🟥🟥🟥 ($1.839 · 205.8s api · 166.0s ode) | 🟥🟥🟥🟥 ($0.610 · 489.4s api · 65.3s ode) | — | **1/12** ($0.828 · 297.0s api · 85.0s ode) |
| Crucible 11 (c239) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.045 · 265.3s api · 7.4s ode) | 🟥🟥🟩🟥 ($1.349 · 166.7s api · 31.2s ode) | 🟥🟥🟥🟥 ($0.453 · 249.2s api · 25.7s ode) | — | **1/12** ($0.616 · 227.1s api · 21.4s ode) |
| Crucible 11 (c239) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.045 · 268.2s api · 11.7s ode) | 🟥🟥🟥🟥 ($1.792 · 205.6s api · 54.4s ode) | 🟥🟥🟥🟥 ($0.582 · 469.7s api · 41.3s ode) | — | **0/12** ($0.807 · 314.5s api · 35.8s ode) |
| Crucible 12 (c247) | `x25519` | 🟥🟥🟥🟥 ($0.033 · 177.4s api · 54.2s ode) | 🟥🟩🟥🟩 ($1.939 · 258.3s api · 112.2s ode) | 🟥🟥🟥🟥 ($0.575 · 267.5s api · 159.0s ode) | — | **2/12** ($0.849 · 234.4s api · 108.5s ode) |
| Crucible 12 (c247) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.051 · 322.9s api · 5.5s ode) | 🟥🟥🟩🟥 ($1.339 · 209.4s api · 28.9s ode) | 🟥🟩🟥🟩 ($0.391 · 191.6s api · 27.0s ode) | — | **3/12** ($0.594 · 241.3s api · 20.5s ode) |
| Crucible 12 (c247) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.056 · 366.8s api · 12.4s ode) | 🟥🟥🟥🟥 ($1.794 · 284.4s api · 46.8s ode) | 🟥🟥🟥🟥 ($0.555 · 274.4s api · 49.3s ode) | — | **0/12** ($0.802 · 308.6s api · 36.1s ode) |
| Crucible 13 (c256) | `x25519` | 🟥🟥🟥🟥 ($0.034 · 204.4s api · 47.4s ode) | 🟥🟥🟥🟥 ($1.838 · 346.6s api · 203.8s ode) | 🟥🟥🟥🟥 ($0.588 · 475.6s api · 95.3s ode) | — | **0/12** ($0.820 · 342.2s api · 115.5s ode) |
| Crucible 13 (c256) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.054 · 348.3s api · 11.1s ode) | 🟥🟥🟥🟩 ($1.321 · 246.5s api · 28.8s ode) | 🟥🟥🟥🟥 ($0.487 · 403.3s api · 27.8s ode) | — | **1/12** ($0.621 · 332.7s api · 22.6s ode) |
| Crucible 13 (c256) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.038 · 250.7s api · 8.2s ode) | 🟥🟥🟥🟥 ($1.884 · 366.4s api · 47.1s ode) | 🟥🟥🟥🟥 ($0.573 · 479.6s api · 45.7s ode) | — | **0/12** ($0.832 · 365.6s api · 33.7s ode) |
| **All Crucibles** | **All tasks** | **0/48** ($0.042 · 254.5s api · 23.2s ode; tot $2.01) | **24/88** ($1.533 · 243.6s api · 71.0s ode; tot $134.88) | **9/104** ($0.499 · 304.7s api · 53.8s ode; tot $51.90) | **0/56** ($0.194 · 258.2s api · 14.8s ode; tot $10.84) | **33/296** ($0.674; tot $199.63) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Crucible 1 (c166) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.388 | 169.5 s | 26.5 s | **196.0 s** | $1.55 |
| Crucible 1 (c166) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.327 | 625.4 s | 0.0 s | **625.4 s** | $1.31 |
| **Crucible 1 (c166)** | **All models** | — | **0/8 (0.0%)** | **$0.357** | **397.5 s** | **13.2 s** | **410.7 s** | **$2.86** |
| Crucible 2 (c170) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.502 | 229.6 s | 91.5 s | **321.1 s** | $2.01 |
| Crucible 2 (c170) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.383 | 779.4 s | 4.4 s | **783.8 s** | $1.53 |
| **Crucible 2 (c170)** | **All models** | — | **0/8 (0.0%)** | **$0.442** | **504.5 s** | **48.0 s** | **552.5 s** | **$3.54** |
| Crucible 3 (c175) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.566 | 260.9 s | 119.2 s | **380.1 s** | $2.26 |
| Crucible 3 (c175) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.302 | 654.7 s | 0.0 s | **654.7 s** | $1.21 |
| **Crucible 3 (c175)** | **All models** | — | **0/8 (0.0%)** | **$0.434** | **457.8 s** | **59.6 s** | **517.4 s** | **$3.47** |
| Crucible 4 (c178) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.396 | 188.5 s | 41.0 s | **229.5 s** | $1.59 |
| Crucible 4 (c178) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.146 | 125.4 s | 19.7 s | **145.1 s** | $0.59 |
| **Crucible 4 (c178)** | **All models** | — | **0/8 (0.0%)** | **$0.271** | **157.0 s** | **30.3 s** | **187.3 s** | **$2.17** |
| Crucible 5 (c183) | `gpt-6.2-astra` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $1.318 | 204.7 s | 171.4 s | **376.1 s** | $5.27 |
| Crucible 5 (c183) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.468 | 275.6 s | 66.2 s | **341.8 s** | $1.87 |
| Crucible 5 (c183) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.157 | 147.7 s | 43.8 s | **191.6 s** | $0.63 |
| **Crucible 5 (c183)** | **All models** | — | **0/12 (0.0%)** | **$0.647** | **209.3 s** | **93.8 s** | **303.1 s** | **$7.77** |
| Crucible 6 (c196) | `gpt-6.2-astra` | 🟩🟥🟩🟩 | 3/4 (75.0%) | $1.217 | 168.6 s | 105.6 s | **274.2 s** | $4.87 |
| Crucible 6 (c196) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.364 | 185.4 s | 62.1 s | **247.4 s** | $1.46 |
| Crucible 6 (c196) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.135 | 93.2 s | 33.2 s | **126.4 s** | $0.54 |
| **Crucible 6 (c196)** | **All models** | — | **3/12 (25.0%)** | **$0.572** | **149.1 s** | **67.0 s** | **216.0 s** | **$6.87** |
| Crucible 7 (c203) | `gpt-6.2-astra` | 🟥🟥🟥🟥🟥🟥🟥🟥 | 0/8 (0.0%) | $1.411 | 160.1 s | 51.7 s | **211.8 s** | $11.29 |
| Crucible 7 (c203) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥 | 0/8 (0.0%) | $0.413 | 214.3 s | 42.2 s | **256.4 s** | $3.30 |
| Crucible 7 (c203) | `qwen4-max` | 🟥🟥🟥🟥🟥🟥🟥🟥 | 0/8 (0.0%) | $0.118 | 98.6 s | 27.3 s | **125.9 s** | $0.94 |
| **Crucible 7 (c203)** | **All models** | — | **0/24 (0.0%)** | **$0.647** | **157.7 s** | **40.4 s** | **198.1 s** | **$15.53** |
| Crucible 8 (c209) | `gpt-6.2-astra` | 🟩🟩🟥🟩🟩🟥🟩🟩🟥🟥🟥🟩 | 7/12 (58.3%) | $1.301 | 228.2 s | 51.3 s | **279.6 s** | $15.61 |
| Crucible 8 (c209) | `gpt-6.2-sol` | 🟥🟩🟥🟥🟩🟩🟥🟩🟥🟥🟥🟥 | 4/12 (33.3%) | $0.498 | 279.4 s | 36.8 s | **316.2 s** | $5.98 |
| Crucible 8 (c209) | `qwen4-max` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.154 | 153.2 s | 10.6 s | **163.8 s** | $1.85 |
| **Crucible 8 (c209)** | **All models** | — | **11/36 (30.6%)** | **$0.651** | **220.3 s** | **32.9 s** | **253.2 s** | **$23.45** |
| Crucible 9 (c214) | `gpt-6.2-astra` | 🟥🟩🟥🟥🟩🟥🟥🟩🟥🟥🟩🟥 | 4/12 (33.3%) | $1.422 | 239.2 s | 42.7 s | **281.9 s** | $17.07 |
| Crucible 9 (c214) | `gpt-6.2-sol` | 🟥🟩🟥🟥🟥🟩🟥🟥🟥🟥🟥🟥 | 2/12 (16.7%) | $0.521 | 312.0 s | 52.4 s | **364.4 s** | $6.25 |
| Crucible 9 (c214) | `qwen4-max` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.187 | 177.5 s | 6.5 s | **184.0 s** | $2.24 |
| **Crucible 9 (c214)** | **All models** | — | **6/36 (16.7%)** | **$0.710** | **242.9 s** | **33.9 s** | **276.8 s** | **$25.56** |
| Crucible 10 (c221) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.037 | 218.0 s | 32.3 s | **250.3 s** | $0.45 |
| Crucible 10 (c221) | `gpt-6.2-astra` | 🟩🟥🟥🟩🟥🟥🟩🟩🟥🟥🟥🟥 | 4/12 (33.3%) | $1.699 | 324.4 s | 60.0 s | **384.4 s** | $20.39 |
| Crucible 10 (c221) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟩🟥 | 1/12 (8.3%) | $0.531 | 369.9 s | 34.9 s | **404.8 s** | $6.38 |
| **Crucible 10 (c221)** | **All models** | — | **5/36 (13.9%)** | **$0.756** | **304.1 s** | **42.4 s** | **346.5 s** | **$27.21** |
| Crucible 11 (c239) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.041 | 243.1 s | 14.3 s | **257.4 s** | $0.50 |
| Crucible 11 (c239) | `gpt-6.2-astra` | 🟩🟥🟥🟥🟥🟥🟥🟩🟥🟥🟥🟥 | 2/12 (16.7%) | $1.660 | 192.7 s | 83.9 s | **276.5 s** | $19.92 |
| Crucible 11 (c239) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.548 | 402.8 s | 44.1 s | **446.9 s** | $6.58 |
| **Crucible 11 (c239)** | **All models** | — | **2/36 (5.6%)** | **$0.750** | **279.5 s** | **47.4 s** | **326.9 s** | **$27.00** |
| Crucible 12 (c247) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.046 | 289.0 s | 24.1 s | **313.1 s** | $0.56 |
| Crucible 12 (c247) | `gpt-6.2-astra` | 🟥🟥🟥🟩🟥🟥🟥🟩🟥🟩🟥🟥 | 3/12 (25.0%) | $1.691 | 250.7 s | 62.6 s | **313.3 s** | $20.29 |
| Crucible 12 (c247) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟩🟥🟥🟥🟥🟥🟩🟥 | 2/12 (16.7%) | $0.507 | 244.5 s | 78.5 s | **323.0 s** | $6.08 |
| **Crucible 12 (c247)** | **All models** | — | **5/36 (13.9%)** | **$0.748** | **261.4 s** | **55.0 s** | **316.5 s** | **$26.93** |
| Crucible 13 (c256) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.042 | 267.8 s | 22.2 s | **290.0 s** | $0.51 |
| Crucible 13 (c256) | `gpt-6.2-astra` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟩🟥 | 1/12 (8.3%) | $1.681 | 319.9 s | 93.3 s | **413.1 s** | $20.17 |
| Crucible 13 (c256) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.549 | 452.8 s | 56.3 s | **509.1 s** | $6.59 |
| **Crucible 13 (c256)** | **All models** | — | **1/36 (2.8%)** | **$0.758** | **346.8 s** | **57.3 s** | **404.1 s** | **$27.27** |

### Crucible 13 (c256) — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.043 | 283.9 s | 111.8 s | **395.7 s** |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.049 | 308.8 s | 7.2 s | **316.0 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.024 | 114.4 s | 23.7 s | **138.1 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.021 | 110.7 s | 46.7 s | **157.4 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.825 | 353.3 s | 304.7 s | **658.0 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $2.011 | 394.4 s | 195.6 s | **590.0 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.769 | 320.6 s | 172.2 s | **492.7 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.748 | 318.1 s | 142.8 s | **460.9 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.616 | 516.1 s | 164.8 s | **680.9 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.533 | 429.2 s | 55.5 s | **484.7 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.663 | 544.4 s | 76.0 s | **620.5 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.538 | 412.6 s | 84.8 s | **497.4 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.061 | 384.9 s | 9.4 s | **394.3 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.046 | 296.2 s | 20.0 s | **316.2 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.054 | 353.1 s | 5.4 s | **358.4 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.055 | 359.3 s | 9.5 s | **368.8 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.285 | 239.7 s | 27.4 s | **267.1 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.338 | 262.0 s | 32.1 s | **294.1 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.327 | 234.4 s | 23.1 s | **257.5 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟩 PASS | $1.336 | 250.1 s | 32.5 s | **282.6 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.529 | 461.3 s | 31.0 s | **492.2 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.448 | 374.6 s | 29.5 s | **404.1 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.549 | 455.8 s | 22.1 s | **477.9 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.423 | 321.8 s | 28.8 s | **350.6 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.039 | 287.7 s | 0.0 s | **287.7 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.032 | 199.9 s | 10.0 s | **209.9 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.043 | 238.7 s | 15.8 s | **254.5 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.041 | 276.4 s | 7.0 s | **283.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.942 | 388.4 s | 47.5 s | **435.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.675 | 325.2 s | 49.5 s | **374.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $2.149 | 419.6 s | 49.3 s | **468.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.769 | 332.5 s | 42.3 s | **374.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.626 | 545.2 s | 43.4 s | **588.6 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.482 | 400.9 s | 29.0 s | **429.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.545 | 439.3 s | 56.8 s | **496.1 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.639 | 532.9 s | 53.7 s | **586.7 s** |

---

## Cumulative Budget Accounting (2026-12-09 21:01 UTC)

- **Standing Experiment Budget:** `$877.66 / $1,600.00` spent (**`$722.34` remaining**; Crucible 13 live spend = `$27.27`).
- **Standing Fresh-Context Audit Budget:** `$68.03 / $100.00` spent (**`$31.97` remaining**; Crucible 13 Steps 1–2 = `$0.6456`, Crucible 13 4-agent post-mortem = `$2.5149`).
- **Recommended Next Step (awaiting direction):** Review `paper/PROPOSALS/word-stores-to-byte-ensures.md` (Option 1 vs Option 2 for aligned `.u32`/`.u64` stores into byte-list `ensures`), then decide whether to (a) land the chosen verifier option + replay the two blocked Round-5 cells before Crucible 14, or (b) run a matched Haiku `--effort-by-model` low-effort + compact-prompt pilot.
