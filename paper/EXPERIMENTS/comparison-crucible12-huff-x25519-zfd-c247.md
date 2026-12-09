# Ode Crucible Run 12 — Controlled Meta-Process A/B Report (`crucible12-huff-x25519-zfd-c247`)

- **Date (UTC):** 2026-12-09 06:33 UTC
- **Run ID:** `crucible12-huff-x25519-zfd-c247`
- **Pre-Registration:** `paper/EXPERIMENTS/prereg-crucible12-huff-x25519-zfd-c247.md` (Commit 248 `b2ebe0de8373ba855169f7dd0c5609775ad01eb1`)
- **Verbatim Results:** `paper/EXPERIMENTS/results-crucible12-huff-x25519-zfd-c247.json` & `.md`
- **Post-Mortem Archive:** `paper/EXPERIMENTS/postmortem-crucible12-huff-x25519-zfd-c247.md` (`POSTMORTEM_GATE_OK`, **43/43 resolved**, 0 open)
- **Baseline:** Crucible 11 (`paper/EXPERIMENTS/results-crucible11-huff-x25519-zfd-c239.json`, 2/36 strict passes, `$27.00`, 19.1 min)

## Executive Summary & Pre-Registered Hypothesis Verdicts

Crucible 12 reran the exact 36-cell Crucible 11 matrix (`zstd_huffman_literals`, `x25519`, `zstd_frame_decode` × `gpt-6.2-astra`, `gpt-6.2-sol`, `claude-haiku-5.5` × `x86_64`, `arm64` × `exp_prompt`, `exp_selfload`) to measure our improved meta-process (`history_mode="latest"`, target-ISA filtered experience views + batched single-turn `LOAD`, strict native and `no_candidate` gates, exact classifiers, and Commits 241–247).

| Metric | Crucible 11 (`c239`) | Crucible 12 (`c247`) | Delta | Hypothesis Verdict |
| --- | ---: | ---: | ---: | --- |
| Strict dual-verified + native passes | 2/36 (5.6%) | **5/36 (13.9%)** | **+3 (+150%)** | **H3 confirmed** (0 parity divergences, 0 transport errors) |
| `exp_selfload` strict passes | 0/18 (0.0%) | **4/18 (22.2%)** | **+4** | **H2 confirmed** (beat `exp_prompt` 1/18 and ran faster on 13/18 pairs) |
| `exp_selfload` opposite-ISA loads | 6/18 | **0/18** | **-6 (-100%)** | **H2 confirmed** |
| `exp_selfload` zero-file loads (Astra+Sol / All) | 3/12 / 4/18 | **0/12 / 3/18** | **-3 / -1** | **H2 partial** (0 on Astra+Sol; 3 on Haiku) |
| `gpt-6.2-sol` mean API latency | 402.8 s/cell | **244.5 s/cell** | **-39.3%** | **H1 confirmed on Sol** (`R5` prompts flat at 31k–38k vs ~65k) |
| Suite wall time (Astra+Sol 30/36 / All 36/36) | 19.1 min | **14.9 min / 20.1 min** | **-4.2m / +1.0m** | **H1 partial** (Haiku scheduled last caused 5.2-min tail; fixed in `9b7e8b83`) |
| `other` failure rounds | 6 | **5** (0 after `9b7e8b83`) | -1 | **H2 partial -> closed** (all 5 were local `buf` dynamic-index stores) |
| Suite API spend | `$27.00` | `$26.93` | `-$0.07` | Within `$45.00` cap |

### Paired Baseline Delta (`Crucible 11 -> Crucible 12`)

- **FAIL -> PASS flips (+4, all `exp_selfload`):**
  - `x25519` `gpt-6.2-astra` `arm64` `exp_selfload` (R5, `$1.85`, 22 fns, `NATIVE_PASS 26/26`)
  - `x25519` `gpt-6.2-astra` `x86_64` `exp_selfload` (R5, `$2.08`, 27 fns, `NATIVE_PASS 26/26`)
  - `zstd_frame_decode` `gpt-6.2-sol` `arm64` `exp_selfload` (R3, `$0.26`, 27 fns, `NATIVE_PASS 50/50`)
  - `zstd_frame_decode` `gpt-6.2-sol` `x86_64` `exp_selfload` (R5, `$0.41`, 26 fns, `NATIVE_PASS 50/50`)
- **Passing in both:** `zstd_frame_decode` `gpt-6.2-astra` `x86_64` `exp_prompt` (R5, `$1.47`, 28 fns, `NATIVE_PASS 50/50`)
- **PASS -> FAIL flip (-1):**
  - `x25519` `gpt-6.2-astra` `arm64` `exp_prompt`: `['arith_need_entail', 'arith_need_entail', 'arith_need_entail', 'arith_need_entail', 'passed']` -> `['arith_need_entail', 'arith_need_entail', 'arith_need_entail', 'arith_need_entail', 'arith_need_compare']` (conditional `invpick` tail call on R5).

| Failure / Round Category | Crucible 11 (`c239`) | Crucible 12 (`c247`) | Delta | Explanation |
| --- | ---: | ---: | ---: | --- |
| `compile_or_parse_error` | 32 | **22** | **-10** | Commit 242 diagnostics + `no_candidate` pre-`pack` gate worked. |
| `place_error` | 15 | **5** | **-10** | Commit 242 nested read-only loop `writes` carry cut place errors by 67%. |
| `reg_alloc_no_free_reg` | 14 | **24** | **+10** | Downstream shift after `-20` parse/place drops + secondary `also, in fn` masking (fixed in `9b7e8b83`). |
| `arith_need_entail` | 68 | **61** | **-7** | Fewer arithmetic stalls; more cells finished cleanly. |
| `spec_unsupported_op` | 1 | **8** | **+7** | 7 hits of `refused: lt or ge is expected` caused by `prove.py` speculative probe pollution (fixed in `0c107e52` + reclassified to `proof_step_mismatch` in `9b7e8b83`). |
| `arith_need_compare` | 15 | **20** | **+5** | Downstream progression into deeper conditional spec comparisons. |
| `no_candidate` | 0 | **3** | **+3** | New prose-only gate caught 3 Haiku non-code replies before `pack` (0s wasted). |
| `passed` | 2 | **5** | **+3** | Net +3 strict dual-verified + native passes. |
| `spec_depth_limit` | 11 | **8** | **-3** | Fewer `DEEP=8` stalls on `zstd_frame_decode`. |
| `other` | 6 | **5** | **-1** | All 5 were local `buf` dynamic-offset stores (reclassified to 0 remaining in `9b7e8b83`). |

---

## Layer 1 — Meta: Setup, Spend, Concurrency & Self-Loaded Experience (Steps 1–5)

- **Steps 1–2 (Fresh-Context Bug & Two-Way Wirth 2A/2B Audits, `$0.7767`):** Ran 6 zero-history auditors over `9d9c1c27..8c8a358c`. Fixed 6 concrete defects before running Crucible 12 in Commit 247 (`a601747a`, 3/3 AssertionError fault kills): mandatory declared `native_harness`, strict `has_ode_declaration`, deduplicated `_append_repair_turn`, arm precedence over `--experience-mode`, `--check-report` requiring `--postmortem-dir` + real headings, duplicate-suffix opposite-ISA matching, `cold_edit.py` empty-page median guard, `ode.typ` Table 1 `select` sync, and inner-loop write corruption test.
- **Step 3 (Pre-Registration & Execution, `$26.93`):** Pre-registered in Commit 248 (`b2ebe0de`); 6/6 `--dry-run --no-ref-cache` reference controls passed dual verification + native silicon (`50/50`, `56/56`, `26/26`). Executed 36/36 cells cleanly with zero retries.
- **Step 4 (Harness & Post-Mortem Bugs Fixed in Commit 249 `9b7e8b83`):**
  1. Stripped secondary `also, in fn` compiler blocks before `classify_failure` so secondary register errors never hide primary compile or stack-budget failures.
  2. Reclassified all 5 `other_6302a75e` rounds (`a write to a run given only to read`) into `place_error` (with local `buf` constant-offset hint) or `write_permission_error` -> **0 remaining `other`**.
  3. Reclassified `lt or ge is expected` into `proof_step_mismatch` and saved a 1-line `.rN.diag.txt` on truncation rounds.
  4. Omitted `run_ode_repro` from `TOOL_SCHEMAS` when disabled (eliminating the 6–10 wasted `REPRO_DISABLED` sub-agent tool errors spotted by our new outer-loop telemetry!), pinned `native_harness` + `history_mode` in `prereg`, and aligned `triage_run` parity checks.
- **Step 5 (Speedup & `exp_selfload` Outcome):**
  - `history_mode="latest"` slashed `gpt-6.2-sol` API latency by **-39.3%** (`402.8 s -> 244.5 s/cell`) and kept `R5` prompt tokens flat at `31k–38k` (vs ~65k in C11). All 5 C11 API-bound Sol stragglers vanished (only 1 proof-bound straggler remained).
  - All 30/36 Astra+Sol cells completed in **14.9 min**; total wall time hit `20.1 min` solely because static LPT weights launched Haiku last despite Haiku's 7× 32k-token truncations (`1,014 s` aggregate API time). Fixed Haiku's LPT weight (`30 -> 46`) in `9b7e8b83`.
  - Target-filtered `exp_selfload` + batched single-turn `LOAD` eliminated **100%** of opposite-ISA loads (`6/18 -> 0/18`) and **100%** of Astra+Sol zero-file loads (`3/12 -> 0/12`), lifting `exp_selfload` from **0/18 to 4/18** (`22.2%`, beating `exp_prompt`'s `1/18`) while staying faster on `13/18` pairs (`307.2 s` vs `325.7 s`).

---

## Layer 2 — Ode Toolchain Behavior: Verifiers, Compiler, Prover & Docs (Steps 6–8)

- **Step 6 (Ode Verifiers — Zero Bugs, Zero Parity Divergences):**
  - Both Lean 4 `odeverify` and standalone Rust `ode-verify2` agreed 100% across all 6 reference controls and all 5 passing candidate bundles (`5/5` `shown`, `5/5` `NATIVE_PASS`). Zero soundness defects found.
- **Step 7 (Prover & Parser Bugs Found by Replay & Fixed in Commit 250 `0c107e52`):**
  1. **`prove.py` speculative probe pollution (`spec_unsupported_op_7e388948`, 7 rounds + 2 final R5 cells!):** `Prover.ask` recorded rejected speculative `t split` probe refusals (`refused: lt or ge is expected`) into `self.deepest_said`, overwriting the real obligation AND causing `goes_on()` to abort Pass 2! Fixed by restricting `deepest_said` to actionable `need ` replies and starting `t split` at `len(proof) - 1`. Live replay confirmed `zstd_frame_decode` Astra `arm64` R5 now reaches Pass 2 and reports its real `need compare` obligation cleanly.
  2. **`hl_ast.py` `is_hl_body` & `instruction_word` false assembly classification (`compile_or_parse_error_c8f5d2b1` & `4bd7d574`):** Sol's `x25519` R5 had a multiline `join maintains` line starting with `b == spec.ladder_out(...)` which matched `_RAW_ASM_RE` (`arm64` `b`), and Haiku's `bl = bl - len` matched AArch64 `bl`. Guarded `_RAW_ASM_RE` and `instruction_word` against comparison/assignment operators (`=`, `==`, `!=`, ...); live replay confirmed Sol's `x25519` R5 now parses all 23 functions cleanly.
- **Step 8 (Diagnostics & Quickstart — Landed in Commit 250 `0c107e52`):**
  - Replaced misleading `while last < 1` advice on `lt or ge is expected` with accurate proof-item mismatch text (`ode_tool.py`), stopped `_unwritten_list_hint` from advising loop reordering when no loop exists before `return`, added targeted `use :=` diagnostics on `var q: u64 = e` and `bl = e` plus full `writes out[.. i] = f(args)` on malformed `writes` (`hl_ast.py`), and separated `no proof found` from `audit` `refused` in `docs/QUICKSTART.md` (`3,497` words, `paper/quickstart.pdf` = 5 pages, 0 layout flags, `test_paper.py` 11/11).

---

## Layer 3 — Ode Language Learnings & Step 9 Residual Failure RCA

1. **Passing-code recomputation tax remains the #1 performance / ergonomic frontier:** Both passing `x25519` programs ran 8 full 255-bit ladders and 4 inversions (down from 32/16 in C11, still 8× redundant work!), and all 3 passing `zstd_frame_decode` programs walked the block chain separately per byte for payload emission and XXH64 checksum. Piloting fixed-buffer multi-value helper contracts (Option A in `paper/PROPOSALS/packed-return-projection-bound.md`, M1=0, M2=0) is the highest-leverage next runtime step.
2. **Huffman 0/12 (`prefix-plus-tail-ensures.md`):** Sol `arm64` R5 hit `255 >= 256` again (loop prefix `[0, 255)` plus explicit byte 255 store), confirming `paper/PROPOSALS/prefix-plus-tail-ensures.md` as the narrowest verifier rule for Huffman lift.
3. **Model limitations (`32/43` dispositions):** Haiku remained `0/12` (0/36 across C10–C12) spending 32k tokens on reasoning without emitting code or writing placeholder zero loops; Astra/Sol residual failures were conditional spec selector splits (`invpick`, `treepart`), carry-chain bounds, and inline XXH64 `DEEP=8` nesting.

---

## Step 10 — Learning-Closure Gate (`POSTMORTEM_GATE_OK`, 43/43 Resolved)

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:spec_unsupported_op_7e388948` | `spec_unsupported_op` | 7 (2) | `fixed` | `0c107e52` — Speculative `t split` probes overwrote `Prover.deepest_said` with `refused: lt or ge is expected` and aborted Pass 2; re |
| `cluster:other_6302a75e` | `other` | 5 (2) | `fixed` | `9b7e8b83` — All 5 saved `other` rounds were Haiku dynamic-index writes into local stack `buf`; classified into `place_error` (local  |
| `cluster:place_error_84632a61` | `place_error` | 4 (2) | `model_limit` | Haiku loops omitted `writes` invariant altogether and wrote placeholder zeros (`TODO`); genuine incomplete candidate cod |
| `cluster:output_token_limit_12148469` | `output_token_limit` | 7 (1) | `fixed` | `9b7e8b83` — Saved 1-line `.rN.diag.txt` on truncation turns and raised Haiku LPT scheduling weight from 30 to 46 so Haiku no longer  |
| `cluster:spec_depth_limit_b4753884` | `spec_depth_limit` | 6 (1) | `model_limit` | Candidate opened nested XXH64 stripe definitions past DEEP=8 instead of factoring contracted lane/stripe helpers; all 3  |
| `cluster:arith_need_entail_aff55f56` | `arith_need_entail` | 5 (1) | `model_limit` | Haiku R5 copied zero-filled placeholder to x25519 output; genuine incomplete candidate. |
| `cluster:arith_need_entail_463fc73e` | `arith_need_entail` | 3 (1) | `proposal` | `paper/PROPOSALS/prefix-plus-tail-ensures.md` — Loop certified [0,255) prefix with explicit byte 255 store after loop; tracked in existing prefix-plus-tail ensures prop |
| `cluster:arith_need_entail_21b80418` | `arith_need_entail` | 2 (1) | `model_limit` | Candidate omitted `sn >= 8` header-size relation before entering frame output loop; source invariant omission. |
| `cluster:arith_need_entail_920aa9cf` | `arith_need_entail` | 2 (1) | `model_limit` | Candidate Huffman helper omitted non-empty weight count bound (`nw > 0`) on loop entry; source invariant omission. |
| `cluster:arith_need_compare_1a8608ed` | `arith_need_compare` | 1 (1) | `model_limit` | Astra x25519 arm64 exp_prompt R5 exported inline conditional `invpick` without splitting word selector at caller boundar |
| `cluster:arith_need_compare_2339d950` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate Huffman helper lacked branch comparison fact in 138-inequality context; source proof gap. |
| `cluster:arith_need_compare_3d9e5e20` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate x25519 helper lacked comparison guard in 217-inequality context; source proof gap. |
| `cluster:arith_need_compare_88ddf75c` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate lacked branch comparison fact in 51-inequality context; source invariant omission. |
| `cluster:arith_need_compare_ceb69b87` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate `treepart` delayed testing `which` selector past early returns while spec tests `which` first; splitting helpe |
| `cluster:arith_need_compare_f3a793a2` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate `payload_hash` reparsed frame header losing exact block-tag relation (`0..3` range only); passing Sol self-loa |
| `cluster:arith_need_compare_f6a41684` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate lacked comparison guard in 245-inequality context; source proof gap. |
| `cluster:arith_need_entail_8e7253b2` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate x25519 limb reduction omitted intermediate bound on scaled carry term; passing Astra self-load twins verify cl |
| `cluster:arith_need_entail_b64a0693` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate helper omitted loop bound in `maintains`; source invariant omission. |
| `cluster:arith_need_entail_b9b82dfa` | `arith_need_entail` | 1 (1) | `proposal` | `paper/PROPOSALS/packed-return-projection-bound.md` — Candidate lost tight bound across packed scalar return; tracked in return-projection bound proposal and fixed-buffer pil |
| `cluster:arith_need_entail_d54d94b6` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate omitted input-length guard before buffer access; source bounds omission. |
| `cluster:compile_or_parse_error_4bd7d574` | `compile_or_parse_error` | 1 (1) | `fixed` | `0c107e52` — Haiku wrote `bl = bl - len` which `instruction_word` misread as AArch64 `bl`; excluded `=` from `instruction_word` and a |
| `cluster:compile_or_parse_error_6198e3b4` | `compile_or_parse_error` | 1 (1) | `model_limit` | Intentional inline expansion guard flagged repeated branching wrapping `inline fn` without contract; compiler already di |
| `cluster:compile_or_parse_error_c8f5d2b1` | `compile_or_parse_error` | 1 (1) | `fixed` | `0c107e52` — Sol x25519 R5 multiline `join maintains` line `b == spec.ladder_out(...)` matched `_RAW_ASM_RE` AArch64 `b` branch; guar |
| `cluster:concrete_counterexample_802ff8f2` | `concrete_counterexample` | 1 (1) | `model_limit` | Genuine source bug caught by concrete probe: Haiku frame helper omitted raw-block extent guard before indexed read. |
| `cluster:concrete_counterexample_e928e41d` | `concrete_counterexample` | 1 (1) | `model_limit` | Genuine source bug caught by concrete probe: Haiku x25519 helper returned wrong word value on probe input. |
| `cluster:reg_alloc_no_free_reg_ac6f2235` | `reg_alloc_no_free_reg` | 1 (1) | `model_limit` | Real register pressure in x25519 ladder on x86_64; compiler already tested and suggested 4 exact `stack(x86_64)` placeme |
| `cluster:spec_name_scope_c3138ce0` | `spec_name_scope` | 1 (1) | `model_limit` | Candidate referenced local buffer name `p` inside spec expression where only contract arguments and scalar locals are in |
| `cluster:stack_budget_exceeded_c56d9686` | `stack_budget_exceeded` | 1 (1) | `fixed` | `9b7e8b83` — Haiku arm64 R5 had real helper stack overrun followed by secondary `also, in fn` reg-alloc error; stripped ` also, in fn |
| `cluster:arith_need_entail_dcd6530b` | `arith_need_entail` | 7 (0) | `model_limit` | Intermediate round carry bound `18*v0` in x25519 limb reduction; passing Astra self-load solutions discharged on both IS |
| `cluster:arith_need_entail_d7adf2bb` | `arith_need_entail` | 5 (0) | `model_limit` | Intermediate round exact addition bound `2*v0 + v1 <= 2^64-1`; resolved in later rounds on passing twins. |
| `cluster:arith_need_entail_a81a8653` | `arith_need_entail` | 3 (0) | `model_limit` | Intermediate round subtraction guard `v0 >= v1`; source invariant omission. |
| `cluster:no_candidate_1bb6891c` | `no_candidate` | 3 (0) | `model_limit` | Haiku submitted pure Markdown prose declining to submit code; `no_candidate` gate cleanly caught all 3 before `pack` (0s |
| `cluster:arith_need_compare_c77d7078` | `arith_need_compare` | 2 (0) | `model_limit` | Intermediate round missing comparison guard in 110-inequality context; source proof gap. |
| `cluster:arith_need_entail_1b324c2b` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate round arithmetic equality gap; source invariant omission. |
| `cluster:arith_need_entail_99310c28` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate round missing 0/1 flag bound in loop `maintains`; source omission. |
| `cluster:compile_or_parse_error_049ab0de` | `compile_or_parse_error` | 2 (0) | `model_limit` | Candidate wrote runtime variable-by-variable scalar `*`; compiler already explains constant-factor rule and finite dispa |
| `cluster:compile_or_parse_error_cd820233` | `compile_or_parse_error` | 2 (0) | `model_limit` | Intentional inline expansion guard on repeated branching helper; compiler directs contracted `fn`. |
| `cluster:reg_alloc_no_free_reg_79c2ed2d` | `reg_alloc_no_free_reg` | 2 (0) | `model_limit` | Intermediate round held `tail` live across 3 decode calls on arm64; compiler already suggested exact 1-line `stack(arm64 |
| `cluster:reg_alloc_no_free_reg_bbf4db39` | `reg_alloc_no_free_reg` | 2 (0) | `model_limit` | Intermediate round exhausted x86_64 call-preserved registers; compiler already printed tested explicit stack placements. |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_selfload` | `meta_speedup` | 5 (0) | `deferred` | R3-R4 x25519 carry proof took 312s (684 inequalities, 32M solver steps) before R5 hit `is_hl_body` bug (fixed in 0c107e5 |
| `surge:reg_alloc_no_free_reg` | `reg_alloc_no_free_reg` | 24 (0) | `fixed` | `9b7e8b83` — Secondary `also, in fn` reg-alloc blocks masked primary compile/stack errors (fixed by stripping secondary blocks in `9b |
| `surge:spec_unsupported_op` | `spec_unsupported_op` | 8 (0) | `fixed` | `0c107e52` — 7 of 8 rounds were `prove.py` speculative probe pollution (`refused: lt or ge is expected`) aborting Pass 2; fixed in `0 |
| `surge:arith_need_compare` | `arith_need_compare` | 20 (0) | `model_limit` | Expected downstream progression as earlier `compile_or_parse_error` (`-10`) and `place_error` (`-10`) dropped sharply; c |

### Automated Smell Hits
- `spec_depth_limit`: 8 files

---

## Step 11 — Automated 2D Models × Tasks Scoreboard (Crucibles 1–12)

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
| **All Crucibles** | **All tasks** | **0/36** ($0.042 · 250.0s api · 23.5s ode; tot $1.50) | **23/76** ($1.509 · 231.5s api · 67.5s ode; tot $114.70) | **9/92** ($0.493 · 285.4s api · 53.5s ode; tot $45.31) | **0/56** ($0.194 · 258.2s api · 14.8s ode; tot $10.84) | **32/260** ($0.663; tot $172.35) |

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

### Crucible 12 (c247) — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.022 | 92.8 s | 108.0 s | **200.8 s** |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.015 | 52.9 s | 53.2 s | **106.1 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.041 | 247.8 s | 3.7 s | **251.5 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.053 | 316.3 s | 52.1 s | **368.4 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $2.032 | 276.5 s | 135.4 s | **411.9 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟩 PASS | $1.854 | 280.4 s | 94.2 s | **374.6 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.791 | 226.2 s | 85.4 s | **311.5 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟩 PASS | $2.079 | 250.3 s | 133.8 s | **384.1 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.570 | 282.4 s | 63.3 s | **345.7 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.555 | 248.1 s | 324.4 s | **572.5 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.626 | 282.0 s | 110.8 s | **392.8 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.549 | 257.3 s | 137.7 s | **395.0 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.050 | 306.6 s | 3.4 s | **310.1 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.043 | 273.1 s | 4.8 s | **277.9 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.061 | 404.0 s | 5.7 s | **409.7 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.049 | 307.7 s | 8.3 s | **316.0 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.352 | 224.1 s | 31.6 s | **255.7 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.287 | 190.9 s | 30.2 s | **221.2 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟩 PASS | $1.465 | 249.5 s | 30.0 s | **279.6 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.252 | 172.8 s | 23.6 s | **196.4 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.451 | 233.9 s | 32.7 s | **266.6 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟩 PASS | $0.257 | 125.2 s | 17.1 s | **142.3 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.447 | 216.4 s | 29.7 s | **246.1 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟩 PASS | $0.409 | 190.8 s | 28.6 s | **219.4 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.043 | 237.7 s | 11.5 s | **249.1 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.045 | 296.0 s | 14.5 s | **310.5 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.071 | 499.9 s | 18.5 s | **518.4 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.064 | 433.7 s | 5.0 s | **438.7 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.752 | 262.2 s | 54.1 s | **316.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.625 | 248.8 s | 47.5 s | **296.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.939 | 338.4 s | 43.2 s | **381.6 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.861 | 288.2 s | 42.2 s | **330.5 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.575 | 311.6 s | 45.9 s | **357.6 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.539 | 254.2 s | 41.3 s | **295.5 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.603 | 301.4 s | 55.5 s | **356.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.504 | 230.4 s | 54.6 s | **285.0 s** |

---

## Cumulative Budget Accounting (2026-12-09 06:33 UTC)

- **Standing Experiment Budget:** `$850.39 / $1,600.00` spent (**`$749.61` remaining**; Crucible 12 live spend = `$26.93`).
- **Standing Fresh-Context Audit Budget:** `$64.87 / $100.00` spent (**`$35.13` remaining**; Crucible 12 Steps 1–2 = `$0.7767`, Crucible 12 4-agent post-mortem = `$2.7648`).
- **Recommended Next Step:** Either (a) implement `paper/PROPOSALS/prefix-plus-tail-ensures.md` (Lean + Rust + parity) + pilot Option A fixed-buffer proof reuse on `x25519`/`zstd_frame_decode`, or (b) run a Haiku lower-effort canary / compact-prompt pilot using our fixed LPT weights and clean `prove.py` diagnostics.
