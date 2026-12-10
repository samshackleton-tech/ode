# Ode Crucible Report: `crucible18-huff-x25519-zfd-c286`

## 1. Meta (Harness, Spend, Concurrency, Self-Loaded Experience)
- **Pre-registration:** Commit 287 `a67ecc7f1e2fe0e779f54a415b4dcf324a12f994` (`paper/EXPERIMENTS/prereg-crucible18-huff-x25519-zfd-c286.md`, **6/6** fresh cache-disabled dry-run reference controls dual-verified + `NATIVE_PASS` on Linux x86-64 and Apple Silicon `MAP_JIT`).
- **Cells:** 36 (`174` rounds) | **Strict passes:** **8/36** (new high-water mark, `+1` vs Crucible 17's `7/36`, `+3` vs Crucible 15's `5/36`, `+6` vs Crucible 14's `2/36`, `+7` vs Crucible 13's `1/36`) | **Verify2:** **8/8** (`0` parity divergences) | **Native:** **8/8** (`NATIVE_PASS` 26/26 on all four `x25519` passes and 50/50 on all four `zstd_frame_decode` passes; `0` transport errors) | **Wall:** **`22.6 min`** (`1,357.87 s`) | **Spend:** **`$25.7828`**.
- **Passing cells (8/36 — `gpt-6.2-astra` swept 8/8 on `x25519` 4/4 + `zstd_frame_decode` 4/4):**
  - `x25519__gpt-6.2-astra__x86_64__exp_selfload` (R3): `20` fns, `2,767` insns, `15,737 B`, proof `1,137,776 B`, pack `21.95 s`, audit `1.49 s`, `verify2=shown`, `NATIVE_PASS 26/26` (`18.32 s`), `$1.145`.
  - `x25519__gpt-6.2-astra__x86_64__exp_prompt` (R4): `31` fns, `2,906` insns, `14,905 B`, proof `1,093,554 B`, pack `12.36 s`, audit `1.40 s`, `verify2=shown`, `NATIVE_PASS 26/26` (`20.44 s`), `$1.744`.
  - `x25519__gpt-6.2-astra__arm64__exp_prompt` (R5): `28` fns, `2,752` insns, `11,192 B`, proof `1,919,831 B`, pack `19.21 s`, audit `2.11 s`, `verify2=shown`, `NATIVE_PASS 26/26` (`9.82 s`), `$1.797`.
  - `x25519__gpt-6.2-astra__arm64__exp_selfload` (R5): `19` fns, `2,811` insns, `11,352 B`, proof `983,804 B`, pack `17.67 s`, audit `1.65 s`, `verify2=shown`, `NATIVE_PASS 26/26` (`9.13 s`), `$1.813`.
  - `zstd_frame_decode__gpt-6.2-astra__arm64__exp_prompt` (R3): `26` fns, `1,277` insns, `5,228 B`, proof `132,528 B`, pack `3.82 s`, audit `0.47 s`, `verify2=shown`, `NATIVE_PASS 50/50` (`0.55 s`), `$0.908`.
  - `zstd_frame_decode__gpt-6.2-astra__arm64__exp_selfload` (R4 — **FAIL -> PASS flip**): `27` fns, `1,324` insns, `5,416 B`, proof `139,797 B`, pack `4.34 s`, audit `0.46 s`, `verify2=shown`, `NATIVE_PASS 50/50` (`0.54 s`), `$1.104`.
  - `zstd_frame_decode__gpt-6.2-astra__x86_64__exp_prompt` (R5 — **FAIL -> PASS flip**): `20` fns, `1,160` insns, `4,142 B`, proof `153,464 B`, pack `3.36 s`, audit `0.63 s`, `verify2=shown`, `NATIVE_PASS 50/50` (`0.14 s`), `$1.349`.
  - `zstd_frame_decode__gpt-6.2-astra__x86_64__exp_selfload` (R5): `28` fns, `1,552` insns, `5,040 B`, proof `93,681 B`, pack `4.59 s`, audit `0.59 s`, `verify2=shown`, `NATIVE_PASS 50/50` (`0.13 s`), `$1.437`.
- **No toolchain regression on the lone PASS -> FAIL flip:** Replaying Crucible 17's passing `zstd_frame_decode__gpt-6.2-sol__arm64__exp_selfload` R2 candidate on Commit 286 returned `shown` on both `odeverify` and `ode-verify2` (`0` regressions).

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `claude-haiku-5.5` | `gpt-6.2-astra` | `gpt-6.2-sol` | All models |
| --- | --- | :---: | :---: | :---: | ---: |
| crucible18-huff-x25519-zfd-c286 | `x25519` | 🟥🟥🟥🟥 ($0.022 · 104.2s api · 61.4s ode) | 🟩🟩🟩🟩 ($1.625 · 216.0s api · 227.0s ode) | 🟥🟥🟥🟥 ($0.669 · 601.5s api · 186.2s ode) | **4/12** ($0.772 · 307.2s api · 158.2s ode) |
| crucible18-huff-x25519-zfd-c286 | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.039 · 235.8s api · 5.2s ode) | 🟩🟩🟩🟩 ($1.200 · 217.1s api · 49.1s ode) | 🟥🟥🟥🟥 ($0.412 · 239.9s api · 33.9s ode) | **4/12** ($0.550 · 230.9s api · 29.4s ode) |
| crucible18-huff-x25519-zfd-c286 | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.041 · 246.9s api · 18.1s ode) | 🟥🟥🟥🟥 ($1.873 · 363.3s api · 55.5s ode) | 🟥🟥🟥🟥 ($0.566 · 462.6s api · 47.4s ode) | **0/12** ($0.826 · 357.6s api · 40.3s ode) |
| **All Crucibles** | **All tasks** | **0/12** ($0.034 · 195.6s api · 28.2s ode; tot $0.41) | **8/12** ($1.566 · 265.5s api · 110.5s ode; tot $18.79) | **0/12** ($0.549 · 434.7s api · 89.2s ode; tot $6.59) | **8/36** ($0.716; tot $25.78) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| crucible18-huff-x25519-zfd-c286 | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.034 | 195.6 s | 28.2 s | **223.8 s** | $0.41 |
| crucible18-huff-x25519-zfd-c286 | `gpt-6.2-astra` | 🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥 | 8/12 (66.7%) | $1.566 | 265.5 s | 110.5 s | **376.0 s** | $18.79 |
| crucible18-huff-x25519-zfd-c286 | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.549 | 434.7 s | 89.2 s | **523.8 s** | $6.59 |
| **crucible18-huff-x25519-zfd-c286** | **All models** | — | **8/36 (22.2%)** | **$0.716** | **298.6 s** | **76.0 s** | **374.5 s** | **$25.78** |

### crucible18-huff-x25519-zfd-c286 — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.020 | 71.8 s | 82.6 s | **154.4 s** |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.029 | 183.9 s | 1.4 s | **185.3 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.021 | 84.3 s | 100.7 s | **185.1 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.017 | 76.8 s | 60.7 s | **137.6 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟩 PASS | $1.797 | 174.6 s | 329.7 s | **504.3 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟩 PASS | $1.813 | 178.7 s | 231.3 s | **410.1 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟩 PASS | $1.744 | 321.9 s | 193.8 s | **515.7 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟩 PASS | $1.145 | 188.7 s | 153.3 s | **342.0 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.650 | 552.0 s | 241.2 s | **793.2 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.678 | 580.4 s | 170.2 s | **750.6 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.697 | 668.9 s | 208.8 s | **877.7 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.649 | 604.6 s | 124.5 s | **729.1 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.041 | 234.8 s | 6.2 s | **241.0 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.048 | 300.1 s | 8.5 s | **308.7 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.033 | 187.2 s | 2.1 s | **189.4 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.035 | 220.9 s | 3.9 s | **224.8 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟩 PASS | $0.908 | 162.3 s | 16.3 s | **178.6 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟩 PASS | $1.104 | 203.7 s | 20.3 s | **223.9 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟩 PASS | $1.349 | 241.9 s | 132.5 s | **374.4 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟩 PASS | $1.437 | 260.5 s | 27.2 s | **287.7 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.408 | 251.7 s | 36.3 s | **288.0 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.393 | 234.5 s | 30.2 s | **264.6 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.452 | 244.1 s | 31.2 s | **275.3 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.396 | 229.4 s | 38.0 s | **267.4 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.034 | 188.5 s | 10.8 s | **199.3 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.047 | 325.6 s | 10.8 s | **336.4 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.043 | 237.1 s | 29.5 s | **266.5 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.039 | 236.3 s | 21.1 s | **257.5 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.669 | 323.2 s | 50.2 s | **373.5 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $2.017 | 403.0 s | 63.6 s | **466.6 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.857 | 344.7 s | 52.3 s | **397.0 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.948 | 382.3 s | 55.6 s | **437.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.559 | 468.6 s | 52.9 s | **521.5 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.586 | 489.4 s | 42.5 s | **531.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.570 | 453.4 s | 54.3 s | **507.7 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.548 | 439.0 s | 40.0 s | **479.0 s** |

### Paired Baseline Delta (`results-crucible17-huff-x25519-zfd-c278.json` -> `results-crucible18-huff-x25519-zfd-c286.json`)
- **Matched cells:** 36 | **Strict passes:** 7 -> **8** (+1) | **Spend:** `$24.61` -> `$25.78`
- **FAIL -> PASS flips:** `zstd_frame_decode`/gpt-6.2-astra/arm64/exp_selfload, `zstd_frame_decode`/gpt-6.2-astra/x86_64/exp_prompt
- **PASS -> FAIL flips:**
  - `zstd_frame_decode` `gpt-6.2-sol` `arm64` `exp_selfload`: `['arith_need_compare', 'passed']` -> `['arith_need_compare', 'arith_need_compare', 'arith_need_entail', 'arith_need_compare', 'arith_need_compare']`
- **Passing in both:** `x25519`/gpt-6.2-astra/arm64/exp_prompt, `x25519`/gpt-6.2-astra/arm64/exp_selfload, `x25519`/gpt-6.2-astra/x86_64/exp_prompt, `x25519`/gpt-6.2-astra/x86_64/exp_selfload, `zstd_frame_decode`/gpt-6.2-astra/arm64/exp_prompt, `zstd_frame_decode`/gpt-6.2-astra/x86_64/exp_selfload

| Failure / Round Category | Baseline | Current | Delta |
| --- | ---: | ---: | ---: |
| `arith_need_entail` | 56 | 63 | **+7** |
| `arith_need_compare` | 37 | 32 | **-5** |
| `compile_or_parse_error` | 18 | 23 | **+5** |
| `spec_fact_form` | 6 | 3 | **-3** |
| `spec_need_open` | 6 | 3 | **-3** |
| `output_token_limit` | 3 | 5 | **+2** |
| `place_error` | 13 | 15 | **+2** |
| `reg_alloc_no_free_reg` | 15 | 13 | **-2** |
| `concrete_counterexample` | 3 | 2 | **-1** |
| `output_token_limit_partial` | 0 | 1 | **+1** |
| `passed` | 7 | 8 | **+1** |
| `spec_name_scope` | 1 | 0 | **-1** |
| `spec_operand_kind` | 0 | 1 | **+1** |
| `stack_budget_exceeded` | 2 | 1 | **-1** |
| `trace_refusal` | 1 | 2 | **+1** |
| `no_candidate` | 2 | 2 | **+0** |

### Self-Load Experience Audit (`exp_selfload` vs `exp_prompt`)
- **Matched pairs:** 18 | **Passes:** `exp_selfload` 4/18 vs `exp_prompt` 4/18 | **Latency:** `exp_selfload` faster on 10/18 pairs (368.9s vs 380.1s mean)
- **Zero-file loads (`[]`):** 3/18 (`zstd_frame_decode__claude-haiku-5.5__arm64__exp_selfload`, `zstd_huffman_literals__gpt-6.2-astra__arm64__exp_selfload`, `zstd_huffman_literals__gpt-6.2-astra__x86_64__exp_selfload`)
- **Skipped `field_notes.md`:** 3/18

## 2. Ode Toolchain Behavior (Steps 1–8)
- **Steps 1–2 (Fresh-Context Audits & Proof-Composition Regularizations):** Commits 282–285 (`1d03ce72`, `9f56097e`, `d9af8c15`, `14afea36`) shipped all four items of `paper/PROPOSALS/proof-composition-regularizations.md` (`Core.lean` net `+47` lines, `lang/ode_hl.py` net `-45` lines deleting synthetic loop `writes` injection). Six zero-history Step 1–2 audits (`$0.7022`) caught a multi-output `symEnsure` guard bug, weak `_pack()` `verify2` assertions, and minor Rust/Lean parity details, all landed in Commit 286 (`c4471649`, `Core.lean` 7,779 lines, `test_sound.py` 11/11, `cargo test --release` 30/30, `paper/test_paper.py` 11/11).
- **Steps 4–5 (Harness Bugs & Speedups):** Crucible 18 ran with `0` `other` failure rounds, `0` ARM64 transport errors, and `0` verifier divergences across `174` rounds. Commit 288 (`93277d33`) extended heavy-reasoning effort step-down to `output_token_limit_partial` rounds, recorded `submitted_utc` on every cell, and matched `exp_selfload`/`exp_prompt` twins by full model ID with separate `wall_s`.
- **Step 6 (Verifiers):** **`8/8`** passing cells and **`6/6`** reference controls agreed 100% between Lean 4 `odeverify` and standalone Rust `ode-verify2` (`0` divergences; `Core.lean` delta `0` in Commit 288).
- **Step 7 (Compiler / Prover / Adviser):** Postmortem identified a real loop-invariant `keep` drop in `lang/ode_hl.py:2157` (`_emit_place` excluded read-only registers from an inner loop's `keep` list whenever an inherited `fact R == ...` line existed), breaking outer `writes dst[.. j]` cursors across read-only inner loops. Fixing that single line in Commit 288 (`93277d33`) flipped frozen C18 Sol `make_ranks` from `FAIL` to `shown` under both verifiers (`13.79 s`, plus dual-ISA regression `test_10` in `proof-core/test_framed_output_loops.py`).
- **Step 8 (Docs & Error Messages):** Commit 288 (`93277d33`) removed the stale warning in `lang/ode_tool.py` claiming read-only loops clear earlier byte stores (still flagging later loops writing a different output run), gated `_local_wrapper_def_hint` on `need entail`/`need below` so earlier helpers outside the failing goal never displace concrete bound hints (`sn >= 8`), printed named obligations before search-budget notices, refined `need compare` against `0` when `>= 0` holds, extended `_matching_spec_comparisons` to multi-variable linear goals, added `prev`/`now` cursor-equality context, `a byte of what is no run of bytes`, `word` vs number shift guidance, offending-token/fused-`if` parser hints (`lang/hl_ast.py`), `inline fn` `var`-param guidance (`lang/hl_inline.py`), and `join` byte-store guidance in `docs/QUICKSTART.md` (`3,481` words) and `paper/quickstart.pdf` (`5` pages).

## 3. Ode Language Learnings & Step 9 Residual Failure RCA
- **Primary Huffman wall (`zstd_huffman_literals`, 0/12):** Two concrete mechanisms dominate surviving Huffman failures on Astra and Sol:
  1. **`Core.lean:filled` `.tail c _` calls `numberV` instead of `specGoal`:** At loop back-edges writing `dst[.. j] = f(...)` where a `let`/recursive tail expression evaluates against an outer loop parameter (`nw`), `filled` does not use `specGoal`'s symbolic `if`-reduction and falls back to `nw <= 0` (`sorted_table`, `make_symbols`). Deferred to isolated per-function measurement and a Dual-Wirth proposal following the C13–C18 full-corpus audit.
  2. **Explicit byte stores across straight-line `join`:** In Astra's `rank_table`, writing `dst.u64(0) := 0` before a redundant straight-line `join` cleared the pre-`join` byte-store map; removing the straight-line `join` flipped `rank_table` from `FAIL` to `shown` (`18.22 s`).
- **Secondary patterns:** Register pressure on x86-64 (12 scalar registers, zero hidden spills), non-constant scalar `*`, and Haiku `writes` syntax/truncation noise remain the leading model-level failure modes on `zstd_huffman_literals` and `x25519` (`gpt-6.2-astra` now sweeps `8/8` across `x25519` and `zstd_frame_decode`).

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
