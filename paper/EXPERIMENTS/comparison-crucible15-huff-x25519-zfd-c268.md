# Ode Crucible Report: `crucible15-huff-x25519-zfd-c268`

## 1. Meta (Harness, Spend, Concurrency, Self-Loaded Experience)
- **Pre-registration:** Commit 269 `a575de945d147dd0756865a7f974cac6f2cc1048` (`paper/EXPERIMENTS/prereg-crucible15-huff-x25519-zfd-c268.md`, **6/6** dry-run reference controls dual-verified + `NATIVE_PASS` on Linux x86-64 and Apple Silicon `MAP_JIT`).
- **Cells:** 36 (`177` rounds) | **Strict passes:** **5/36** (`+3` vs Crucible 14's `2/36`, `+4` vs Crucible 13's `1/36`) | **Verify2:** **5/5** (`0` parity divergences) | **Native:** **5/5** (`NATIVE_PASS` 26/26 on all three `x25519` passes and 50/50 on both `zstd_frame_decode` passes; `0` transport errors) | **Wall:** `20.5 min` (`1,230 s`, down `1.5 min` vs Crucible 14 `22.0 min`) | **Spend:** `$25.6582` (down `$0.26` vs Crucible 14 `$25.92`).
- **Passing cells:**
  - `x25519__gpt-6.2-astra__arm64__exp_selfload` (R4): `22` fns, `2,600` insns, `10,512 B`, proof `1,027,960 B`, pack `11.63 s`, audit `1.62 s`, `verify2=shown`, `NATIVE_PASS 26/26` (`15.48 s`), `$1.400`.
  - `x25519__gpt-6.2-astra__x86_64__exp_selfload` (R4): `26` fns, `2,848` insns, `14,841 B`, proof `1,101,964 B`, pack `14.38 s`, audit `1.47 s`, `verify2=shown`, `NATIVE_PASS 26/26` (`70.93 s` native outlier from repeated `first` calls inside `stepword`), `$1.598`.
  - `x25519__gpt-6.2-astra__x86_64__exp_prompt` (R5): `29` fns, `2,937` insns, `15,529 B`, proof `1,127,890 B`, pack `12.63 s`, audit `1.65 s`, `verify2=shown`, `NATIVE_PASS 26/26` (`18.23 s`), `$2.071`.
  - `zstd_frame_decode__gpt-6.2-astra__arm64__exp_selfload` (R4): **first-ever `zstd_frame_decode arm64` pass on the 3-task benchmark** (`22` fns, `1,102` insns, `4,516 B`, proof `175,800 B`, pack `4.56 s`, audit `0.56 s`, `verify2=shown`, `NATIVE_PASS 50/50` (`0.56 s`), `$0.978`).
  - `zstd_frame_decode__gpt-6.2-astra__x86_64__exp_selfload` (R5): `20` fns, `1,148` insns, `4,011 B`, proof `156,145 B`, pack `4.48 s`, audit `0.66 s`, `verify2=shown`, `NATIVE_PASS 50/50` (`0.12 s`), `$1.281`.
- **Self-loaded experience audit:** `exp_selfload` scored **4/18** (`$12.13`, `347.9 s` mean, faster on `10/18` matched pairs) versus `exp_prompt` **1/18** (`$13.53`, `344.2 s` mean). Zero opposite-ISA self-loads (`0/18`); `14/18` self-load cells loaded `field_notes.md`, while `4/18` loaded zero files (three `claude-haiku-5.5` cells plus `zstd_frame_decode__gpt-6.2-astra__arm64__exp_selfload`, which passed on R4 without loading).
- **Straggler profile:** Provider API wait accounted for `81.8%` of total cell time (`283.0 s` API vs `63.1 s` tool mean; median cell total `345.3 s`). Two cells crossed the straggler threshold, both `gpt-6.2-sol` on `x25519 arm64` (`698.9 s` prompt and `634.8 s` selfload). `claude-haiku-5.5` hit `output_token_limit` 4 times on round 1 (one at `31,589/32,768` reasoning tokens missed the 64-token step-down margin) and withheld `.ode` code in prose 7 times (`no_candidate` jumped `1 -> 7`).

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `claude-haiku-5.5` | `gpt-6.2-astra` | `gpt-6.2-sol` | All models |
| --- | --- | :---: | :---: | :---: | ---: |
| crucible15-huff-x25519-zfd-c268 | `x25519` | 🟥🟥🟥🟥 ($0.033 · 198.5s api · 35.4s ode) | 🟥🟩🟩🟩 ($1.670 · 168.2s api · 191.7s ode) | 🟥🟥🟥🟥 ($0.566 · 460.2s api · 154.7s ode) | **3/12** ($0.756 · 275.6s api · 127.3s ode) |
| crucible15-huff-x25519-zfd-c268 | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.044 · 267.4s api · 9.3s ode) | 🟥🟩🟥🟩 ($1.240 · 143.1s api · 26.6s ode) | 🟥🟥🟥🟥 ($0.453 · 368.9s api · 28.2s ode) | **2/12** ($0.579 · 259.8s api · 21.4s ode) |
| crucible15-huff-x25519-zfd-c268 | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.045 · 270.7s api · 15.4s ode) | 🟥🟥🟥🟥 ($1.806 · 215.6s api · 56.6s ode) | 🟥🟥🟥🟥 ($0.559 · 454.1s api · 49.9s ode) | **0/12** ($0.803 · 313.5s api · 40.6s ode) |
| **All Crucibles** | **All tasks** | **0/12** ($0.040 · 245.5s api · 20.0s ode; tot $0.49) | **5/12** ($1.572 · 175.6s api · 91.6s ode; tot $18.86) | **0/12** ($0.526 · 427.7s api · 77.6s ode; tot $6.31) | **5/36** ($0.713; tot $25.66) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| crucible15-huff-x25519-zfd-c268 | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.040 | 245.5 s | 20.0 s | **265.5 s** | $0.49 |
| crucible15-huff-x25519-zfd-c268 | `gpt-6.2-astra` | 🟥🟥🟥🟩🟩🟥🟩🟥🟥🟩🟩🟥 | 5/12 (41.7%) | $1.572 | 175.6 s | 91.6 s | **267.2 s** | $18.86 |
| crucible15-huff-x25519-zfd-c268 | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.526 | 427.7 s | 77.6 s | **505.3 s** | $6.31 |
| **crucible15-huff-x25519-zfd-c268** | **All models** | — | **5/36 (13.9%)** | **$0.713** | **283.0 s** | **63.1 s** | **346.0 s** | **$25.66** |

### crucible15-huff-x25519-zfd-c268 — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.023 | 104.8 s | 2.2 s | **107.0 s** |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.032 | 205.4 s | 81.6 s | **287.0 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.020 | 75.0 s | 48.6 s | **123.6 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.056 | 408.9 s | 9.1 s | **418.1 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.609 | 161.2 s | 191.8 s | **353.0 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟩 PASS | $1.400 | 141.0 s | 189.0 s | **330.0 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟩 PASS | $2.071 | 215.7 s | 256.4 s | **472.1 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟩 PASS | $1.598 | 154.9 s | 129.6 s | **284.5 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.607 | 512.7 s | 186.1 s | **698.8 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.544 | 450.5 s | 184.2 s | **634.7 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.529 | 411.9 s | 161.5 s | **573.4 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.582 | 465.5 s | 86.9 s | **552.5 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.044 | 266.1 s | 8.0 s | **274.1 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.045 | 288.7 s | 8.2 s | **296.9 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.037 | 215.3 s | 6.4 s | **221.7 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.049 | 299.4 s | 14.4 s | **313.8 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.281 | 152.0 s | 30.3 s | **182.3 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟩 PASS | $0.978 | 120.4 s | 23.4 s | **143.8 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.421 | 149.6 s | 26.0 s | **175.6 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟩 PASS | $1.281 | 150.2 s | 26.8 s | **177.1 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.529 | 458.1 s | 39.9 s | **498.1 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.444 | 361.5 s | 33.1 s | **394.5 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.423 | 332.1 s | 19.4 s | **351.5 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.416 | 324.0 s | 20.3 s | **344.3 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.053 | 323.4 s | 22.7 s | **346.1 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.050 | 329.1 s | 19.2 s | **348.3 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.029 | 154.9 s | 2.6 s | **157.5 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.046 | 275.5 s | 16.9 s | **292.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.962 | 303.9 s | 55.0 s | **358.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.772 | 203.0 s | 56.2 s | **259.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.696 | 163.5 s | 49.6 s | **213.1 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.796 | 191.8 s | 65.4 s | **257.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.610 | 524.5 s | 44.4 s | **568.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.507 | 415.5 s | 42.4 s | **457.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.581 | 465.2 s | 54.2 s | **519.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.537 | 411.2 s | 58.5 s | **469.8 s** |

### Paired Baseline Delta (`results-crucible14-huff-x25519-zfd-c264.json` -> `results-crucible15-huff-x25519-zfd-c268.json`)
- **Matched cells:** 36 | **Strict passes:** 2 -> **5** (+3) | **Spend:** `$25.92` -> `$25.66`
- **FAIL -> PASS flips:** `x25519`/gpt-6.2-astra/arm64/exp_selfload, `x25519`/gpt-6.2-astra/x86_64/exp_selfload, `zstd_frame_decode`/gpt-6.2-astra/arm64/exp_selfload, `zstd_frame_decode`/gpt-6.2-astra/x86_64/exp_selfload
- **PASS -> FAIL flips:**
  - `x25519` `gpt-6.2-astra` `arm64` `exp_prompt`: `['reg_alloc_no_free_reg', 'arith_need_entail', 'arith_need_entail', 'passed']` -> `['arith_need_entail', 'arith_need_entail', 'compile_or_parse_error', 'arith_need_entail', 'arith_need_entail']`
- **Passing in both:** `x25519`/gpt-6.2-astra/x86_64/exp_prompt

| Failure / Round Category | Baseline | Current | Delta |
| --- | ---: | ---: | ---: |
| `arith_need_compare` | 25 | 37 | **+12** |
| `arith_need_entail` | 58 | 66 | **+8** |
| `spec_depth_limit` | 8 | 0 | **-8** |
| `place_error` | 18 | 11 | **-7** |
| `no_candidate` | 1 | 7 | **+6** |
| `spec_need_open` | 7 | 2 | **-5** |
| `spec_fact_form` | 8 | 4 | **-4** |
| `passed` | 2 | 5 | **+3** |
| `reg_alloc_no_free_reg` | 17 | 14 | **-3** |
| `compile_or_parse_error` | 24 | 22 | **-2** |
| `call_write_contract` | 1 | 0 | **-1** |
| `concrete_counterexample` | 0 | 1 | **+1** |
| `output_token_limit` | 5 | 4 | **-1** |
| `output_token_limit_partial` | 1 | 0 | **-1** |
| `stack_budget_exceeded` | 1 | 2 | **+1** |
| `unsupported_spec_or_hl` | 1 | 0 | **-1** |

### Self-Load Experience Audit (`exp_selfload` vs `exp_prompt`)
- **Matched pairs:** 18 | **Passes:** `exp_selfload` 4/18 vs `exp_prompt` 1/18 | **Latency:** `exp_selfload` faster on 10/18 pairs (347.9s vs 344.2s mean)
- **Zero-file loads (`[]`):** 4/18 (`zstd_frame_decode__claude-haiku-5.5__arm64__exp_selfload`, `zstd_frame_decode__claude-haiku-5.5__x86_64__exp_selfload`, `zstd_frame_decode__gpt-6.2-astra__arm64__exp_selfload`, `zstd_huffman_literals__claude-haiku-5.5__x86_64__exp_selfload`)
- **Skipped `field_notes.md`:** 4/18

## 2. Ode Toolchain Behavior (Steps 1–8)
- **Steps 1–2 (Fresh-Context Audits):** 6 parallel zero-history audits over `52ec3a5..bc0625a` (`$0.5552`) surfaced 4 defects closed before launch in **Commit 268 (`92bc21d9`)**: replaced duplicate Python-AST `const` evaluation in `lang/ode_unified.py` with `kcheck/ode.py` (`ode.Parser` + `_BoundedNumbers` capped at `2^64 - 1`), tightened `lang/ode_hl.py` `_carry_unmodified_writes` (unconditional top-level `StoreStmt`s, full-body mutation check, bound-var guard), deleted `_SpecDepthHit` exception control flow in `proof-core/prove.py` in favor of `self.depth_hit` state, and documented scalar shift range `0..63` in `docs/QUICKSTART.md` (`3,486/3,500` words) and `paper/quickstart.pdf` (5 p). Verified with `68/68` tests (`ODE_PROOF_CACHE=0`, `11/11` `paper/test_paper.py`) and `4/4` isolated fault kills.
- **Steps 4–5 (Harness Bugs & Speedups):** 4 parallel zero-history post-mortem agents (`$2.4733`, `346` tool calls, `0` errors) triaged all `172` failing rounds and `45` required dispositions (`POSTMORTEM_GATE_OK`). **Commit 270 (`2f29c0de`)** closed every actionable harness defect: classified `a byte of what is no run of bytes` as `spec_operand_kind` (reducing `other` to `0` on Crucible 15), routed malformed `writes` clauses to `compile_or_parse_error` ahead of `calling_syntax_error`, updated `SYSTEM_PROMPT` so models never withhold `.ode` code in prose, broadened reasoning-share effort step-down to `>= 85%` of completion tokens, raised `gpt-6.2-sol` LPT weight to `55`, recorded cumulative retry `api_s` and `api_attempts`, scoped failure signatures to primary diagnostics excluding `NOTE:`/`hint:` lines, flagged native timing outliers in triage dossiers, and reported `rounds=` instead of `wall=0.0s` in `crucible.py prereg`.
- **Step 6 (Verifiers):** **Zero** parity divergences between Lean 4 `odeverify` and standalone Rust `ode-verify2` (`5/5` passes dual-verified; `5/5` native CPU runs passed). Discipline meters stayed flat across Commit 270 (`Core.lean`: `7,723` lines, `+0`; `Sound*.lean`: `49,449` lines across `20` files, `+0`; `verify2-rs`: `13,830` lines across `10` files, `+0`; `ODE.pdf`: `21` pages; `quickstart.pdf`: `5` pages, `3,497/3,500` words). Also refreshed the stale `REFUSED` fixture in `lang/test_prover_effort.py` (which began returning `shown` after fixed byte-read support) to use a permanent trace-policy refusal.
- **Step 7 (Compiler / Prover / Adviser):** Crucible 14's prover and compiler fixes landed cleanly in live Crucible 15 metrics: `spec_depth_limit` dropped **`8 -> 0`**, `place_error` dropped **`18 -> 11`**, `spec_need_open` dropped **`7 -> 2`**, and `spec_fact_form` dropped **`8 -> 4`**. Post-mortem replay exposed one high-impact compiler bug closed in **Commit 270 (`2f29c0de`)**:
  - `lang/ode_unified.py` `_infer_fn_ret_below` scanned the pre-inlining AST without tracking `inline fn` `var`-parameter mutations (`ExprStmt(Call(...))` such as `mul4`/`square`), silently attaching a bogus `below 2` bound onto `x25519` `inverse` (driving `arith_need_entail_99310c28`, 4 rounds across both ISAs). Passing `inline_var_pos` and walking all call arguments fixed the bug; live build-host replay turned BOTH saved Round-3 `x25519` failures (`arm64` and `x86_64`) into dual-verified `shown` (`odeverify` + `verify2`) with zero edits to candidate source.
  - Also fixed `lang/ode_hl.py` to report unknown callees (with unique suffix hints like `_mul -> field_mul`) ahead of the ABI register-count limit, and listed formal parameter names on inline arity mismatches in `lang/hl_inline.py`.
- **Step 8 (Docs & Error Messages):** Closed five diagnostic gaps in **Commit 270 (`2f29c0de`)**: (1) `_matching_spec_comparisons` in `lang/ode_tool.py` now requires operand-level variable matching (ending `rem_k == 0` matching `nw <= 0`) and labels hits as heuristic text matches; (2) loop-header `need below` diagnostics quote exact `writes` clauses (stored in readable form by `lang/ode_hl.py`) plus a nested-loop note without blaming `maintains` on `writes`-only loops; (3) `_returns_below_mismatch_hint` distinguishes inferred vs explicit `below N`; (4) `ode pack` leads with search-budget-exceeded notes before the open obligation (labeled `not a counterexample`); (5) `lang/ode_unified.py` & `lang/hl_ast.py` report missing `returns <spec_expr>` across all scalar `-> u64/u32/u8` helpers, demangle early HL errors, and diagnose fused `use<alias> =`, fused `stepN`, and bare boolean condition literals. `docs/QUICKSTART.md` (`3,497/3,500` words) and `paper/quickstart.pdf` (`5` pages) were updated to match. Verified with `127/127` build-host tests (`ODE_PROOF_CACHE=0`, `11/11` `paper/test_paper.py`), dual-ISA live replays, and `7/7` isolated clean-`/tmp` causal fault kills (`PRISTINE_AGAIN: GREEN`).

## 3. Ode Language Learnings & Step 9 Residual Failure RCA
- **Crucible 14 prover/compiler fixes delivered `+3` strict passes (`2/36 -> 5/36`):** Eliminating `spec_depth_limit` (`8 -> 0`) enabled the first-ever `zstd_frame_decode` passes on both `arm64` and `x86_64`, while `x25519` rose from `2/12` to `3/12` — and Commit 270's `_infer_fn_ret_below` fix clears two further saved `x25519` Round-3 candidates directly to dual-verified `shown`.
- **Why `arith_need_compare` (`+12`) and `arith_need_entail` (`+8`) rose:** Downstream progression. Clearing earlier `spec_depth_limit` (`-8`), `place_error` (`-7`), `spec_need_open` (`-5`), `spec_fact_form` (`-4`), `reg_alloc_no_free_reg` (`-3`), and `compile_or_parse_error` (`-2`) barriers moved more rounds into deeper arithmetic and comparison obligations. One recurring prover completeness candidate — bounded case-split search when linear arithmetic cannot prove a single ordering on `need compare` (`arith_need_compare_c5159bf1`) — is explicitly tracked as `deferred` for a targeted prover experiment rather than rushed without budget/soundness bounds.
- **`PASS -> FAIL` flip (`x25519` `gpt-6.2-astra` `arm64` `exp_prompt`):** Stochastic round-to-round variation plus a Round-3 compile error (`_mul` typo misreported as ABI arg-count limit, fixed in Commit 270) left Round 5 at an open `v0 >= 1` bit obligation after search-budget exhaustion; the paired `arm64` `exp_selfload` arm passed cleanly on Round 4.
- **Runtime efficiency insight from passing code (Step 9):** All three passing `x25519` implementations repeat the Montgomery ladder 8 times and field inversion 4 times to match the indexed scalar spec (`x25519__gpt-6.2-astra__x86_64__exp_selfload` also repeated `first` 6x inside `stepword`, producing the `70.93 s` native outlier vs `15–18 s` for the other two). Prototyping a single output-buffer carry/field call against existing buffer contracts is a clean zero-meter-cost follow-up.
- **`zstd_huffman_literals` remains `0/12`:** Both reference controls pass dual-verified + native (`56/56`), confirming expressibility, while generated candidates hit nested-loop invariant loss (`nw <= 0`, `n <= 0`) compounded by the misleading `rem_k == 0` / `maintains` diagnostics fixed in Commit 270.
- **Residual model-side limits (`22/45` dispositions):** Missing arithmetic/overflow bounds (`v0 <= 2^64 - 4`, `sn >= 8`, stack buffer offset limits), incomplete field-reduction carry invariants in Sol/Haiku, and deliberate soundness refusals (writing read-only inputs, reading non-buffer pointers). Zero new verifier or semantic proposals were required (`Core.lean = +0`, `verify2-rs = +0`).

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
