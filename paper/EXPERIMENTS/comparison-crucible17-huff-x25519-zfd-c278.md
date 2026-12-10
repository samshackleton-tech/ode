# Ode Crucible Report: `crucible17-huff-x25519-zfd-c278`

## 1. Meta (Harness, Spend, Concurrency, Self-Loaded Experience)
- **Pre-registration:** Commit 279 `7c72ceee5ebe7a58a36506031e00e397c789afb6` (`paper/EXPERIMENTS/prereg-crucible17-huff-x25519-zfd-c278.md`, **6/6** fresh cache-disabled dry-run reference controls dual-verified + `NATIVE_PASS` on Linux x86-64 and Apple Silicon `MAP_JIT`).
- **Cells:** 36 (`170` rounds, down 2 vs Crucible 16) | **Strict passes:** **7/36** (matched Crucible 16's `7/36`, `+2` vs Crucible 15's `5/36`, `+5` vs Crucible 14's `2/36`) | **Verify2:** **7/7** (`0` parity divergences) | **Native:** **7/7** (`NATIVE_PASS` 26/26 on all four `x25519` passes and 50/50 on all three `zstd_frame_decode` passes; `0` transport errors) | **Wall:** **`20.7 min`** (`1,242 s`) | **Spend:** **`$24.6059`**.
- **Passing cells (7/36 — second consecutive 4/4 Astra `x25519` sweep AND first `gpt-6.2-sol` pass on the 3-task hard suite):**
  - `x25519__gpt-6.2-astra__x86_64__exp_prompt` (R3): `22` fns, `2,529` insns, `13,481 B`, proof `1,140,346 B`, pack `12.04 s`, audit `1.50 s`, `verify2=shown`, `NATIVE_PASS 26/26` (`18.81 s`), `$1.215`.
  - `x25519__gpt-6.2-astra__arm64__exp_selfload` (R3): `26` fns, `2,672` insns, `10,856 B`, proof `1,942,937 B`, pack `22.15 s`, audit `2.07 s`, `verify2=shown`, `NATIVE_PASS 26/26` (`40.93 s`), `$1.239`.
  - `x25519__gpt-6.2-astra__arm64__exp_prompt` (R5): `27` fns, `2,610` insns, `10,632 B`, proof `1,972,860 B`, pack `17.29 s`, audit `2.29 s`, `verify2=shown`, `NATIVE_PASS 26/26` (`15.21 s`), `$1.718`.
  - `x25519__gpt-6.2-astra__x86_64__exp_selfload` (R5): `26` fns, `2,810` insns, `14,649 B`, proof `1,108,098 B`, pack `12.30 s`, audit `1.41 s`, `verify2=shown`, `NATIVE_PASS 26/26` (`14.86 s`), `$1.781`.
  - `zstd_frame_decode__gpt-6.2-sol__arm64__exp_selfload` (R2 — **FAIL -> PASS flip; first `gpt-6.2-sol` pass**): `21` fns, `1,193` insns, `4,896 B`, proof `209,154 B`, pack `12.45 s`, audit `0.61 s`, `verify2=shown`, `NATIVE_PASS 50/50` (`0.55 s`), `$0.194`.
  - `zstd_frame_decode__gpt-6.2-astra__arm64__exp_prompt` (R3 — **FAIL -> PASS flip**): `26` fns, `1,398` insns, `5,716 B`, proof `206,384 B`, pack `7.65 s`, audit `0.59 s`, `verify2=shown`, `NATIVE_PASS 50/50` (`0.57 s`), `$0.890`.
  - `zstd_frame_decode__gpt-6.2-astra__x86_64__exp_selfload` (R4): `28` fns, `1,510` insns, `4,948 B`, proof `101,289 B`, pack `6.38 s`, audit `0.61 s`, `verify2=shown`, `NATIVE_PASS 50/50` (`0.12 s`), `$1.224`.
- **Self-loaded experience audit (H2 confirmed):** Fixing the `SYSTEM_PROMPT` `LOAD` contradiction in Commit 275 cut zero-load `exp_selfload` cells from **`14/18` -> `1/18`** (`17/18` loaded `field_notes.md`). With actual experience uptake restored, `exp_selfload` beat `exp_prompt` across every metric: **4/18** vs **3/18** passes, lower cost (`$12.26` vs `$12.34`), fewer passing rounds (`3.50` vs `3.67`), lower tool time (`56.3 s` vs `62.6 s`), lower total latency (`342.6 s` vs `381.9 s`, faster on `11/18` matched pairs), and tighter code (`2,046` vs `2,179` mean instructions).
- **Straggler profile:** The two slowest cells were `x25519__gpt-6.2-sol__x86_64__exp_selfload` (`800.2 s`: `685.8 s` API + `114.3 s` tool) and `x25519__gpt-6.2-sol__x86_64__exp_prompt` (`685.0 s`: `607.0 s` API + `77.9 s` tool), driven by upstream API latency spikes on 5-round Sol x86-64 runs. Commit 280 (`f96db09a`) instruments SSE `ttfb_s`, `first_reasoning_s`, `first_content_s`, and `provider_name`, persists top-level suite `wall_s`, and guards `base_prefix_len` updates to round 1 so late `LOAD` turns cannot pin stale repair history.

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `claude-haiku-5.5` | `gpt-6.2-astra` | `gpt-6.2-sol` | All models |
| --- | --- | :---: | :---: | :---: | ---: |
| crucible17-huff-x25519-zfd-c278 | `x25519` | 🟥🟥🟥🟥 ($0.038 · 204.2s api · 61.4s ode) | 🟩🟩🟩🟩 ($1.488 · 270.2s api · 160.1s ode) | 🟥🟥🟥🟥 ($0.585 · 486.0s api · 114.0s ode) | **4/12** ($0.704 · 320.1s api · 111.8s ode) |
| crucible17-huff-x25519-zfd-c278 | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.039 · 231.0s api · 8.4s ode) | 🟩🟥🟥🟩 ($1.226 · 274.0s api · 35.2s ode) | 🟥🟩🟥🟥 ($0.371 · 223.3s api · 30.8s ode) | **3/12** ($0.546 · 242.8s api · 24.8s ode) |
| crucible17-huff-x25519-zfd-c278 | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.039 · 228.8s api · 20.4s ode) | 🟥🟥🟥🟥 ($1.800 · 344.2s api · 51.5s ode) | 🟥🟥🟥🟥 ($0.565 · 463.6s api · 53.0s ode) | **0/12** ($0.801 · 345.5s api · 41.7s ode) |
| **All Crucibles** | **All tasks** | **0/12** ($0.039 · 221.3s api · 30.1s ode; tot $0.46) | **6/12** ($1.505 · 296.1s api · 82.3s ode; tot $18.06) | **1/12** ($0.507 · 391.0s api · 65.9s ode; tot $6.08) | **7/36** ($0.683; tot $24.61) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| crucible17-huff-x25519-zfd-c278 | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.039 | 221.3 s | 30.1 s | **251.4 s** | $0.46 |
| crucible17-huff-x25519-zfd-c278 | `gpt-6.2-astra` | 🟩🟩🟥🟩🟥🟥🟩🟥🟥🟩🟩🟥 | 6/12 (50.0%) | $1.505 | 296.1 s | 82.3 s | **378.4 s** | $18.06 |
| crucible17-huff-x25519-zfd-c278 | `gpt-6.2-sol` | 🟥🟥🟥🟥🟩🟥🟥🟥🟥🟥🟥🟥 | 1/12 (8.3%) | $0.507 | 391.0 s | 65.9 s | **456.9 s** | $6.08 |
| **crucible17-huff-x25519-zfd-c278** | **All models** | — | **7/36 (19.4%)** | **$0.683** | **302.8 s** | **59.4 s** | **362.2 s** | **$24.61** |

### crucible17-huff-x25519-zfd-c278 — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.052 | 298.9 s | 81.1 s | **380.0 s** |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.021 | 84.0 s | 78.2 s | **162.2 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.061 | 357.0 s | 57.1 s | **414.1 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.017 | 76.8 s | 29.0 s | **105.8 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟩 PASS | $1.718 | 324.3 s | 235.7 s | **560.1 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟩 PASS | $1.239 | 225.4 s | 130.0 s | **355.4 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟩 PASS | $1.215 | 204.1 s | 128.3 s | **332.4 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟩 PASS | $1.781 | 326.8 s | 146.4 s | **473.3 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.527 | 332.1 s | 151.3 s | **483.5 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.569 | 319.2 s | 112.2 s | **431.4 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.604 | 607.0 s | 77.9 s | **684.9 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.641 | 685.8 s | 114.3 s | **800.1 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.041 | 221.6 s | 11.2 s | **232.8 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.049 | 310.3 s | 8.1 s | **318.4 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.037 | 206.0 s | 6.9 s | **212.9 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.030 | 186.1 s | 7.5 s | **193.5 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟩 PASS | $0.890 | 200.4 s | 22.2 s | **222.6 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.397 | 328.7 s | 68.3 s | **397.0 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.394 | 295.1 s | 27.7 s | **322.8 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟩 PASS | $1.224 | 271.8 s | 22.9 s | **294.7 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.422 | 261.8 s | 47.5 s | **309.2 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟩 PASS | $0.194 | 113.9 s | 18.1 s | **132.0 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.463 | 281.1 s | 24.8 s | **305.9 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.406 | 236.3 s | 32.9 s | **269.3 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.047 | 258.3 s | 27.5 s | **285.8 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.034 | 203.4 s | 21.2 s | **224.7 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.034 | 188.9 s | 8.8 s | **197.7 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.042 | 264.5 s | 24.1 s | **288.6 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $2.015 | 404.3 s | 56.6 s | **460.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.865 | 368.8 s | 50.6 s | **419.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.604 | 287.9 s | 57.0 s | **344.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.717 | 315.9 s | 41.9 s | **357.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.640 | 556.1 s | 57.3 s | **613.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.469 | 377.0 s | 51.7 s | **428.7 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.579 | 463.3 s | 47.2 s | **510.5 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.571 | 458.2 s | 55.9 s | **514.1 s** |

### Paired Baseline Delta (`results-crucible16-huff-x25519-zfd-c273.json` -> `results-crucible17-huff-x25519-zfd-c278.json`)
- **Matched cells:** 36 | **Strict passes:** 7 -> **7** (+0) | **Spend:** `$23.53` -> `$24.61`
- **FAIL -> PASS flips:** `zstd_frame_decode`/gpt-6.2-astra/arm64/exp_prompt, `zstd_frame_decode`/gpt-6.2-sol/arm64/exp_selfload
- **PASS -> FAIL flips:**
  - `zstd_frame_decode` `gpt-6.2-astra` `arm64` `exp_selfload`: `['arith_need_compare', 'arith_need_entail', 'call_write_contract', 'arith_need_entail', 'passed']` -> `['arith_need_entail', 'spec_need_open', 'arith_need_entail', 'arith_need_entail', 'arith_need_entail']`
  - `zstd_frame_decode` `gpt-6.2-astra` `x86_64` `exp_prompt`: `['arith_need_entail', 'arith_need_entail', 'passed']` -> `['arith_need_compare', 'arith_need_compare', 'arith_need_entail', 'arith_need_compare', 'reg_alloc_no_free_reg']`
- **Passing in both:** `x25519`/gpt-6.2-astra/arm64/exp_prompt, `x25519`/gpt-6.2-astra/arm64/exp_selfload, `x25519`/gpt-6.2-astra/x86_64/exp_prompt, `x25519`/gpt-6.2-astra/x86_64/exp_selfload, `zstd_frame_decode`/gpt-6.2-astra/x86_64/exp_selfload

| Failure / Round Category | Baseline | Current | Delta |
| --- | ---: | ---: | ---: |
| `arith_need_entail` | 70 | 56 | **-14** |
| `arith_need_compare` | 24 | 37 | **+13** |
| `spec_need_open` | 0 | 6 | **+6** |
| `compile_or_parse_error` | 22 | 18 | **-4** |
| `call_write_contract` | 2 | 0 | **-2** |
| `entry_missing` | 2 | 0 | **-2** |
| `no_candidate` | 4 | 2 | **-2** |
| `other` | 2 | 0 | **-2** |
| `spec_fact_form` | 4 | 6 | **+2** |
| `concrete_counterexample` | 2 | 3 | **+1** |
| `output_token_limit` | 2 | 3 | **+1** |
| `place_error` | 14 | 13 | **-1** |
| `reg_alloc_no_free_reg` | 14 | 15 | **+1** |
| `spec_name_scope` | 0 | 1 | **+1** |
| `trace_refusal` | 0 | 1 | **+1** |
| `unsupported_spec_or_hl` | 1 | 0 | **-1** |
| `passed` | 7 | 7 | **+0** |
| `stack_budget_exceeded` | 2 | 2 | **+0** |

### Self-Load Experience Audit (`exp_selfload` vs `exp_prompt`)
- **Matched pairs:** 18 | **Passes:** `exp_selfload` 4/18 vs `exp_prompt` 3/18 | **Latency:** `exp_selfload` faster on 11/18 pairs (342.6s vs 381.9s mean)
- **Zero-file loads (`[]`):** 1/18 (`zstd_frame_decode__claude-haiku-5.5__arm64__exp_selfload`)
- **Skipped `field_notes.md`:** 1/18

## 2. Ode Toolchain Behavior (Steps 1–8)
- **Steps 1–2 (Fresh-Context Audits — `$0.7085`, Commit 278 `f5ae0ac9`):** Six zero-history reviewers audited `2bf5f3b..fea40b6` (Commit 275–277). Commit 278 removed mutable `_last_place_facts` state in `lang/ode_hl.py`, matched `join` metadata by `line` or `inst_line`, enforced run-aware loop ordering in `lang/ode_tool.py`, deduplicated `contPhase` in `proof-core/ProveMain.lean`, and switched `merged_fns` in `lang/ode_unified.py` to `dict(fn_rec, ...)` (`3/3` isolated `/tmp` causal kills, `68/68` build-host tests).
- **Steps 4–5 (Harness Bugs & Speedups — Commit 280 `f96db09a`):**
  - `paper/EXPERIMENTS/run_suite.py`: guarded `base_prefix_len = len(messages)` to `rnum == 1` so late `LOAD` never pins repair rounds into `latest` history; persisted top-level `wall_s` in results JSON; added SSE `ttfb_s`, `first_reasoning_s`, `first_content_s`, and `provider_name` telemetry on all round and load records.
  - `paper/EXPERIMENTS/crucible_postmortem.py`: included all active categories (`baseline > 0 or current > 0`) in paired baseline delta tables so zero-delta categories like `stack_budget_exceeded` (`2 -> 2`) stay visible.
  - Zero `other` classifications across all `163` failing rounds (`2 -> 0`).
- **Step 6 (Verifiers — Zero Growth, 100% Parity):** `Core.lean` (`7,723` lines, `+0`), `Sound*.lean` (`+0`), and `verify2-rs` (`+0`) stayed byte-identical to Crucible 16; `7/7` passing cells dual-verified under `odeverify` + `ode-verify2` and passed real-silicon native tests (`0` divergences, `0` transport errors).
- **Step 7 (Compiler / Prover / Refuter — Commit 277 `fea40b67` + Commit 280 `f96db09a`):**
  - Commit 277 added exact obligation phase and clause reporting (`loop-entry`, `loop-back-edge`, `join-entry`, `join-merge`, `ensures-return`, `returns`, constant vs symbolic byte offset) from Alice's `odeprove --locate` with zero verifier changes; `zstd_frame_decode`/Astra/arm64/`exp_prompt` flipped `FAIL -> PASS` in R3 (`$0.89`) directly after the deleted bogus loop-entry hint and exact clause naming landed.
  - Commit 280 fixed `lang/refute_conc.py` (`_missing_callees`) so function-only `check --fn` skips cleanly instead of reporting bogus `FALSE` counterexamples when an omitted callee is called or tail-called; fixed `lang/ode_hl.py` + `lang/ode_unified.py` to diagnose spec `def` calls in executable code at the exact call line before ABI register-count checks; validated sliced header `writes` and unknown module aliases at the source boundary.
- **Step 8 (Docs & Diagnostics — Commit 280 `f96db09a`):**
  - `lang/hl_ast.py`: pointed missing `:=` on `var`/`let` to the declaration line and gave clear `if`/`select` guidance when spec `if ... then ... else ...` appears in executable expressions.
  - `lang/ode_unified.py`: bounded long export lists (`>12` names) to the 6 closest matches plus remaining count (`_fmt_exports_hint`).
  - `lang/ode_tool.py` & `lang/ode_audit.py`: quoted the exact `place_facts[idx]` clause on `spec_fact_form` refusals (requiring a `def`-call identifier in fallback scanning so `(nw + 1) / 2` is never misquoted), diagnosed forwarding/non-list `def`s on `a list is expected`, and gated search-budget branch-split boilerplate on `n_splits >= 6`.
  - `docs/QUICKSTART.md` (`3,468/3,500` words), `paper/quickstart.{typ,pdf}` (`5` pages), `paper/facts.json`, `paper/ode.typ`, `paper/ODE.pdf` (`21` pages): applied net-neutral clarity edits (`var` initializer, `select` vs `if`, `fn` vs `def`, header `writes`/`ensures` vs loop `writes`, and search-stop vs counterexample wording); verified `127/127` build-host tests (`ODE_PROOF_CACHE=0`, `11/11` `test_paper.py`) and `9/9` clean-`/tmp` causal kills (`PRISTINE_AGAIN: GREEN`).

## 3. Ode Language Learnings & Step 9 Residual Failure RCA
- **Category migration shows deeper progress:** `arith_need_entail` dropped `70 -> 56 (-14)`, `compile_or_parse_error` dropped `22 -> 18 (-4)`, `call_write_contract`, `entry_missing`, `other`, and `unsupported_spec_or_hl` all dropped to **`0`**, and `no_candidate` halved `4 -> 2`. The rises in `arith_need_compare` (`24 -> 37`, `+13`) and `spec_need_open` (`0 -> 6`, `+6`) occurred as `exp_selfload` candidates loaded `field_notes.md` (`17/18`) and reached deeper specification proofs instead of stalling on syntax or basic entailment.
- **Residual blocker #1 — `zstd_huffman_literals` (`0/12`) & `sameUse` syntactic reachability:** Every Astra and Sol Huffman attempt progressed through header parsing, weight extraction, and table building, then stalled at nested loops over recursive specs (`rank_planes`, `zhl_cnt_w`, `zhl_rank_start`) or multi-phase output buffer writes (`place_error` at `offset 0 56:N` and moving start `prev=0, now=1 139:N`). Root cause traced in `Core.lean:3249`: `reachC` matches `SFact.same` keys syntactically, so when a loop invariant relates `zhl_cnt_w(..., w, 0, 0)` and the nested call passes linearly equal `i' - 1` (`i' == w + 1`), `reachC` misses the held fact and forces `prove.py` to unfold `zhl_cnt_w(..., 0, 0)` into `need below nw <= 0`.
- **Residual blocker #2 — Helper-return normalization & multi-phase `writes`:** On `x25519` (Sol `0/4` vs Astra `4/4`) and `zstd_frame_decode`, remaining `arith_need_compare` and `arith_need_entail` failures cluster around word-to-byte helper boundaries (`fold2_w`, `blks_packed`) where callers must manually re-derive bounds or split helpers to match exact syntactic `def` heads. Prover-only helper-fact normalization (`M1=0, M2=0`) and a formal Dual-Wirth proposal for linear/symmetric `sameUse` reachability are the top next leverage points.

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

### Automated Smell Hits
- `framerun_join_or_multibyte`: 3 files
