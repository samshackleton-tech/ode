# Ode Crucible Report: `crucible14-huff-x25519-zfd-c264`

## 1. Meta (Harness, Spend, Concurrency, Self-Loaded Experience)
- **Pre-registration:** Commit 265 `a41b8a113715d3bbe936556e51eb0e4471301d79` (`paper/EXPERIMENTS/prereg-crucible14-huff-x25519-zfd-c264.md`, **6/6** dry-run reference controls dual-verified + `NATIVE_PASS` on Linux x86-64 and Apple Silicon `MAP_JIT`).
- **Pre-registration factual correction (preserved verbatim without editing pre-reg):** `prereg-crucible14-huff-x25519-zfd-c264.md` cited `6/36` as the Crucible 13 baseline; the exact JSON baseline (`results-crucible13-huff-x25519-zfd-c256.json`) is **`1/36`** (`verify2=1/36`, `native=1/36`, `$27.27`). Commit 266 (`ab2f7ea9`) updated `crucible.py prereg` to read and embed exact baseline JSON counts automatically.
- **Cells:** 36 (`179` rounds) | **Strict passes:** **2/36** (`+1` vs Crucible 13's `1/36`) | **Verify2:** **2/2** (`0` parity divergences) | **Native:** **2/2** (`NATIVE_PASS 26/26` on both x86-64 and arm64; `0` transport errors) | **Wall:** `22.0 min` (`1,320 s` vs Crucible 13 `22.6 min`) | **Spend:** `$25.9206` (down `$1.35` vs Crucible 13 `$27.27`).
- **Passing cells:**
  - `x25519__gpt-6.2-astra__arm64__exp_prompt` (R4): **first-ever `x25519 arm64` strict pass** (`23` fns, `3,126` insns, `12,684 B`, proof `1,975,546 B`, pack `25.78 s`, audit `2.20 s`, `verify2=shown`, `NATIVE_PASS 26/26`, `$1.604`), directly exercising Path A `byteContract` via `out.u64(w * 8) := word` into `ensures out = ...`.
  - `x25519__gpt-6.2-astra__x86_64__exp_prompt` (R5): `30` fns, `2,961` insns, `15,241 B`, proof `1,123,078 B`, pack `16.22 s`, audit `1.39 s`, `verify2=shown`, `NATIVE_PASS 26/26`, `$1.955`.
- **Self-loaded experience audit:** `exp_prompt` scored `2/18` (`$12.95`), `exp_selfload` scored `0/18` (`$12.97`, faster on `11/18` matched pairs: `381.3 s` vs `406.0 s` mean). Zero opposite-ISA self-loads (`0/18`, confirming the `index.json` ISA guard); `5/18` self-load cells loaded zero files (mostly `claude-haiku-5.5` and `zstd_frame_decode`).
- **Straggler profile:** API wait still accounts for `82.8%` of total cell time (`325.8 s` API vs `67.8 s` tool mean). Single cell above `2x` median (`398.1 s`): `x25519__gpt-6.2-astra__arm64__exp_selfload` (`795.7 s` = `382.2 s` API + `413.5 s` prover search on a monolithic ladder). `claude-haiku-5.5` hit `output_token_limit` 5 times (`-2` vs Crucible 13) and `output_token_limit_partial` 1 time; adaptive `effort` step-down recovered round 2+ cleanly.

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `claude-haiku-5.5` | `gpt-6.2-astra` | `gpt-6.2-sol` | All models |
| --- | --- | :---: | :---: | :---: | ---: |
| crucible14-huff-x25519-zfd-c264 | `x25519` | 🟥🟥🟥🟥 ($0.029 · 158.1s api · 80.2s ode) | 🟩🟥🟩🟥 ($1.819 · 343.2s api · 255.6s ode) | 🟥🟥🟥🟥 ($0.565 · 459.5s api · 94.5s ode) | **2/12** ($0.804 · 320.3s api · 143.4s ode) |
| crucible14-huff-x25519-zfd-c264 | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.052 · 337.0s api · 7.5s ode) | 🟥🟥🟥🟥 ($1.334 · 252.1s api · 32.9s ode) | 🟥🟥🟥🟥 ($0.406 · 322.3s api · 26.6s ode) | **0/12** ($0.597 · 303.8s api · 22.3s ode) |
| crucible14-huff-x25519-zfd-c264 | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.052 · 326.7s api · 15.4s ode) | 🟥🟥🟥🟥 ($1.717 · 323.2s api · 53.3s ode) | 🟥🟥🟥🟥 ($0.506 · 410.5s api · 44.2s ode) | **0/12** ($0.758 · 353.5s api · 37.7s ode) |
| **All Crucibles** | **All tasks** | **0/12** ($0.044 · 273.9s api · 34.4s ode; tot $0.53) | **2/12** ($1.624 · 306.2s api · 114.0s ode; tot $19.48) | **0/12** ($0.492 · 397.4s api · 55.1s ode; tot $5.91) | **2/36** ($0.720; tot $25.92) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| crucible14-huff-x25519-zfd-c264 | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.044 | 273.9 s | 34.4 s | **308.3 s** | $0.53 |
| crucible14-huff-x25519-zfd-c264 | `gpt-6.2-astra` | 🟩🟥🟥🟥🟥🟥🟩🟥🟥🟥🟥🟥 | 2/12 (16.7%) | $1.624 | 306.2 s | 114.0 s | **420.1 s** | $19.48 |
| crucible14-huff-x25519-zfd-c264 | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.492 | 397.4 s | 55.1 s | **452.5 s** | $5.91 |
| **crucible14-huff-x25519-zfd-c264** | **All models** | — | **2/36 (5.6%)** | **$0.720** | **325.8 s** | **67.8 s** | **393.7 s** | **$25.92** |

### crucible14-huff-x25519-zfd-c264 — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.025 | 112.2 s | 118.5 s | **230.7 s** |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.051 | 353.7 s | 123.5 s | **477.2 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.020 | 76.6 s | 75.0 s | **151.6 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.018 | 89.8 s | 3.8 s | **93.6 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟩 PASS | $1.604 | 302.4 s | 175.2 s | **477.6 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.948 | 382.2 s | 413.5 s | **795.7 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟩 PASS | $1.955 | 366.7 s | 227.5 s | **594.1 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.770 | 321.6 s | 206.2 s | **527.8 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.652 | 560.9 s | 121.4 s | **682.3 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.520 | 426.4 s | 88.6 s | **515.0 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.567 | 450.0 s | 62.8 s | **512.7 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.521 | 400.8 s | 105.2 s | **505.9 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.071 | 472.7 s | 11.6 s | **484.3 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.028 | 175.2 s | 2.9 s | **178.1 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.049 | 308.4 s | 9.1 s | **317.5 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.059 | 391.8 s | 6.5 s | **398.2 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.245 | 236.4 s | 32.6 s | **269.1 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.440 | 290.0 s | 43.4 s | **333.5 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.362 | 244.2 s | 30.4 s | **274.6 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.291 | 237.8 s | 25.3 s | **263.0 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.387 | 314.7 s | 27.3 s | **341.9 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.386 | 315.5 s | 34.2 s | **349.7 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.494 | 394.6 s | 23.2 s | **417.8 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.356 | 264.4 s | 21.7 s | **286.1 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.065 | 438.3 s | 15.0 s | **453.3 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.039 | 224.2 s | 11.8 s | **235.9 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.061 | 395.0 s | 14.1 s | **409.1 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.043 | 249.4 s | 20.8 s | **270.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.565 | 296.1 s | 45.9 s | **342.1 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.733 | 333.3 s | 64.5 s | **397.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.759 | 323.9 s | 53.1 s | **377.1 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.812 | 339.6 s | 49.8 s | **389.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.524 | 446.6 s | 43.8 s | **490.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.457 | 369.2 s | 46.5 s | **415.6 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.543 | 440.7 s | 40.8 s | **481.5 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.498 | 385.5 s | 45.9 s | **431.4 s** |

### Paired Baseline Delta (`results-crucible13-huff-x25519-zfd-c256.json` -> `results-crucible14-huff-x25519-zfd-c264.json`)
- **Matched cells:** 36 | **Strict passes:** 1 -> **2** (+1) | **Spend:** `$27.27` -> `$25.92`
- **FAIL -> PASS flips:** `x25519`/gpt-6.2-astra/arm64/exp_prompt, `x25519`/gpt-6.2-astra/x86_64/exp_prompt
- **PASS -> FAIL flips:**
  - `zstd_frame_decode` `gpt-6.2-astra` `x86_64` `exp_selfload`: `['reg_alloc_no_free_reg', 'arith_need_entail', 'other', 'arith_need_entail', 'passed']` -> `['arith_need_compare', 'arith_need_compare', 'spec_need_open', 'spec_depth_limit', 'spec_depth_limit']`

| Failure / Round Category | Baseline | Current | Delta |
| --- | ---: | ---: | ---: |
| `arith_need_entail` | 71 | 58 | **-13** |
| `compile_or_parse_error` | 17 | 24 | **+7** |
| `spec_fact_form` | 2 | 8 | **+6** |
| `spec_need_open` | 2 | 7 | **+5** |
| `arith_need_compare` | 23 | 25 | **+2** |
| `output_token_limit` | 7 | 5 | **-2** |
| `stack_budget_exceeded` | 3 | 1 | **-2** |
| `call_write_contract` | 0 | 1 | **+1** |
| `entry_missing` | 1 | 0 | **-1** |
| `no_candidate` | 2 | 1 | **-1** |
| `output_token_limit_partial` | 0 | 1 | **+1** |
| `passed` | 1 | 2 | **+1** |
| `place_error` | 19 | 18 | **-1** |
| `prover_fast_fail` | 1 | 0 | **-1** |
| `spec_unsupported_op` | 1 | 0 | **-1** |
| `unsupported_spec_or_hl` | 0 | 1 | **+1** |
| `reg_alloc_no_free_reg` | 17 | 17 | **+0** |
| `spec_depth_limit` | 8 | 8 | **+0** |

### Self-Load Experience Audit (`exp_selfload` vs `exp_prompt`)
- **Matched pairs:** 18 | **Passes:** `exp_selfload` 0/18 vs `exp_prompt` 2/18 | **Latency:** `exp_selfload` faster on 11/18 pairs (381.3s vs 406.0s mean)
- **Zero-file loads (`[]`):** 5/18 (`zstd_frame_decode__claude-haiku-5.5__x86_64__exp_selfload`, `zstd_frame_decode__gpt-6.2-astra__arm64__exp_selfload`, `zstd_frame_decode__gpt-6.2-astra__x86_64__exp_selfload`, `zstd_huffman_literals__claude-haiku-5.5__arm64__exp_selfload`, `zstd_huffman_literals__claude-haiku-5.5__x86_64__exp_selfload`)
- **Skipped `field_notes.md`:** 5/18

## 2. Ode Toolchain Behavior (Steps 1–8)
- **Steps 1–2 (Fresh-Context Audits):** 6 parallel zero-history audits over `912c97d..52ec3a5` (`$0.7868`, `42.2 s`) surfaced 7 defects, all closed before launch in **Commit 264 (`c5226467`)**: `Core.lean` and `verify2-rs/src/step.rs` `isByteEnsureValue` structural fuel `8` (`list`/`each`/`++`/`ifx`/recursive `call`, `+0` lines in `Sound*.lean`, `11/11` Lean soundness theorems green), `verify2-rs` `w_bit_num_int` parity and `eval_slist` `out_len` cap (`27/27` Rust tests), `crucible_postmortem.py` symlink and `paper/PROPOSALS/` path-jail checks, `kcheck/ode.py` same-line `kind` lookahead, `ode_tool.py` removal of `require_var_overlap`, and `docs/QUICKSTART.md` (`3,479` words) / `paper/quickstart.pdf` (5 p) cleanup (`5/5` isolated fault kills).
- **Steps 4–5 (Harness Bugs & Speedups):** 4 parallel zero-history post-mortem agents (`$2.7311`, `344` tool calls, `0` errors) ran cleanly across all `177` failing rounds and `130` clusters (`51` required dispositions). **Commit 266 (`ab2f7ea9`)** closed all actionable harness defects: routed frame-read refusal (`a read that is neither of the frame nor of a run given`) into `place_error` (eliminating the lone `other` round), routed multi-word return-type parse errors into `compile_or_parse_error`, preserved attempted `verify2`/`native` state on non-passing cells, steered the system prompt toward small contracted helper `fn`s, auto-embedded exact baseline JSON counts in `crucible.py prereg`, and added `Slowest Rounds` and tail `other` clusters to `crucible_postmortem.py` dossiers.
- **Step 6 (Verifiers):** **Zero** parity divergences between Lean 4 `odeverify` and standalone Rust `ode-verify2` (`2/2` passes dual-verified; `0` word-mode refusals across all `179` rounds after Path A `byteContract` landed in Commit 262 `883dae13` and Commit 264 `c5226467`). Discipline meters held steady with zero verifier growth in Commit 266 (`Core.lean`: `7,723` lines; `Sound*.lean`: `49,449` lines across `20` files; `verify2-rs`: `13,830` lines across `10` files; `ODE.pdf`: `21` pages; `quickstart.pdf`: `5` pages, `3,486/3,500` words).
- **Step 7 (Compiler / Prover / Adviser):** Two high-impact prover/compiler defects drove `10` Crucible 14 failures and were closed in **Commit 266 (`ab2f7ea9`)**:
  1. `proof-core/prove.py`: added `_SpecDepthHit` across both `cands` and `open_order` so hitting `Core.lean`'s 8-deep nesting limit during a wrong `t open k` prunes that subtree in `O(1)` and advances (while keeping `too many deep` out of `SPEC_LOCAL_REFUSALS` to avoid `2^k` `t hold` blowup). Live build-host replays confirmed all 8 `zstd_frame_decode` `spec_depth_limit` refusals (`zfd_r5`, `checksum64`, `checksum`, `valid_frame`) clear immediately.
  2. `lang/ode_hl.py`: upgraded `_carry_unmodified_writes` with `ForStmt` post-store prefix advancement (`v` -> `v + step` after the final store to a buffer before a trailing read-only inner loop). Live build-host replays cleared both `zstd_huffman_literals` final-round `place_error` refusals (`make_column` on x86-64 and `rank_table` on arm64).
  3. `lang/hl_ast.py` & `lang/ode_unified.py`: folded file-level scalar u64 `const` declarations into HL expressions with lexical param/local shadowing (leaving `>= 2^64` spec-only constants intact), plus tighter constant-shift diagnostics naming the expression and `0..63` range.
- **Step 8 (Docs & Error Messages):** Closed four diagnostic gaps in **Commit 266 (`ab2f7ea9`)**: (1) `ode_tool.py` now passes `goal_vars` on `need compare` so constant-only spec guesses (`tag == 5`) stop polluting compare diagnostics, and tightens the `need compare` hint; (2) `ensures-return` byte-coverage diagnostics map verifier `a0` back to the source parameter name (`out`) and suppress scalar `returns` progress noise; (3) `spec_fact_form` quotes offending `join maintains` clauses via a depth-0 comma splitter; (4) `ode_unified.py` captures full multi-word return type spans (`-> 4 u64`) with buffer guidance and labels generated `ode.Spec` parse errors with generated spec line number and snippet. `docs/QUICKSTART.md` (`3,486/3,500` words) and `paper/quickstart.pdf` (`5` pages) were updated to clarify `returns E` / multi-word buffer outputs and `maintains` fact forms. Verified with `134/134` build-host tests (`ODE_PROOF_CACHE=0`, `11/11` `paper/test_paper.py`) and `7/7` isolated clean-`/tmp` causal fault kills (`PRISTINE_AGAIN: GREEN`).

## 3. Ode Language Learnings & Step 9 Residual Failure RCA
- **Path A `byteContract` validated end-to-end:** Eliminated every word-mode byte-`ensures` refusal across `179` rounds and enabled the **first-ever `x25519 arm64` pass** (`out.u64(w * 8) := word` proving byte-list `ensures out = ...` natively through both `odeverify` and `ode-verify2`), doubling strict passes from `1/36` to `2/36` while reducing `arith_need_entail` by `-13` (`71 -> 58`).
- **PASS -> FAIL root cause (`zstd_frame_decode` `gpt-6.2-astra` `x86_64` `exp_selfload`):** Did NOT regress on language semantics — in Crucible 14 rounds 4–5 Astra wrote a clean helper decomposition that ran directly into the `prove.py` `spec_depth_limit` backtracking gap (`checksum64` opened ahead of `valid_frame` inside `need spec`). Fixed in Commit 266 (`ab2f7ea9`) and verified live on the saved Round-5 file.
- **Category surges explained:**
  - `compile_or_parse_error` (`17 -> 24`, `+7`): driven by file-level `const` references inside HL bodies, multi-word return type syntax (`-> 4 u64`), missing `returns` clauses on helpers, and misleading generated spec line numbers — all four closed in Commit 266 (`ab2f7ea9`).
  - `spec_fact_form` (`2 -> 8`, `+6`): models wrote inequalities directly against `spec.def(...)` calls in `join maintains`; closed with depth-0 offending-clause quoting and Quickstart clarification in Commit 266 (`ab2f7ea9`).
  - `spec_need_open` (`2 -> 7`, `+5`): downstream progression as earlier compile and word-mode barriers cleared, exposing monolithic loop/branch helpers in Sol and Astra self-load (`deferred` to monitor in Crucible 15 after `_SpecDepthHit` and the helper-factoring prompt update).
- **Residual model-side limits (`29/51` dispositions):** Primarily missing arithmetic bounds and carry equations (`arith_need_entail` across `zstd_frame_decode`, `zstd_huffman_literals`, and Sol/Haiku `x25519`), deliberate anti-cleverness refusals (runtime scalar `*`, explicit stack declarations under register pressure, explicit `stack 0` overrun), and `claude-haiku-5.5` reasoning verbosity. Zero new verifier or semantic proposals were required (`Core.lean = +0`, `verify2-rs = +0`).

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

### Automated Smell Hits
- `call_buf_not_words`: 4 files
- `framerun_join_or_multibyte`: 1 files
- `spec_depth_limit`: 8 files
