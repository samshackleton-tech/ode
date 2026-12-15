# Ode Crucible Report: `crucible23-ode2-huff-x25519-zfd-c642`

## 1. Meta (Harness, Spend, Concurrency, Self-Loaded Experience)
- **Cells:** 36 | **Strict passes:** 5/36 | **Verify2:** 5 | **Native:** 5 | **Spend:** `$25.9505`

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `claude-haiku-5.5` | `gpt-6.2-astra` | `gpt-6.2-sol` | All models |
| --- | --- | :---: | :---: | :---: | ---: |
| crucible23-ode2-huff-x25519-zfd-c642 | `x25519` | 🟥🟥🟥🟥 ($0.021 · 62.7s api · 143.1s ode) | 🟩🟥🟥🟥 ($1.826 · 238.2s api · 192.4s ode) | 🟥🟥🟥🟥 ($0.819 · 454.1s api · 111.5s ode) | **1/12** ($0.889 · 251.7s api · 149.0s ode) |
| crucible23-ode2-huff-x25519-zfd-c642 | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.029 · 131.2s api · 4.9s ode) | 🟩🟩🟩🟩 ($1.116 · 152.4s api · 20.9s ode) | 🟥🟥🟥🟥 ($0.396 · 309.4s api · 31.8s ode) | **4/12** ($0.514 · 197.6s api · 19.2s ode) |
| crucible23-ode2-huff-x25519-zfd-c642 | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.021 · 91.9s api · 9.3s ode) | 🟥🟥🟥🟥 ($1.695 · 243.5s api · 30.7s ode) | 🟥🟥🟥🟥 ($0.563 · 454.5s api · 11.6s ode) | **0/12** ($0.760 · 263.3s api · 17.2s ode) |
| **All Crucibles** | **All tasks** | **0/12** ($0.024 · 95.3s api · 52.4s ode; tot $0.29) | **5/12** ($1.546 · 211.4s api · 81.3s ode; tot $18.55) | **0/12** ($0.593 · 406.0s api · 51.6s ode; tot $7.11) | **5/36** ($0.721; tot $25.95) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| crucible23-ode2-huff-x25519-zfd-c642 | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.024 | 95.3 s | 52.4 s | **147.7 s** | $0.29 |
| crucible23-ode2-huff-x25519-zfd-c642 | `gpt-6.2-astra` | 🟩🟩🟥🟥🟩🟥🟥🟩🟥🟥🟩🟥 | 5/12 (41.7%) | $1.546 | 211.4 s | 81.3 s | **292.7 s** | $18.55 |
| crucible23-ode2-huff-x25519-zfd-c642 | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.593 | 406.0 s | 51.6 s | **457.6 s** | $7.11 |
| **crucible23-ode2-huff-x25519-zfd-c642** | **All models** | — | **5/36 (13.9%)** | **$0.721** | **237.5 s** | **61.8 s** | **299.3 s** | **$25.95** |

### crucible23-ode2-huff-x25519-zfd-c642 — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.020 | 73.0 s | 260.7 s | **333.7 s** |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.021 | 67.4 s | 144.9 s | **212.4 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.026 | 61.8 s | 119.4 s | **181.1 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.019 | 48.5 s | 47.5 s | **96.0 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟩 PASS | $1.226 | 142.3 s | 291.8 s | **434.1 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.944 | 263.7 s | 172.5 s | **436.2 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $2.163 | 279.0 s | 180.8 s | **459.8 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.972 | 267.8 s | 124.5 s | **392.4 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.689 | 572.5 s | 70.1 s | **642.6 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.915 | 485.1 s | 149.2 s | **634.3 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.774 | 312.4 s | 79.6 s | **391.9 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.897 | 446.4 s | 147.2 s | **593.6 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.032 | 164.1 s | 11.2 s | **175.3 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.026 | 103.6 s | 2.0 s | **105.6 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.032 | 142.1 s | 2.1 s | **144.2 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.025 | 115.0 s | 4.2 s | **119.2 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟩 PASS | $1.032 | 163.7 s | 19.3 s | **183.0 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟩 PASS | $1.215 | 169.8 s | 21.3 s | **191.0 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟩 PASS | $1.064 | 132.4 s | 22.5 s | **154.9 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟩 PASS | $1.153 | 143.6 s | 20.5 s | **164.2 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.384 | 314.6 s | 16.8 s | **331.4 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.365 | 283.0 s | 58.2 s | **341.2 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.427 | 330.6 s | 38.1 s | **368.7 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.409 | 309.3 s | 14.3 s | **323.6 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.019 | 71.8 s | 10.2 s | **82.0 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.029 | 147.7 s | 4.7 s | **152.4 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.021 | 71.6 s | 10.7 s | **82.3 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.018 | 76.5 s | 11.5 s | **87.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.668 | 252.4 s | 43.2 s | **295.6 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.609 | 233.7 s | 31.1 s | **264.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.778 | 263.6 s | 45.4 s | **309.1 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.727 | 224.3 s | 3.2 s | **227.5 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.611 | 510.3 s | 4.3 s | **514.6 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.490 | 394.2 s | 3.0 s | **397.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.571 | 451.3 s | 35.1 s | **486.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.580 | 462.1 s | 3.9 s | **465.9 s** |

### Paired Baseline Delta (`results-crucible22-ode2-huff-x25519-zfd-c306.json` -> `results-crucible23-ode2-huff-x25519-zfd-c642.json`)
- **Matched cells:** 36 | **Strict passes:** 1 -> **5** (+4) | **Spend:** `$28.36` -> `$25.95`
- **FAIL -> PASS flips:** `x25519`/gpt-6.2-astra/arm64/exp_prompt, `zstd_frame_decode`/gpt-6.2-astra/arm64/exp_prompt, `zstd_frame_decode`/gpt-6.2-astra/x86_64/exp_prompt, `zstd_frame_decode`/gpt-6.2-astra/x86_64/exp_selfload
- **Passing in both:** `zstd_frame_decode`/gpt-6.2-astra/arm64/exp_selfload

| Failure / Round Category | Baseline | Current | Delta |
| --- | ---: | ---: | ---: |
| `trace_refusal` | 5 | 22 | **+17** |
| `arith_need_entail` | 57 | 43 | **-14** |
| `arith_need_compare` | 43 | 34 | **-9** |
| `passed` | 1 | 5 | **+4** |
| `reg_alloc_no_free_reg` | 12 | 8 | **-4** |
| `other` | 0 | 2 | **+2** |
| `call_contract_args` | 1 | 2 | **+1** |
| `concrete_counterexample` | 2 | 1 | **-1** |
| `place_error` | 8 | 7 | **-1** |
| `spec_fact_form` | 1 | 0 | **-1** |
| `spec_need_open` | 1 | 2 | **+1** |
| `stack_budget_exceeded` | 4 | 5 | **+1** |
| `compile_or_parse_error` | 35 | 35 | **+0** |
| `no_candidate` | 2 | 2 | **+0** |
| `unsupported_spec_or_hl` | 7 | 7 | **+0** |

### Self-Load Experience Audit (`exp_selfload` vs `exp_prompt`)
- **Matched pairs:** 18 | **Passes:** `exp_selfload` 2/18 vs `exp_prompt` 3/18 | **Latency:** `exp_selfload` faster on 12/18 pairs by active wall time (API+tool mean: 289.2s vs 309.5s)
- **No LOAD turns issued:** 1/18 (`zstd_frame_decode__claude-haiku-5.5__arm64__exp_selfload`)
- **Skipped `field_notes.md`:** 1/18

## 2. Ode Toolchain Behavior (Steps 1–8)
- **Steps 1–2 (Fresh-Context Audits):** 6 zero-history bug + Two-Way Wirth audits across `ac1d99b..73ead3b` (`$0.8733`) landed in `09c2d76`: fixed a HIGH signed-`i64` stack-overflow soundness bug in Rust `verify2-rs/src/exec.rs` (`i128` arithmetic + `step_call_refuses_i64_stack_overflow`), fixed `lang/ode2_ocl.py` non-word call-argument wrap widths (`u8`/`u16`/`u32`), derived `build-exec` prover parameters directly from Carol's `.ocl` (`parse_exec_contract_params`), and tightened reliance-set docs. Crucible 23 4-agent post-mortem ran across all 102 clusters and 40 required dispositions (`$2.4785`, `POSTMORTEM_GATE_OK`).
- **Steps 4–5 (Harness Bugs & Speedups):** All 6/6 `--dry-run --no-ref-cache` reference controls passed `ode pack`, `ode audit`, `ode-verify2`, and real-silicon native tests (`50/50`, `56/56`, `26/26`). Suite finished 36/36 cells in `19.5m` (`1,171.0s`, `$25.95`, `-$2.41` vs. C22) with zero truncations and zero API-error rounds. `e8d4580` classified both Crucible 23 `other` refusals (`call output must cover whole` -> `call_write_contract`; `a write at a place not known apart from one written before` -> `place_error`) and rebalanced `_LPT_TASK_WEIGHT`/`_LPT_MODEL_WEIGHT` so slow `x25519` Sol/Astra cells launch in Wave 1 instead of waiting 778 s behind fast Haiku cells.
- **Step 6 (Verifiers):** Zero `odeverify` vs. `ode-verify2` disagreements across all 5 strict passes (`verify2=5/5`, `native=5/5`). `e8d4580` removed the Rust-only omitted-`t carry` shortcut (`direct_rows`) in `proof-core/verify2-rs/src/expr.rs`, closing Reports 105/131 with `M2 <= 0` (`cargo test` 41/41 OK; `test_sound.py` 3/3 OK; 11/11 protected Lean pure theorems intact).
- **Step 7 (Compiler / Prover / Adviser):** `e8d4580` coalesced redundant `join invariant` immediately preceding a loop header at the exact same PC when the loop invariant covers its facts (`compile_or_parse_error_ff3fc2ab`, 9 rounds, verified `shown` on both x86-64 and AArch64), rejected bare local-array prefix RHS `out[0..i] == buf[0..i]` at lowering (`place_error_20746d18`), cited the actual `decreases` measure on post-update joins (`compile_or_parse_error_cd5e7eef`), and accepted contextual `fn mix`/`spec fn mix` in `lang/ode2_parse.py`.
- **Step 8 (Docs & Error Messages):** `e8d4580` clarified `requires` diagnostics in `lang/ode2_lower.py` (distinguishing supported `p.f < CONST` bounds from field-to-field relations and `spec fn` calls), tightened `if`/`while` trace refusal advice in `lang/ode2_type.py` (explaining the `+17` `trace_refusal` shift without weakening trace policy), and updated `docs/QUICKSTART.md` in place (`3,442` words, below `3,500` cap). Added causal dual-ISA suite `lang/test_crucible23_fixes.py` (5/5 OK; full WH `./run-tests.sh` 339 passed, 3 skipped).

## 3. Ode Language Learnings & Step 9 Residual Failure RCA
- **5× pass-rate jump (`1/36 -> 5/36`, `+4` FAIL -> PASS flips, `0` PASS -> FAIL regressions):** `gpt-6.2-astra` swept **4/4 (100%)** on `zstd_frame_decode` across both x86-64 (`3,652 B`, `4,005 B`) and AArch64 (`3,252 B`, `3,852 B`, half the reference size) and achieved the **first pure Ode 2.0 `x25519` strict pass** (`arm64`, `22 fns`, `1,672 insns`, `6,812 B`, `verify2=True`, `native=pass 26/26`), while `arith_need_entail` fell `57 -> 43` (`-14`), `arith_need_compare` fell `43 -> 34` (`-9`), and `reg_alloc_no_free_reg` fell `12 -> 8` (`-4`).
- **Residual frontier (`zstd_huffman_literals` 0/12 and X25519 x86-64):** Passing candidates sometimes traded speed for simpler scalar proof boundaries (e.g. X25519 recomputing the ladder per limb view; frame decode reparsing headers per output byte). Clearing `compile_or_parse_error_ff3fc2ab` (9 rounds) removes a frequent repair stall with `M1 = 0, M2 = 0`; the next offline M2 = 0 prover study targets bounded proof-only splitting on `need compare` (`e7edec24`) and goal-first search ordering on `smallmul` (`75a3b70d`), while keeping Huffman table composition within aligned whole-cell helper boundaries.

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:arith_need_compare_e7edec24` | `arith_need_compare` | 34 (6) | `deferred` | Mixed bucket: includes stubbed Haiku entries plus genuine branchless equality comparisons on `did_size`/X25519 carries;  |
| `cluster:arith_need_entail_75a3b70d` | `arith_need_entail` | 2 (2) | `deferred` | Astra `smallmul`/`a24` hit search limit across 580 limb facts while its passing sibling factored the 17-step proof into  |
| `cluster:compile_or_parse_error_ff3fc2ab` | `compile_or_parse_error` | 9 (1) | `fixed` | `e8d4580` — Coalesced redundant join invariant immediately preceding a loop header at the exact same PC when the loop invariant cove |
| `cluster:arith_need_entail_63c4d729` | `arith_need_entail` | 4 (1) | `model_limit` | Sol x86-64 frame decoder payload copy loop named top-level `raw_payload` without carrying `hdr_ok` and parsed offset int |
| `cluster:compile_or_parse_error_789a6336` | `compile_or_parse_error` | 4 (1) | `model_limit` | Intentional Ode explicit call-order rule: candidate embedded runtime calls inside compound expressions instead of bindin |
| `cluster:arith_need_entail_48d288d1` | `arith_need_entail` | 3 (1) | `model_limit` | Haiku Huffman candidate omitted the `ltype <= 1` guard before taking the raw/RLE path. |
| `cluster:call_contract_args_0702bd22` | `call_contract_args` | 2 (1) | `deferred` | Sol x86-64 X25519 filled local `Loose` records field-by-field before `accumulate`; deferred to exact replay of lowered f |
| `cluster:spec_need_open_4bbceaa1` | `spec_need_open` | 2 (1) | `model_limit` | Sol arm64 X25519 combined four simultaneous `mul_start == mul51_loop` equalities in one invariant without factoring the  |
| `cluster:arith_need_entail_28d412c8` | `arith_need_entail` | 1 (1) | `model_limit` | Sol x86-64 Huffman candidate omitted `p + offset <= src.len` pointer-wrap guard in loop invariant. |
| `cluster:arith_need_entail_44b378c2` | `arith_need_entail` | 1 (1) | `model_limit` | Haiku x86-64 frame decoder omitted the `n >= 16` loop-exit relation between the XXH64 stripe loop and tail return. |
| `cluster:arith_need_entail_6b67efd7` | `arith_need_entail` | 1 (1) | `model_limit` | Sol arm64 frame decoder selfload omitted the validity case in its output-prefix loop invariant back-edge. |
| `cluster:arith_need_entail_848cdd0e` | `arith_need_entail` | 1 (1) | `model_limit` | Sol arm64 frame decoder prompt omitted `start <= src.len` from the header helper postcondition before loop entry. |
| `cluster:arith_need_entail_be577394` | `arith_need_entail` | 1 (1) | `model_limit` | Astra arm64 Huffman candidate omitted the table-size bound invariant between weight decoding and stream decoding. |
| `cluster:arith_need_entail_c9961331` | `arith_need_entail` | 1 (1) | `model_limit` | Sol x86-64 X25519 candidate left the packed byte-to-limb carry inequality not shown at helper return. |
| `cluster:compile_or_parse_error_14303bcd` | `compile_or_parse_error` | 1 (1) | `deferred` | Haiku arm64 Huffman requested a 5,040 B single-function local frame exceeding AArch64 single-immediate `sub sp, sp, #409 |
| `cluster:compile_or_parse_error_a7d9757f` | `compile_or_parse_error` | 1 (1) | `model_limit` | Intentional Ode rule: Haiku omitted `ensures` on callable `fn select_word` (diagnostic already cites `ensures` and `inli |
| `cluster:compile_or_parse_error_cd5e7eef` | `compile_or_parse_error` | 1 (1) | `fixed` | `e8d4580` — Updated post-update join diagnostic in lang/ode_hl.py to report the actual loop decreases measure (e.g. `256 - s`) rathe |
| `cluster:compile_or_parse_error_ed55873d` | `compile_or_parse_error` | 1 (1) | `model_limit` | Sol arm64 X25519 left a bare placeholder identifier `ladder_placeholder` at top level. |
| `cluster:other_c9281865` | `other` | 1 (1) | `fixed` | `e8d4580` — Classified `a write at a place not known apart from one written before` as `place_error` in paper/EXPERIMENTS/run_suite. |
| `cluster:other_dc59fd0e` | `other` | 1 (1) | `fixed` | `e8d4580` — Classified `call output must cover whole` as `call_write_contract` in paper/EXPERIMENTS/run_suite.py (with causal primar |
| `cluster:place_error_20746d18` | `place_error` | 1 (1) | `fixed` | `e8d4580` — Rejected bare local-array slice RHS (`out[0..i] == buf[0..i]`) cleanly at the invariant source line in lang/ode2_lower.p |
| `cluster:reg_alloc_no_free_reg_99ece86d` | `reg_alloc_no_free_reg` | 1 (1) | `model_limit` | Intentional zero-hidden-spill policy: Haiku x86-64 frame decoder kept >12 scalars live simultaneously without shortening |
| `cluster:reg_alloc_no_free_reg_aa591e69` | `reg_alloc_no_free_reg` | 1 (1) | `model_limit` | Intentional zero-hidden-spill policy: Sol arm64 Huffman kept >10 callee-saved scalars (`q2`) live across helper calls wi |
| `cluster:unsupported_spec_or_hl_4d2425ee` | `unsupported_spec_or_hl` | 1 (1) | `fixed` | `e8d4580` — Clarified `requires` diagnostic in lang/ode2_lower.py and docs/QUICKSTART.md to distinguish accepted constant bounds (`p |
| `cluster:unsupported_spec_or_hl_c18df769` | `unsupported_spec_or_hl` | 1 (1) | `fixed` | `e8d4580` — Clarified `requires` diagnostic in lang/ode2_lower.py and docs/QUICKSTART.md to distinguish constant bounds (`p.f < CONS |
| `cluster:arith_need_entail_853f8da2` | `arith_need_entail` | 6 (0) | `model_limit` | Intermediate Astra frame decoder R2 rounds omitted header case split; all four Astra cells resolved this and passed stri |
| `cluster:trace_refusal_cbda9b9b` | `trace_refusal` | 3 (0) | `fixed` | `e8d4580` — Tightened `if` trace refusal diagnostic in lang/ode2_type.py and docs/QUICKSTART.md so authors see that local `trace` an |
| `cluster:arith_need_entail_5773487a` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate X25519 R4 rounds omitted loop-count lower bound on `n`. |
| `cluster:arith_need_entail_781eb5bd` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate Sol arm64 X25519 R3-R4 rounds left a carry-bit bound not shown. |
| `cluster:arith_need_entail_e13393f8` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate Astra arm64 frame decoder R3-R4 rounds missed checksum length guard `src_len >= 8`; both cells fixed it and |
| `cluster:compile_or_parse_error_34ea6372` | `compile_or_parse_error` | 2 (0) | `model_limit` | Intentional Ode rule: Haiku used `if`/`else` as a runtime value expression instead of a statement or `select(...)`. |
| `cluster:compile_or_parse_error_69ff6161` | `compile_or_parse_error` | 2 (0) | `model_limit` | Intentional Ode rule: Haiku initialized `var` with `=` instead of `:=`. |
| `cluster:no_candidate_1bb6891c` | `no_candidate` | 2 (0) | `model_limit` | Haiku x86-64 X25519 emitted prose-only replies on R1-R2 before recovering a `.ode` candidate on R3. |
| `cluster:stack_budget_exceeded_460fb32f` | `stack_budget_exceeded` | 2 (0) | `model_limit` | Haiku x86-64 frame decoder declared `stack(32)` for a helper needing 80 B; diagnostic already gave exact breakdown and d |
| `cluster:stack_budget_exceeded_d566ae5f` | `stack_budget_exceeded` | 2 (0) | `model_limit` | Haiku arm64 declared `stack(0)` for a helper needing 16 B; diagnostic already gave exact breakdown and declaration line. |
| `cluster:trace_refusal_dbfbb957` | `trace_refusal` | 2 (0) | `fixed` | `e8d4580` — Tightened `while` trace refusal diagnostic in lang/ode2_type.py and docs/QUICKSTART.md with actionable guidance to drive |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_prompt` | `meta_speedup` | 5 (0) | `fixed` | `e8d4580` — Rebalanced LPT scheduling weights in paper/EXPERIMENTS/run_suite.py (`x25519` + `gpt-6.2-sol`/`gpt-6.2-astra` launch bef |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_selfload` | `meta_speedup` | 5 (0) | `fixed` | `e8d4580` — Rebalanced LPT scheduling weights in paper/EXPERIMENTS/run_suite.py so slow `x25519` Sol/Astra cells enter Wave 1 immedi |
| `straggler:x25519__gpt-6.2-sol__x86_64__exp_selfload` | `meta_speedup` | 5 (0) | `fixed` | `e8d4580` — Rebalanced LPT scheduling weights in paper/EXPERIMENTS/run_suite.py so slow `x25519` Sol/Astra cells enter Wave 1 immedi |
| `surge:trace_refusal` | `trace_refusal` | 22 (0) | `fixed` | `e8d4580` — Audited the +17 trace_refusal surge (5 -> 22): valid refusals on candidates branching or looping on non-trace locals (`n |
