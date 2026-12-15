# Ode Crucible Report: `crucible25-ode2-huff-x25519-zfd-c646`

## 1. Meta (Harness, Spend, Concurrency, Self-Loaded Experience)
- **Cells:** 36 | **Strict passes:** 8/36 | **Verify2:** 8 | **Native:** 8 | **Spend:** `$27.0142`

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `claude-haiku-5.5` | `gpt-6.2-astra` | `gpt-6.2-sol` | All models |
| --- | --- | :---: | :---: | :---: | ---: |
| crucible25-ode2-huff-x25519-zfd-c646 | `x25519` | 🟥🟥🟥🟥 ($0.020 · 81.2s api · 81.6s ode) | 🟩🟥🟩🟥 ($2.072 · 213.2s api · 325.0s ode) | 🟥🟥🟥🟥 ($0.736 · 612.2s api · 218.3s ode) | **2/12** ($0.943 · 302.2s api · 208.3s ode) |
| crucible25-ode2-huff-x25519-zfd-c646 | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.029 · 139.4s api · 4.4s ode) | 🟥🟩🟩🟩 ($1.205 · 135.4s api · 25.0s ode) | 🟩🟩🟥🟩 ($0.344 · 260.5s api · 35.0s ode) | **6/12** ($0.526 · 178.4s api · 21.5s ode) |
| crucible25-ode2-huff-x25519-zfd-c646 | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.026 · 117.1s api · 8.9s ode) | 🟥🟥🟥🟥 ($1.746 · 198.9s api · 35.3s ode) | 🟥🟥🟥🟥 ($0.575 · 464.6s api · 36.2s ode) | **0/12** ($0.782 · 260.2s api · 26.8s ode) |
| **All Crucibles** | **All tasks** | **0/12** ($0.025 · 112.6s api · 31.6s ode; tot $0.30) | **5/12** ($1.674 · 182.5s api · 128.4s ode; tot $20.09) | **3/12** ($0.552 · 445.8s api · 96.5s ode; tot $6.62) | **8/36** ($0.750; tot $27.01) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| crucible25-ode2-huff-x25519-zfd-c646 | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.025 | 112.6 s | 31.6 s | **144.2 s** | $0.30 |
| crucible25-ode2-huff-x25519-zfd-c646 | `gpt-6.2-astra` | 🟩🟥🟥🟥🟩🟥🟩🟩🟥🟥🟩🟥 | 5/12 (41.7%) | $1.674 | 182.5 s | 128.4 s | **310.9 s** | $20.09 |
| crucible25-ode2-huff-x25519-zfd-c646 | `gpt-6.2-sol` | 🟥🟩🟥🟥🟩🟥🟥🟥🟥🟥🟩🟥 | 3/12 (25.0%) | $0.552 | 445.8 s | 96.5 s | **542.3 s** | $6.62 |
| **crucible25-ode2-huff-x25519-zfd-c646** | **All models** | — | **8/36 (22.2%)** | **$0.750** | **247.0 s** | **85.5 s** | **332.5 s** | **$27.01** |

### crucible25-ode2-huff-x25519-zfd-c646 — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.019 | 67.0 s | 1.7 s | **68.7 s** |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.014 | 55.9 s | 96.5 s | **152.4 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.025 | 93.7 s | 224.8 s | **318.4 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.023 | 108.3 s | 3.5 s | **111.8 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟩 PASS | $1.881 | 187.7 s | 428.8 s | **616.5 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.891 | 201.7 s | 276.0 s | **477.7 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟩 PASS | $2.341 | 241.3 s | 388.9 s | **630.2 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $2.177 | 222.1 s | 206.4 s | **428.5 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.719 | 601.4 s | 202.6 s | **804.0 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.720 | 597.7 s | 177.8 s | **775.5 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.771 | 638.2 s | 265.0 s | **903.2 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.736 | 611.5 s | 227.8 s | **839.3 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.034 | 178.6 s | 6.7 s | **185.3 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.026 | 125.8 s | 2.3 s | **128.2 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.033 | 152.1 s | 5.9 s | **158.0 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.024 | 101.1 s | 2.8 s | **104.0 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.438 | 168.7 s | 34.3 s | **202.9 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟩 PASS | $0.862 | 89.7 s | 19.1 s | **108.8 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟩 PASS | $1.143 | 115.9 s | 22.2 s | **138.2 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟩 PASS | $1.376 | 167.2 s | 24.3 s | **191.5 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟩 PASS | $0.446 | 366.6 s | 42.5 s | **409.1 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟩 PASS | $0.241 | 174.1 s | 28.7 s | **202.8 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.398 | 299.0 s | 39.4 s | **338.4 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟩 PASS | $0.290 | 202.3 s | 29.3 s | **231.6 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.018 | 72.5 s | 9.9 s | **82.4 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.030 | 163.7 s | 5.5 s | **169.1 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.022 | 78.8 s | 10.0 s | **88.7 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.032 | 153.6 s | 10.1 s | **163.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.710 | 196.0 s | 34.1 s | **230.1 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.859 | 221.2 s | 49.5 s | **270.7 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.629 | 159.8 s | 19.0 s | **178.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.785 | 218.4 s | 38.9 s | **257.3 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.566 | 465.1 s | 42.6 s | **507.7 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.560 | 453.3 s | 50.8 s | **504.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.558 | 444.2 s | 12.8 s | **457.0 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.616 | 495.9 s | 38.6 s | **534.5 s** |

### Paired Baseline Delta (`results-crucible24-ode2-huff-x25519-zfd-c645.json` -> `results-crucible25-ode2-huff-x25519-zfd-c646.json`)
- **Matched cells:** 36 | **Strict passes:** 5 -> **8** (+3) | **Spend:** `$25.76` -> `$27.01`
- **FAIL -> PASS flips:** `x25519`/gpt-6.2-astra/arm64/exp_prompt, `x25519`/gpt-6.2-astra/x86_64/exp_prompt, `zstd_frame_decode`/gpt-6.2-sol/arm64/exp_selfload, `zstd_frame_decode`/gpt-6.2-sol/x86_64/exp_selfload
- **PASS -> FAIL flips:**
  - `zstd_frame_decode` `gpt-6.2-astra` `arm64` `exp_prompt`: `['arith_need_entail', 'arith_need_entail', 'arith_need_entail', 'passed']` -> `['arith_need_entail', 'arith_need_entail', 'arith_need_compare', 'arith_need_entail', 'arith_need_entail']`
- **Passing in both:** `zstd_frame_decode`/gpt-6.2-astra/arm64/exp_selfload, `zstd_frame_decode`/gpt-6.2-astra/x86_64/exp_prompt, `zstd_frame_decode`/gpt-6.2-astra/x86_64/exp_selfload, `zstd_frame_decode`/gpt-6.2-sol/arm64/exp_prompt

| Failure / Round Category | Baseline | Current | Delta |
| --- | ---: | ---: | ---: |
| `compile_or_parse_error` | 39 | 23 | **-16** |
| `place_error` | 15 | 5 | **-10** |
| `reg_alloc_no_free_reg` | 8 | 15 | **+7** |
| `arith_need_compare` | 15 | 21 | **+6** |
| `arith_need_entail` | 61 | 66 | **+5** |
| `stack_budget_exceeded` | 0 | 4 | **+4** |
| `trace_refusal` | 11 | 15 | **+4** |
| `passed` | 5 | 8 | **+3** |
| `other` | 1 | 3 | **+2** |
| `spec_fact_form` | 2 | 0 | **-2** |
| `spec_need_open` | 6 | 4 | **-2** |
| `call_contract_args` | 3 | 4 | **+1** |
| `concrete_counterexample` | 1 | 2 | **+1** |
| `kept_reg_refusal` | 1 | 0 | **-1** |
| `no_candidate` | 2 | 1 | **-1** |
| `prover_fast_fail` | 1 | 0 | **-1** |
| `unsupported_spec_or_hl` | 2 | 2 | **+0** |

### Self-Load Experience Audit (`exp_selfload` vs `exp_prompt`)
- **Matched pairs:** 18 | **Passes:** `exp_selfload` 4/18 vs `exp_prompt` 4/18 | **Latency:** `exp_selfload` faster on 11/18 pairs by active wall time (API+tool mean: 314.0s vs 351.0s)
- **No LOAD turns issued:** 0/18
- **Skipped `field_notes.md`:** 0/18

## 2. Ode Toolchain Behavior (Steps 1–8)
- **Steps 1–2 (Fresh-Context Audits):** 6 zero-history bug + Two-Way Wirth audits across `f4f38da..5e13778` (`$0.4522`) landed in `87814d1`: recursively resolved forwarding `spec fn` `le_bytes` widths and factored nested products via `math.gcd` in `lang/ode2_lower.py`, extracted shared `_try_expand_inline_stmt` in `lang/ode2_proto.py`, required all named variables in `need compare` goals to be `trace`-authorized before advising a branch in `lang/ode_tool.py`, and narrowed `<<<`/`==>` lexer messages in `lang/ode2_parse.py`. Crucible 25 4-agent post-mortem ran across all 100 clusters and 53 required dispositions (`$2.6421`, `POSTMORTEM_GATE_OK`).
- **Steps 4–5 (Harness Bugs & Speedups):** All 6/6 `--dry-run --no-ref-cache` reference controls passed `ode pack`, `ode audit`, `ode-verify2`, and real-silicon native tests (`50/50`, `26/26`, `56/56`). Live suite finished 36/36 cells in `17.7m` (`1,061.3s`, **-159.5 s / -13.1% faster than C24**, `$27.01`) with zero output-length truncations, zero API-error rounds, and **18/18 (100%)** self-load compliance (`exp_selfload` 4/18 vs `exp_prompt` 4/18, faster on 11/18 pairs). `ff18e65` classified all three Crucible 25 `other` refusals (`takes another number of things` and C-ABI argument-count limits) as `compile_or_parse_error`.
- **Step 6 (Verifiers):** Zero `odeverify` vs. `ode-verify2` disagreements across all **8/8** strict passes (`verify2=8/8`, `native=8/8`, including both x86-64 and AArch64 `x25519` at 26/26 native and six `zstd_frame_decode` builds at 50/50 native). `M2 = 0`; `test_sound.py` 3/3 OK; all 11 protected Lean pure theorems intact.
- **Step 7 (Compiler / Prover / Adviser):** Crucible 24's 4 real compiler/prover fixes (`5e13778`) eliminated `kept_reg_refusal` (`1 -> 0`), eliminated `spec_fact_form` (`2 -> 0`), cut `compile_or_parse_error` by **-16** (`39 -> 23`), cut `place_error` by **-10** (`15 -> 5`), and propelled strict passes from **`5/36 -> 8/36`**. Post-run `ff18e65` (`M1 = 0, M2 = 0`) preserved declared narrow integer bounds (`u8 <= 255`, `u16 <= 65535`, `u32 <= 2^32 - 1`) for local scalars named in `join invariant` (`lang/ode2_lower.py`, `lang/ode_hl.py`), turning Crucible 25's sole pass-to-fail flip (`zstd_frame_decode` arm64 Astra R5) into `shown` in both Lean 4 and Rust in `7.97 s`, and added lowering-time `spec fn` arity checking (`19.9 s -> 0.05 s`).
- **Step 8 (Docs & Error Messages):** `ff18e65` added a direct named-return `ensures` diagnostic (`-> (r: T)` advises `ensures r == ...`), replaced the misleading exact-`*` table note in `lang/ode_hl.py`, documented `&[T]` `(ptr, len)` expansion in `lang/hl_alloc.py` C-ABI errors, and updated `docs/QUICKSTART.md` in place (`3,489` words, below `3,500` cap). Added causal dual-ISA suite `lang/test_crucible25_fixes.py` (4/4 OK; full WH `./run-tests.sh` **351 passed, 3 skipped**).

## 3. Ode Language Learnings & Step 9 Residual Failure RCA
- **All-time pure Ode 2.0 record (`5/36 -> 8/36`, `+4` FAIL -> PASS flips, sole PASS -> FAIL fixed in `ff18e65`):** `gpt-6.2-astra` passed **`x25519` on BOTH AArch64 (`6,632 B`, 26/26 native) AND x86-64 (`7,282 B`, 26/26 native — first pure Ode 2.0 x86-64 X25519 strict pass!)**, while `gpt-6.2-sol` jumped `1/12 -> 3/12` (passing `zstd_frame_decode` on both AArch64 for `$0.24`/`$0.45` and x86-64 for `$0.29`, including a 14-fn `3,948 B` materialized-checksum decoder).
- **Step 9 frontier (speed & Huffman):** Both passing `x25519` solutions compute the ladder once per scalar output word (8× work) because scalar selectors isolate proofs cheaply; piloting a single whole-output ladder contract (`M1 = 0, M2 = 0`) and a forward materialized payload in `zstd_frame_decode` targets runtime speed without verifier growth. For `zstd_huffman_literals` (0/12; reference passes 56/56 native on both ISAs), closing `join` type-width bounds (`ff18e65`) clears the header bound drop, leaving symbol-table lookup factoring (`1d1263a8`) and per-interval local-buffer trace diagnostics (`48d5f0a4`) as the next M2 = 0 priorities.

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:arith_need_compare_e7edec24` | `arith_need_compare` | 21 (5) | `deferred` | Mixed bucket: 11/21 rounds are incomplete Haiku placeholders (zero/513 stubs); remaining X25519 carry and nested-open co |
| `cluster:call_contract_args_0702bd22` | `call_contract_args` | 4 (3) | `deferred` | X25519 local fixed-record call matching on `plus`/`mul_done`; deferred to per-argument call-matching diagnostic and mini |
| `cluster:arith_need_entail_aff55f56` | `arith_need_entail` | 6 (1) | `deferred` | Both Astra X25519 R4s hit 40M solver steps when combining word computation with byte serialization, then passed strictly |
| `cluster:compile_or_parse_error_33eb9b85` | `compile_or_parse_error` | 4 (1) | `model_limit` | Intentional Ode explicit call-order rule: candidates embedded runtime calls directly in store values instead of binding  |
| `cluster:spec_need_open_4bbceaa1` | `spec_need_open` | 3 (1) | `deferred` | Sol x86-64 X25519 R5 hit 6,000 queries across 8 simultaneous ladder projections at a loop back-edge; single-phase helper |
| `cluster:arith_need_entail_1d1263a8` | `arith_need_entail` | 2 (1) | `model_limit` | Astra arm64 Huffman R5 did not carry the sorted-symbol lookup relation from its inner scan loops to the outer output pre |
| `cluster:arith_need_entail_b5c0dbc2` | `arith_need_entail` | 2 (1) | `fixed` | `ff18e65` — Preserved declared narrow integer type bounds (`u8 <= 255`, `u16 <= 65535`, `u32 <= 2^32 - 1`) for local scalars named i |
| `cluster:compile_or_parse_error_049ab0de` | `compile_or_parse_error` | 2 (1) | `fixed` | `ff18e65` — Replaced misleading exact-`*` table wording in `lang/ode_hl.py` with accurate constant-factor vs wrapping `*%` guidance  |
| `cluster:concrete_counterexample_e928e41d` | `concrete_counterexample` | 2 (1) | `model_limit` | Haiku x86-64 candidates produced wrong output bytes caught immediately by concrete counterexample prefilter. |
| `cluster:trace_refusal_be38ddf7` | `trace_refusal` | 2 (1) | `model_limit` | Valid trace refusal: Haiku indexed arrays using values kept out of the trace. |
| `cluster:arith_need_entail_0f36a604` | `arith_need_entail` | 1 (1) | `model_limit` | Haiku x86-64 frame decoder R5 had an inconsistent branch guard (`-1 >= 0`). |
| `cluster:arith_need_entail_248cb05a` | `arith_need_entail` | 1 (1) | `model_limit` | Astra x86-64 Huffman R5 omitted header-size headroom bound before exact addition. |
| `cluster:arith_need_entail_65daad4f` | `arith_need_entail` | 1 (1) | `model_limit` | Astra x86-64 Huffman R5 omitted byte upper bound in comparison. |
| `cluster:arith_need_entail_72ea90f6` | `arith_need_entail` | 1 (1) | `model_limit` | Astra x86-64 X25519 self-load R5 left a carry-limb relation missing at helper return. |
| `cluster:arith_need_entail_8e0e5fe9` | `arith_need_entail` | 1 (1) | `model_limit` | Sol arm64 Huffman R5 omitted the direct-weight end bound `p + n + 2 <= src_len` before entering its loop. |
| `cluster:arith_need_entail_986299e5` | `arith_need_entail` | 1 (1) | `model_limit` | Haiku arm64 frame decoder R5 omitted `p + 4 <= src_len` wrap guard. |
| `cluster:arith_need_entail_a4cb2d3d` | `arith_need_entail` | 1 (1) | `model_limit` | Sol x86-64 frame decoder R5 omitted the validated checksum length relation at the top-level return. |
| `cluster:compile_or_parse_error_00c5783f` | `compile_or_parse_error` | 1 (1) | `model_limit` | Intentional 1-to-1 `select` rule: Haiku used `&&` inside `select(...)` instead of a single comparison (clarified in Quic |
| `cluster:other_10552e40` | `other` | 1 (1) | `fixed` | `ff18e65` — Updated C-ABI register-argument diagnostic in `lang/hl_alloc.py` to note `&[T]` `(ptr, len)` expansion and root C-ABI se |
| `cluster:place_error_0e2f73d3` | `place_error` | 1 (1) | `model_limit` | Intentional memory rule: Haiku wrote to a local frame array at a symbolic index instead of passing an output parameter. |
| `cluster:stack_budget_exceeded_238546e3` | `stack_budget_exceeded` | 1 (1) | `model_limit` | Haiku arm64 frame decoder R5 declared `stack(64)` for a helper needing 160 B including callee `pay_at`. |
| `cluster:trace_refusal_48d5f0a4` | `trace_refusal` | 1 (1) | `deferred` | Sol arm64 Huffman R5 lost local-buffer trace authorization across stream loop arrival; per-interval trace origin reporti |
| `cluster:arith_need_entail_853f8da2` | `arith_need_entail` | 6 (0) | `model_limit` | Intermediate frame decoder rounds omitted header case split; 6/8 Astra+Sol frame decoder cells passed strictly. |
| `cluster:arith_need_entail_48d288d1` | `arith_need_entail` | 4 (0) | `model_limit` | Intermediate Huffman rounds omitted `ltype <= 1` guard before raw/RLE path. |
| `cluster:arith_need_entail_e13393f8` | `arith_need_entail` | 4 (0) | `model_limit` | Intermediate frame decoder rounds omitted checksum length guard `src_len >= 8`. |
| `cluster:trace_refusal_9c3b083e` | `trace_refusal` | 3 (0) | `model_limit` | Valid trace refusal on intermediate Huffman rounds branching on non-trace locals. |
| `cluster:arith_need_entail_1106947a` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate rounds missing loop index bound. |
| `cluster:arith_need_entail_204474b2` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate X25519 rounds omitted `n == 0` loop-exit relation. |
| `cluster:arith_need_entail_45d936f4` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate rounds missing slice upper bound. |
| `cluster:arith_need_entail_4946cef3` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate frame decoder rounds missing magic/header relation. |
| `cluster:arith_need_entail_63c4d729` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate frame decoder rounds missing header validity relation in payload loop. |
| `cluster:arith_need_entail_68989015` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate rounds missing subtraction underflow guard. |
| `cluster:arith_need_entail_781eb5bd` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate X25519 rounds missing 0/1 bit step relation. |
| `cluster:arith_need_entail_bf549062` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate rounds missing carry bound. |
| `cluster:compile_or_parse_error_2040c9af` | `compile_or_parse_error` | 2 (0) | `model_limit` | Intentional spec/runtime boundary: candidate invoked a `spec fn` directly in executable code. |
| `cluster:compile_or_parse_error_69ff6161` | `compile_or_parse_error` | 2 (0) | `model_limit` | Intentional syntax rule: Haiku initialized `var` with `=` instead of `:=`. |
| `cluster:compile_or_parse_error_789a6336` | `compile_or_parse_error` | 2 (0) | `model_limit` | Intentional explicit call-order rule: candidate nested runtime calls inside compound expressions. |
| `cluster:compile_or_parse_error_e34d835d` | `compile_or_parse_error` | 2 (0) | `model_limit` | Intentional spec/runtime boundary: candidate invoked a `spec fn` directly in executable code. |
| `cluster:place_error_84632a61` | `place_error` | 2 (0) | `model_limit` | Intermediate Astra x86-64 frame decoder R4 called inspection helpers after writing output bytes; R5 moved inspection bef |
| `cluster:trace_refusal_5a6ad8b1` | `trace_refusal` | 2 (0) | `model_limit` | Valid trace refusal on intermediate rounds branching on non-trace locals. |
| `cluster:other_1c074c9e` | `other` | 1 (0) | `fixed` | `ff18e65` — Added lowering-time `spec fn` call arity check in `lang/ode2_lower.py` (19.9 s -> 0.05 s) and classified `takes another  |
| `cluster:other_44bcb374` | `other` | 1 (0) | `fixed` | `ff18e65` — Updated AArch64 C-ABI 8-register diagnostic in `lang/hl_alloc.py` to note `&[T]` `(ptr, len)` expansion; classified as ` |
| `straggler:x25519__gpt-6.2-sol__x86_64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | 638 s Sol API latency + 265 s pack; decoupling API and pack worker queues plus compact repair prompts deferred to a dedi |
| `straggler:x25519__gpt-6.2-sol__x86_64__exp_selfload` | `meta_speedup` | 5 (0) | `deferred` | 611 s Sol API latency + 228 s pack; API/pack queue separation and compact repair prompts deferred. |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | 601 s Sol API latency + 203 s pack; API/pack queue separation and compact repair prompts deferred. |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_selfload` | `meta_speedup` | 5 (0) | `deferred` | 598 s Sol API latency + 178 s pack; API/pack queue separation and compact repair prompts deferred. |
| `straggler:x25519__gpt-6.2-astra__x86_64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | Passed strictly on R5 (7,282 B, 26/26 native); R4 spent 279 s in `pack` on byte-level carry search before R5 factored wo |
| `straggler:x25519__gpt-6.2-astra__arm64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | Passed strictly on R5 (6,632 B, 26/26 native); R4 spent 305 s in `pack` on byte-level carry search before R5 factored wo |
| `straggler:zstd_huffman_literals__gpt-6.2-sol__x86_64__exp_selfload` | `meta_speedup` | 5 (0) | `deferred` | 496 s Sol API latency (38.6 s tool); compact repair prompt study deferred. |
| `straggler:zstd_huffman_literals__gpt-6.2-sol__arm64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | 465 s Sol API latency (42.6 s tool); compact repair prompt study deferred. |
| `surge:reg_alloc_no_free_reg` | `reg_alloc_no_free_reg` | 15 (0) | `model_limit` | Audited the +7 `reg_alloc_no_free_reg` shift (8 -> 15): all 15 were intermediate rounds (0 terminal R5 failures) as mode |
| `surge:arith_need_compare` | `arith_need_compare` | 21 (0) | `model_limit` | Audited the +6 `arith_need_compare` shift (15 -> 21): 11/21 rounds were incomplete Haiku stubs advancing past earlier sy |
| `surge:arith_need_entail` | `arith_need_entail` | 66 (0) | `fixed` | `ff18e65` — Audited the +5 `arith_need_entail` shift (61 -> 66): deeper proof obligations reached after syntax/place drops (-16/-10) |
