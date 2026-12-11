# Ode Crucible Report: `crucible22-ode2-huff-x25519-zfd-c306`

## 1. Meta (Harness, Spend, Concurrency, Self-Loaded Experience)
- **Cells:** 36 | **Strict passes:** 1/36 | **Verify2:** 1 | **Native:** 1 | **Spend:** `$28.3635`

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `claude-haiku-5.5` | `gpt-6.2-astra` | `gpt-6.2-sol` | All models |
| --- | --- | :---: | :---: | :---: | ---: |
| crucible22-ode2-huff-x25519-zfd-c306 | `x25519` | 🟥🟥🟥🟥 ($0.022 · 79.3s api · 169.5s ode) | 🟥🟥🟥🟥 ($1.737 · 323.5s api · 148.0s ode) | 🟥🟥🟥🟥 ($0.694 · 465.6s api · 182.7s ode) | **0/12** ($0.818 · 289.5s api · 166.8s ode) |
| crucible22-ode2-huff-x25519-zfd-c306 | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.023 · 96.2s api · 4.1s ode) | 🟥🟩🟥🟥 ($1.481 · 269.2s api · 32.1s ode) | 🟥🟥🟥🟥 ($0.457 · 375.9s api · 21.4s ode) | **1/12** ($0.654 · 247.1s api · 19.2s ode) |
| crucible22-ode2-huff-x25519-zfd-c306 | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.021 · 84.8s api · 15.0s ode) | 🟥🟥🟥🟥 ($2.112 · 336.4s api · 32.5s ode) | 🟥🟥🟥🟥 ($0.544 · 312.7s api · 39.0s ode) | **0/12** ($0.892 · 244.6s api · 28.8s ode) |
| **All Crucibles** | **All tasks** | **0/12** ($0.022 · 86.8s api · 62.9s ode; tot $0.26) | **1/12** ($1.777 · 309.7s api · 70.9s ode; tot $21.32) | **0/12** ($0.565 · 384.8s api · 81.0s ode; tot $6.78) | **1/36** ($0.788; tot $28.36) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| crucible22-ode2-huff-x25519-zfd-c306 | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.022 | 86.8 s | 62.9 s | **149.7 s** | $0.26 |
| crucible22-ode2-huff-x25519-zfd-c306 | `gpt-6.2-astra` | 🟥🟥🟥🟥🟩🟥🟥🟥🟥🟥🟥🟥 | 1/12 (8.3%) | $1.777 | 309.7 s | 70.9 s | **380.6 s** | $21.32 |
| crucible22-ode2-huff-x25519-zfd-c306 | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.565 | 384.8 s | 81.0 s | **465.8 s** | $6.78 |
| **crucible22-ode2-huff-x25519-zfd-c306** | **All models** | — | **1/36 (2.8%)** | **$0.788** | **260.4 s** | **71.6 s** | **332.0 s** | **$28.36** |

### crucible22-ode2-huff-x25519-zfd-c306 — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.020 | 47.4 s | 143.6 s | **191.0 s** |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.017 | 55.8 s | 385.4 s | **441.2 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.022 | 73.8 s | 145.4 s | **219.2 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.030 | 140.1 s | 3.8 s | **143.9 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.638 | 309.9 s | 177.6 s | **487.4 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.512 | 277.5 s | 154.2 s | **431.7 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.967 | 366.9 s | 74.4 s | **441.3 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.831 | 339.9 s | 185.9 s | **525.8 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.668 | 455.2 s | 308.4 s | **763.6 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.711 | 399.6 s | 140.9 s | **540.5 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.672 | 556.6 s | 167.3 s | **724.0 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.727 | 451.1 s | 114.2 s | **565.3 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.020 | 79.0 s | 4.5 s | **83.5 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.017 | 74.1 s | 3.5 s | **77.5 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.029 | 117.2 s | 7.0 s | **124.3 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.025 | 114.5 s | 1.6 s | **116.2 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.398 | 331.2 s | 64.2 s | **395.4 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟩 PASS | $0.942 | 187.3 s | 13.9 s | **201.1 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $2.109 | 235.4 s | 20.8 s | **256.3 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.474 | 322.9 s | 29.4 s | **352.3 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.444 | 374.1 s | 12.6 s | **386.8 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.399 | 323.2 s | 41.8 s | **365.0 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.551 | 459.9 s | 13.1 s | **473.0 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.436 | 346.4 s | 18.1 s | **364.6 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.026 | 106.0 s | 15.7 s | **121.7 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.014 | 59.8 s | 17.5 s | **77.3 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.019 | 60.4 s | 8.7 s | **69.0 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.024 | 113.0 s | 18.2 s | **131.3 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $2.186 | 329.1 s | 32.8 s | **361.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.905 | 333.8 s | 29.4 s | **363.3 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $2.109 | 265.8 s | 12.0 s | **277.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $2.250 | 417.1 s | 55.6 s | **472.6 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.600 | 347.8 s | 35.7 s | **383.6 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.515 | 301.5 s | 24.5 s | **325.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.564 | 338.3 s | 41.1 s | **379.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.496 | 263.2 s | 54.5 s | **317.8 s** |

### Paired Baseline Delta (`results-crucible21-ode2-huff-x25519-zfd-c304.json` -> `results-crucible22-ode2-huff-x25519-zfd-c306.json`)
- **Matched cells:** 36 | **Strict passes:** 0 -> **1** (+1) | **Spend:** `$28.11` -> `$28.36`
- **FAIL -> PASS flips:** `zstd_frame_decode`/gpt-6.2-astra/arm64/exp_selfload

| Failure / Round Category | Baseline | Current | Delta |
| --- | ---: | ---: | ---: |
| `arith_need_compare` | 28 | 43 | **+15** |
| `compile_or_parse_error` | 46 | 35 | **-11** |
| `other` | 5 | 0 | **-5** |
| `arith_need_entail` | 54 | 57 | **+3** |
| `place_error` | 11 | 8 | **-3** |
| `stack_budget_exceeded` | 1 | 4 | **+3** |
| `reg_alloc_no_free_reg` | 14 | 12 | **-2** |
| `spec_name_scope` | 2 | 0 | **-2** |
| `trace_refusal` | 7 | 5 | **-2** |
| `unsupported_spec_or_hl` | 5 | 7 | **+2** |
| `call_contract_args` | 0 | 1 | **+1** |
| `call_write_contract` | 1 | 0 | **-1** |
| `entry_missing` | 1 | 0 | **-1** |
| `passed` | 0 | 1 | **+1** |
| `spec_fact_form` | 0 | 1 | **+1** |
| `concrete_counterexample` | 2 | 2 | **+0** |
| `no_candidate` | 2 | 2 | **+0** |
| `spec_need_open` | 1 | 1 | **+0** |

### Self-Load Experience Audit (`exp_selfload` vs `exp_prompt`)
- **Matched pairs:** 18 | **Passes:** `exp_selfload` 1/18 vs `exp_prompt` 0/18 | **Latency:** `exp_selfload` faster on 12/18 pairs by active wall time (API+tool mean: 323.0s vs 341.1s)
- **No LOAD turns issued:** 1/18 (`zstd_frame_decode__gpt-6.2-astra__arm64__exp_selfload`)
- **Skipped `field_notes.md`:** 1/18

## 2. Ode Toolchain Behavior (Steps 1–8)
- **Steps 1–2 (Fresh-Context Audits):** Baseline Ode 2.0 audits landed in Commit 298 (`99e7b2a`, `$1.22`); Crucible 22 4-agent zero-history postmortem ran across 45 clusters (`$2.62`, `POSTMORTEM_GATE_OK`).
- **Steps 4–5 (Harness Bugs & Speedups):** Commit 307 (`7c26e7f`) fixed `paper/EXPERIMENTS/run_suite.py` `verify_reference_solutions` to require `ode-verify2` pass (when applicable) and refuse native `transport_error` before writing the reference cache. Wall time dropped to `19.5m` (`1,188.2s`, `-76s` vs. C21), with `0` truncations, `0` `other`, and `0` `spec_name_scope`.
- **Step 6 (Verifiers):** Zero verifier defects or growth (`M2 = 0`). Both `odeverify` (Lean 4) and `ode-verify2` (Rust) agreed 100% on the first live pure Ode 2.0 strict pass (`zstd_frame_decode__gpt-6.2-astra__arm64__exp_selfload` R4: `16 fns`, `1,009 insns`, `4,160 B` — 36% smaller than the `6,464 B` reference — full XXH64 from scratch, `NATIVE_PASS 50/50`) and across 30/30 Rust + 192/192 full `pytest` (`ODE_PROOF_CACHE=0`, 11/11 verbatim Lean theorems intact).
- **Step 7 (Compiler / Prover / Adviser):** Commit 307 (`7c26e7f`) inlined pure Layer-0 `let` bindings inside non-SIMD `spec fn`s (`lang/ode2_lower.py`) and added `"let"` serialization (`proof-core/statement.py`), making `spec fn` `let` work end-to-end in both verifiers; `lang/ode_hl.py` now materializes >32-bit x86-64 `&`/`|`/`^` masks directly into `dst` when `lreg != dst` (eliminating an extra scratch register and `mov` on 51-bit X25519 masks).
- **Step 8 (Docs & Error Messages):** Commit 307 (`7c26e7f`) fixed `lang/ode_hl.py` scratch advice (`let tmp = ...` / `frame(arch) let tmp = ...`, replacing invalid `:=`) and store-value call wording; `lang/ode2_lower.py` diagnoses void `fn` with `ensures result == ...` (pointing to missing `-> TYPE`) and `buf.u8(i)` (`buf[i]`); `lang/ode_tool.py` replaces stale `writes out[.. j]` with `invariant out[0..j] == ...` and strips range decorations (`v57 (0..3)` -> `v57`) in `need compare` zero-case rendering; `lang/ode_unified.py` adds declaration `line N` to stack-budget errors. Tightened `docs/QUICKSTART.md` (`3,388` words, below `3,481` cap).

## 3. Ode Language Learnings & Step 9 Residual Failure RCA
- **First live pure Ode 2.0 strict pass + positive structural shift:** `zstd_frame_decode` arm64 passed strictly in R4 (`4,160 B`, `50/50` native), while front-end/lowering failures dropped sharply (`other` `5 -> 0`, `spec_name_scope` `2 -> 0`, `compile_or_parse_error` `46 -> 35`, `place_error` `11 -> 8`, `trace_refusal` `7 -> 5`) and deep proof-search rounds (`arith_need_compare` + `arith_need_entail`) climbed `82 -> 100` (`+18`).
- **Next zero-M2 prover study:** Two final-round X25519 cells (`arith_need_compare_cd6a7dda` Sol arm64, `arith_need_compare_2606dc53` Astra x86-64) stalled on a single `decode` quotient comparison at return; next offline replay pass evaluates prover-only `t split` (`k ...`) fallback on `need compare` (`M1 = 0, M2 = 0`) without expanding either verifier.

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:place_error_84632a61` | `place_error` | 3 (3) | `fixed` | `7c26e7f` — Replaced stale `writes out[.. j]` diagnostic advice with pure Ode 2.0 `invariant out[0..j] == ...` in `lang/ode_tool.py` |
| `cluster:arith_need_entail_f52d8c14` | `arith_need_entail` | 4 (2) | `model_limit` | Candidate Huffman weight decoder omitted byte >= 128 guard before taking the direct-weight branch of `zhl_weight_len`. |
| `cluster:arith_need_entail_68989015` | `arith_need_entail` | 2 (2) | `model_limit` | Candidate did not establish `src + p <= 2^64 - 1` (needed `p <= src.len` in loop invariant so pointer-plus-offset fits i |
| `cluster:arith_need_compare_1aa17512` | `arith_need_compare` | 6 (1) | `model_limit` | Haiku x25519 candidate did not carry the canonical reduction quotient relation in its loop invariant, leaving `v127` vs  |
| `cluster:arith_need_entail_43449fef` | `arith_need_entail` | 4 (1) | `model_limit` | x25519 candidate omitted the tight limb upper-bound refinement `u64<0..B>` on helper outputs needed for the 64-bit produ |
| `cluster:reg_alloc_no_free_reg_e0ff2d29` | `reg_alloc_no_free_reg` | 4 (1) | `fixed` | `7c26e7f` — Fixed `lang/ode_hl.py` to materialize >32-bit x86-64 `&`/`/`/`^` masks directly into `dst` when `lreg != dst` (eliminati |
| `cluster:arith_need_entail_44b378c2` | `arith_need_entail` | 3 (1) | `model_limit` | Haiku `xxh_low32` helper omitted the `n >= 16` loop-exit relation between the stripe loop and tail return. |
| `cluster:arith_need_entail_48d288d1` | `arith_need_entail` | 3 (1) | `model_limit` | Huffman literals candidate did not separate `ltype <= 1` (raw/RLE) from compressed (`>= 2`) before reaching the raw/RLE  |
| `cluster:arith_need_entail_bd99f4f0` | `arith_need_entail` | 3 (1) | `model_limit` | Astra x86-64 `zstd_frame_decode` candidate left a 64-bit little-endian sum bound not shown in the header helper (fixed c |
| `cluster:arith_need_compare_7a17cb10` | `arith_need_compare` | 2 (1) | `model_limit` | Astra arm64 `exp_prompt` left one frame-header comparison branch open at return (same model solved this cleanly on `exp_ |
| `cluster:arith_need_entail_207eda21` | `arith_need_entail` | 2 (1) | `model_limit` | Astra x25519 candidate had an off-by-one loop bound (`v0 + 1 >= n`) in its bit/limb helper. |
| `cluster:arith_need_entail_e13393f8` | `arith_need_entail` | 2 (1) | `model_limit` | Candidate checked header length inconsistently with the 8-byte checksum requirement at `zstd_frame_decode` return. |
| `cluster:arith_need_entail_fff57dc5` | `arith_need_entail` | 2 (1) | `model_limit` | Candidate omitted `s_len >= hdr_len + 5` check before indexing payload bytes. |
| `cluster:arith_need_compare_0e94efa4` | `arith_need_compare` | 1 (1) | `model_limit` | Sol Huffman candidate left a stream-header comparison open in its final round after fixing earlier `!=` invariant syntax |
| `cluster:arith_need_compare_2606dc53` | `arith_need_compare` | 1 (1) | `model_limit` | Astra x86-64 x25519 `decode` left final mod-p quotient comparison open at return (candidate for next M2=0 prover `t spli |
| `cluster:arith_need_compare_96459b08` | `arith_need_compare` | 1 (1) | `model_limit` | Haiku x86-64 x25519 candidate left field-reduction quotient comparison open at return. |
| `cluster:arith_need_compare_982a928f` | `arith_need_compare` | 1 (1) | `model_limit` | Sol x86-64 `zstd_frame_decode` candidate left one header-field branch comparison open at return. |
| `cluster:arith_need_compare_cd6a7dda` | `arith_need_compare` | 1 (1) | `model_limit` | Sol arm64 x25519 `decode` left final mod-p quotient comparison open at return (candidate for next M2=0 prover `t split`  |
| `cluster:arith_need_compare_efd601c5` | `arith_need_compare` | 1 (1) | `fixed` | `7c26e7f` — Fixed `lang/ode_tool.py` `need compare` zero-case detector to strip display range decorations (`v57 (0..3)` -> `v57`) be |
| `cluster:arith_need_compare_fd8695cb` | `arith_need_compare` | 1 (1) | `model_limit` | Astra x86-64 Huffman candidate left one compressed-literals header comparison open at return. |
| `cluster:arith_need_entail_1421877f` | `arith_need_entail` | 1 (1) | `model_limit` | Astra x86-64 `zstd_frame_decode` candidate reached the final checksum comparison with one helper-result bound missing (s |
| `cluster:arith_need_entail_5af86c9b` | `arith_need_entail` | 1 (1) | `model_limit` | Sol x86-64 x25519 `fe_reduce` candidate missed exact equality `a + 19*b == c + d` on carry propagation. |
| `cluster:arith_need_entail_61ab08ef` | `arith_need_entail` | 1 (1) | `model_limit` | Haiku `zstd_frame_decode` candidate omitted offset upper bound `off <= s.len - 8` before 64-bit load. |
| `cluster:arith_need_entail_88423263` | `arith_need_entail` | 1 (1) | `model_limit` | Sol arm64 x25519 candidate left loop limit `lim <= 0` not shown on an exit path. |
| `cluster:arith_need_entail_8975c11e` | `arith_need_entail` | 1 (1) | `model_limit` | Astra x86-64 Huffman candidate omitted `p <= src.len` in loop invariant before pointer-offset load. |
| `cluster:compile_or_parse_error_bc93550f` | `compile_or_parse_error` | 1 (1) | `model_limit` | Valid refusal: void `inline fn copy_fe` called as an expression; diagnostic already cites declaration line and statement |
| `cluster:spec_need_open_4bbceaa1` | `spec_need_open` | 1 (1) | `model_limit` | Astra arm64 x25519 `decode` hit prover search budget unfolding `fe_encode` output bytes without factoring intermediate b |
| `cluster:stack_budget_exceeded_0b27c940` | `stack_budget_exceeded` | 1 (1) | `fixed` | `7c26e7f` — Added declaration line number (`line N`) to stack-budget exceeded diagnostic in `lang/ode_unified.py` (Haiku omitted loc |
| `cluster:stack_budget_exceeded_5128a139` | `stack_budget_exceeded` | 1 (1) | `fixed` | `7c26e7f` — Added declaration line number (`line N`) to stack-budget exceeded diagnostic in `lang/ode_unified.py` (Haiku declared `s |
| `cluster:unsupported_spec_or_hl_48577f60` | `unsupported_spec_or_hl` | 1 (1) | `fixed` | `7c26e7f` — Fixed `lang/ode2_lower.py` to diagnose void `fn` with `ensures result == ...` pointing directly to the missing `-> TYPE` |
| `cluster:unsupported_spec_or_hl_8aa81187` | `unsupported_spec_or_hl` | 1 (1) | `fixed` | `7c26e7f` — Fixed `lang/ode2_lower.py` to diagnose `buf.u8(i)` with byte-indexing suggestion `buf[i]` instead of dumping raw AST `Fi |
| `cluster:arith_need_compare_cefc5d13` | `arith_need_compare` | 4 (0) | `fixed` | `7c26e7f` — Fixed `lang/ode_tool.py` `need compare` zero-case detector to strip display range decorations (`v57 (0..3)` -> `v57`) be |
| `cluster:arith_need_entail_57c1ac77` | `arith_need_entail` | 3 (0) | `model_limit` | Intermediate x25519 round omitted refined upper bound on `19 * hi` carry term; resolved in subsequent rounds. |
| `cluster:arith_need_entail_a81a8653` | `arith_need_entail` | 3 (0) | `model_limit` | Intermediate x25519 round missed carry-chain equality `v0 == v1`; resolved in subsequent rounds. |
| `cluster:compile_or_parse_error_69ff6161` | `compile_or_parse_error` | 3 (0) | `model_limit` | Valid refusal: Haiku used `=` instead of `:=` on `var`; parser already names both tokens. |
| `cluster:compile_or_parse_error_a4a0cd69` | `compile_or_parse_error` | 3 (0) | `fixed` | `7c26e7f` — Refined `lang/ode_hl.py` call-order diagnostic to say `function call inside store value` (not `nested function call`) wh |
| `cluster:arith_need_compare_71018635` | `arith_need_compare` | 2 (0) | `model_limit` | Intermediate Haiku x25519 rounds left reduction comparison open. |
| `cluster:arith_need_compare_c7c2209e` | `arith_need_compare` | 2 (0) | `model_limit` | Intermediate Sol `zstd_frame_decode` rounds left header comparison open. |
| `cluster:arith_need_compare_fe817816` | `arith_need_compare` | 2 (0) | `model_limit` | Intermediate Haiku x25519 rounds left reduction comparison open. |
| `cluster:arith_need_entail_96704064` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate Astra Huffman rounds omitted `src.len >= 4` guard before 4-byte header read. |
| `cluster:compile_or_parse_error_7cf8e669` | `compile_or_parse_error` | 2 (0) | `model_limit` | Valid refusal: function call inside `if` condition; Ode 2.0 keeps call order explicit via `let t = ...`. |
| `cluster:no_candidate_1bb6891c` | `no_candidate` | 2 (0) | `model_limit` | Haiku produced prose-only replies on 2 early rounds; retry prompt recovered a `.ode` candidate on the next round. |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | Sol arm64 x25519 spent 455s in API reasoning + 308s in prover on `decode` quotient comparison; deferred to M2=0 prover-o |
| `straggler:x25519__gpt-6.2-sol__x86_64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | Sol x86-64 x25519 spent 557s in API reasoning + 167s in prover; tracked as model reasoning latency + M2=0 prover search  |
| `surge:arith_need_compare` | `arith_need_compare` | 43 (0) | `fixed` | `7c26e7f` — Positive structural shift: clearing C21 front-end/lowering stops moved 15 more rounds into deep proof search (`arith_nee |

### Automated Smell Hits
- `call_buf_not_words`: 3 files
- `framerun_join_or_multibyte`: 2 files
