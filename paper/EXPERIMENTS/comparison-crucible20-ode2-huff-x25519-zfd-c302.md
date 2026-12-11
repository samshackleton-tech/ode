# Ode Crucible Report: `crucible20-ode2-huff-x25519-zfd-c302`

## 1. Meta (Harness, Spend, Concurrency, Self-Loaded Experience)
- **Cells:** 36 | **Strict passes:** 0/36 | **Verify2:** 0 | **Native:** 0 | **Spend:** `$25.5893`

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `claude-haiku-5.5` | `gpt-6.2-astra` | `gpt-6.2-sol` | All models |
| --- | --- | :---: | :---: | :---: | ---: |
| crucible20-ode2-huff-x25519-zfd-c302 | `x25519` | 🟥🟥🟥🟥 ($0.018 · 68.3s api · 103.1s ode) | 🟥🟥🟥🟥 ($1.666 · 315.8s api · 85.3s ode) | 🟥🟥🟥🟥 ($0.663 · 549.7s api · 224.2s ode) | **0/12** ($0.782 · 311.3s api · 137.5s ode) |
| crucible20-ode2-huff-x25519-zfd-c302 | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.029 · 146.4s api · 3.8s ode) | 🟥🟥🟥🟥 ($1.411 · 318.2s api · 31.6s ode) | 🟥🟥🟥🟥 ($0.445 · 364.8s api · 19.3s ode) | **0/12** ($0.628 · 276.5s api · 18.2s ode) |
| crucible20-ode2-huff-x25519-zfd-c302 | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.018 · 73.2s api · 11.5s ode) | 🟥🟥🟥🟥 ($1.578 · 337.6s api · 30.5s ode) | 🟥🟥🟥🟥 ($0.568 · 465.9s api · 20.4s ode) | **0/12** ($0.722 · 292.2s api · 20.8s ode) |
| **All Crucibles** | **All tasks** | **0/12** ($0.022 · 96.0s api · 39.5s ode; tot $0.26) | **0/12** ($1.552 · 323.9s api · 49.1s ode; tot $18.62) | **0/12** ($0.559 · 460.2s api · 88.0s ode; tot $6.71) | **0/36** ($0.711; tot $25.59) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| crucible20-ode2-huff-x25519-zfd-c302 | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.022 | 96.0 s | 39.5 s | **135.4 s** | $0.26 |
| crucible20-ode2-huff-x25519-zfd-c302 | `gpt-6.2-astra` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $1.552 | 323.9 s | 49.1 s | **373.0 s** | $18.62 |
| crucible20-ode2-huff-x25519-zfd-c302 | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.559 | 460.2 s | 88.0 s | **548.1 s** | $6.71 |
| **crucible20-ode2-huff-x25519-zfd-c302** | **All models** | — | **0/36 (0.0%)** | **$0.711** | **293.3 s** | **58.9 s** | **352.2 s** | **$25.59** |

### crucible20-ode2-huff-x25519-zfd-c302 — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.017 | 55.0 s | 263.3 s | **318.3 s** |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.020 | 88.5 s | 3.5 s | **92.0 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.021 | 66.0 s | 49.3 s | **115.2 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.016 | 63.7 s | 96.3 s | **160.0 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.695 | 332.5 s | 123.7 s | **456.2 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.521 | 283.0 s | 113.1 s | **396.1 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.697 | 309.5 s | 12.8 s | **322.4 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.751 | 338.2 s | 91.6 s | **429.9 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.648 | 545.7 s | 327.1 s | **872.8 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.659 | 559.4 s | 171.1 s | **730.5 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.665 | 544.7 s | 89.8 s | **634.4 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.681 | 549.2 s | 308.6 s | **857.8 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.022 | 94.1 s | 5.4 s | **99.5 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.031 | 179.6 s | 1.6 s | **181.2 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.040 | 205.0 s | 1.7 s | **206.7 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.024 | 107.0 s | 6.6 s | **113.6 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.426 | 373.8 s | 36.5 s | **410.3 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.513 | 359.0 s | 28.7 s | **387.7 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.370 | 299.5 s | 24.3 s | **323.8 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.335 | 240.6 s | 36.8 s | **277.4 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.463 | 388.3 s | 20.1 s | **408.4 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.452 | 377.9 s | 25.7 s | **403.5 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.476 | 389.9 s | 17.7 s | **407.7 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.390 | 303.2 s | 13.9 s | **317.1 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.017 | 60.3 s | 12.4 s | **72.7 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.023 | 107.5 s | 11.9 s | **119.4 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.019 | 59.2 s | 10.1 s | **69.3 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.015 | 65.6 s | 11.7 s | **77.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.740 | 385.5 s | 50.8 s | **436.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.727 | 370.1 s | 33.5 s | **403.6 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.651 | 347.2 s | 10.6 s | **357.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.195 | 247.7 s | 27.2 s | **274.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.554 | 458.9 s | 18.4 s | **477.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.519 | 428.2 s | 20.8 s | **449.0 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.609 | 502.6 s | 14.3 s | **516.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.591 | 473.9 s | 28.0 s | **501.8 s** |

### Paired Baseline Delta (`results-crucible19-ode2-huff-x25519-zfd-c299.json` -> `results-crucible20-ode2-huff-x25519-zfd-c302.json`)
- **Matched cells:** 36 | **Strict passes:** 0 -> **0** (+0) | **Spend:** `$25.28` -> `$25.59`

| Failure / Round Category | Baseline | Current | Delta |
| --- | ---: | ---: | ---: |
| `arith_need_entail` | 7 | 57 | **+50** |
| `compile_or_parse_error` | 82 | 44 | **-38** |
| `unsupported_spec_or_hl` | 38 | 7 | **-31** |
| `arith_need_compare` | 9 | 39 | **+30** |
| `trace_refusal` | 16 | 5 | **-11** |
| `concrete_counterexample` | 0 | 6 | **+6** |
| `reg_alloc_no_free_reg` | 17 | 11 | **-6** |
| `place_error` | 0 | 5 | **+5** |
| `output_token_limit` | 4 | 0 | **-4** |
| `no_candidate` | 3 | 0 | **-3** |
| `output_token_limit_partial` | 2 | 0 | **-2** |
| `stack_budget_exceeded` | 0 | 2 | **+2** |
| `calling_syntax_error` | 1 | 0 | **-1** |
| `other` | 1 | 2 | **+1** |
| `spec_name_scope` | 0 | 1 | **+1** |
| `spec_need_open` | 0 | 1 | **+1** |

### Self-Load Experience Audit (`exp_selfload` vs `exp_prompt`)
- **Matched pairs:** 18 | **Passes:** `exp_selfload` 0/18 vs `exp_prompt` 0/18 | **Latency:** `exp_selfload` faster on 12/18 pairs by active wall time (API+tool mean: 342.9s vs 361.4s)
- **No LOAD turns issued:** 2/18 (`zstd_frame_decode__claude-haiku-5.5__x86_64__exp_selfload`, `zstd_huffman_literals__gpt-6.2-astra__x86_64__exp_selfload`)
- **Skipped `field_notes.md`:** 2/18

## 2. Ode Toolchain Behavior (Steps 1–8)
- **Steps 1–2 (Zero-History Audits):** Inherited Commit 298 (`99e7b2a`, 8 zero-history audits, `$1.22`) and Commit 301 (`a0f65ed`, 10 Crucible 19 postmortem fixes, 3/3 mutation kills); 4 zero-history Crucible 20 postmortem agents ran across all 180 rounds (`$2.28`, 58 required dispositions).
- **Steps 4–5 (Harness Bugs & Speedups):** Setting `effort_by_model: {"anthropic/claude-haiku-5.5": "low"}` eliminated all 6 Haiku R1 `output_token_limit` truncations (`6 -> 0`) with 180/180 clean `stop` completions (`$25.59`, `20.9m`, 6/6 reference controls passing dual-ISA + native). Commit 303 (`b26cd41`) classified `lowered stack usage ... exceeding declared` as `stack_budget_exceeded`, passed `retained_loads` into truncation and no-candidate repair exits, and labeled `No LOAD turns issued` distinctly in `crucible_postmortem.py`.
- **Step 6 (Verifiers):** Zero Lean `odeverify` vs. Rust `ode-verify2` parity mismatches across all 180 rounds and 6/6 reference controls. All Commit 303 fixes achieved `M2 = 0` (zero verifier growth; all 11 Lean soundness theorems intact).
- **Step 7 (Compiler / Prover / Adviser):** Crucible 20 achieved a major funnel shift over Crucible 19: early compile/parse, contract, and trace refusals fell `136 -> 56` while prover rounds surged `16 -> 96` (`6x`). That deeper reach exposed two critical prover/compiler gaps fixed in Commit 303 (`b26cd41`): (1) `proof-core/prove.py` pre-collapsed held leaf definitions like `u24_le` (shadowing held call variables and breaking `walk_blocks`), while skipping heterogeneous `__ode2_elem_*` struct-field dispatchers inside recursive-spec callers (`walk_blocks`, `payload`, and `length` with 5-field `Header` now verify `shown`); (2) `lang/ode_unified.py` + `lang/ode_hl.py` restored `callee_ret_specs` + `pure_aliases` for immutable `let` call results, added value-position `Cmp` lowering (`return a[0] == 0`), wrapped boolean `ensures result == (A op B)` in named `__ode2_bool_*` helpers, allowed stable scalar locals in prefix comprehensions, and fixed `if` statements without `else` inside `inline fn`.
- **Step 8 (Docs & Error Messages):** Commit 303 (`b26cd41`) made `ode_tool.py` `need compare` advice trace-aware (never suggesting branching on `TRACE POLICY: nothing` contracts), caught duplicate `ensures result == ...` at its exact `.ode` line, diagnosed malformed BLAKE3 digest length typos, explained x86-64 `>6`-arg callee-saved pressure in `hl_alloc.py`, replaced remaining `maintains`/`returns` strings in `ode_tool.py`, and clarified exclusive `<0..B>` upper bounds and helper contracts in `docs/QUICKSTART.md`.

## 3. Ode Language Learnings & Step 9 Residual Failure RCA
- **Primary finding (prover wrapper collapse + struct-field projection):** Once Commit 301 cleared the Ode 2.0 syntax wall, Crucible 20 exposed the exact two proof-composition bugs blocking `zstd_frame_decode` and `struct`-based helpers: pre-opening held leaf definitions (`u24_le`) broke `(w >> 1) & 3` matching against `(u24_le / 2) % 4`, while failing to unwrap `__ode2_elem_*` prevented `Header` fields from matching `spec.hdr_*` calls. Fixing both in `prove.py` (`M2 = 0`) immediately proved `walk_blocks`, `payload`, and `length` on saved Crucible 20 candidates.
- **Secondary empirical takeaways for Crucible 21:** On `x25519`, models repeatedly hit two sharp edges: (a) off-by-one exclusive bounds (`u64<0..2^51-1>` instead of `u64<0..2^51>`), and (b) passing 51-bit limbs through `&out Limbs` structs (whose fields carry `0..2^64` bounds across calls, whereas unpacking packed 4x64 `Fe` words locally with `& MASK` proves `< 2^51` in 1 instruction) or calling 10-arg helpers inside x86-64 loops (consuming 4 of 6 callee-saved GPRs). Both patterns are now documented cleanly in `docs/QUICKSTART.md` and `experience/v5-ode2` for Crucible 21.

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:arith_need_entail_48d288d1` | `arith_need_entail` | 8 (2) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:arith_need_entail_a81a8653` | `arith_need_entail` | 6 (1) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:arith_need_compare_f47effd2` | `arith_need_compare` | 4 (1) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:arith_need_compare_1aa17512` | `arith_need_compare` | 3 (1) | `fixed` | `b26cd41` — Made `ode_tool.py` `need compare` hints trace-aware so `TRACE POLICY: nothing` contracts never receive branch advice; re |
| `cluster:arith_need_compare_3ca38b84` | `arith_need_compare` | 2 (1) | `fixed` | `b26cd41` — Fixed `prove.py` pre-collapse `wraps`: keep wrapper opens only when they expose a new inner spec call (`nxt.count > coun |
| `cluster:arith_need_compare_784e97e0` | `arith_need_compare` | 2 (1) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:arith_need_entail_c43387fe` | `arith_need_entail` | 2 (1) | `deferred` | `b26cd41` — Output struct fields carry `0..2^64` bounds across calls; documented unpacking 51-bit limbs locally via `& MASK` in `exp |
| `cluster:arith_need_entail_e062e829` | `arith_need_entail` | 2 (1) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:compile_or_parse_error_752338c0` | `compile_or_parse_error` | 2 (1) | `fixed` | `b26cd41` — Added malformed BLAKE3 digest length diagnostic in `ode_unified.py` (`invalid BLAKE3 digest length N`, expected 52 chars |
| `cluster:compile_or_parse_error_d60ce345` | `compile_or_parse_error` | 2 (1) | `fixed` | `b26cd41` — Allowed stable scalar locals (e.g. `nw`, `lw`) to be captured as explicit parameters in synthesized `__ode2_inv_*` loop  |
| `cluster:unsupported_spec_or_hl_5b06f14e` | `unsupported_spec_or_hl` | 2 (1) | `fixed` | `b26cd41` — Rejected duplicate `ensures result == ...` clauses at their exact `.ode` source line in `ode2_lower.py` (citing the firs |
| `cluster:arith_need_compare_27ef0e33` | `arith_need_compare` | 1 (1) | `fixed` | `b26cd41` — Fixed `prove.py` pre-collapse `wraps`: keep wrapper opens only when they expose a new inner spec call (`nxt.count > coun |
| `cluster:arith_need_compare_284e1e84` | `arith_need_compare` | 1 (1) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:arith_need_compare_9d09bcce` | `arith_need_compare` | 1 (1) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:arith_need_compare_cd6a7dda` | `arith_need_compare` | 1 (1) | `fixed` | `b26cd41` — Made `ode_tool.py` `need compare` hints trace-aware so `TRACE POLICY: nothing` contracts never receive branch advice; re |
| `cluster:arith_need_entail_23a341c9` | `arith_need_entail` | 1 (1) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:arith_need_entail_44ecf4ca` | `arith_need_entail` | 1 (1) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:arith_need_entail_553d31af` | `arith_need_entail` | 1 (1) | `fixed` | `b26cd41` — Candidate off-by-one exclusive upper bound (`2^51 - 1` instead of `2^51`, `2^32 - 1` instead of `2^32`); reinforced excl |
| `cluster:arith_need_entail_5773487a` | `arith_need_entail` | 1 (1) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:arith_need_entail_6538c6cf` | `arith_need_entail` | 1 (1) | `fixed` | `b26cd41` — Fixed `prove.py` `other_wraps` to automatically unwrap heterogeneous `__ode2_elem_*` struct-field dispatchers even insid |
| `cluster:arith_need_entail_6aa64112` | `arith_need_entail` | 1 (1) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:arith_need_entail_7dc84689` | `arith_need_entail` | 1 (1) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:arith_need_entail_a79d984c` | `arith_need_entail` | 1 (1) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:arith_need_entail_d4915696` | `arith_need_entail` | 1 (1) | `fixed` | `b26cd41` — Fixed `prove.py` `other_wraps` to automatically unwrap heterogeneous `__ode2_elem_*` struct-field dispatchers even insid |
| `cluster:arith_need_entail_fce9f99d` | `arith_need_entail` | 1 (1) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:compile_or_parse_error_02a86b1d` | `compile_or_parse_error` | 1 (1) | `model_limit` | `b26cd41` — Intended Ode 2.0 static rule (required `ensures`, constant shifts, no nested calls, no aggregate array init, trace polic |
| `cluster:compile_or_parse_error_a6ba4f99` | `compile_or_parse_error` | 1 (1) | `model_limit` | `b26cd41` — Intended Ode 2.0 static rule (required `ensures`, constant shifts, no nested calls, no aggregate array init, trace polic |
| `cluster:compile_or_parse_error_b8fbc993` | `compile_or_parse_error` | 1 (1) | `model_limit` | `b26cd41` — Intended Ode 2.0 static rule (required `ensures`, constant shifts, no nested calls, no aggregate array init, trace polic |
| `cluster:compile_or_parse_error_c6780273` | `compile_or_parse_error` | 1 (1) | `model_limit` | `b26cd41` — Intended Ode 2.0 static rule (required `ensures`, constant shifts, no nested calls, no aggregate array init, trace polic |
| `cluster:compile_or_parse_error_fcaa58c4` | `compile_or_parse_error` | 1 (1) | `model_limit` | `b26cd41` — Intended Ode 2.0 static rule (required `ensures`, constant shifts, no nested calls, no aggregate array init, trace polic |
| `cluster:concrete_counterexample_cd9b4597` | `concrete_counterexample` | 1 (1) | `fixed` | `b26cd41` — Candidate off-by-one exclusive upper bound (`2^51 - 1` instead of `2^51`, `2^32 - 1` instead of `2^32`); reinforced excl |
| `cluster:reg_alloc_no_free_reg_26ffa6a1` | `reg_alloc_no_free_reg` | 1 (1) | `fixed` | `b26cd41` — Added x86-64 `>6`-arg callee-saved pressure explanation in `hl_alloc.py` and documented `<= 6`-arg helpers / `&Struct` p |
| `cluster:spec_need_open_778fc791` | `spec_need_open` | 1 (1) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:trace_refusal_8b394b7d` | `trace_refusal` | 1 (1) | `model_limit` | `b26cd41` — Intended Ode 2.0 static rule (required `ensures`, constant shifts, no nested calls, no aggregate array init, trace polic |
| `cluster:trace_refusal_d6549689` | `trace_refusal` | 1 (1) | `model_limit` | `b26cd41` — Intended Ode 2.0 static rule (required `ensures`, constant shifts, no nested calls, no aggregate array init, trace polic |
| `cluster:arith_need_compare_22709bda` | `arith_need_compare` | 4 (0) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:arith_need_entail_43449fef` | `arith_need_entail` | 4 (0) | `deferred` | `b26cd41` — Output struct fields carry `0..2^64` bounds across calls; documented unpacking 51-bit limbs locally via `& MASK` in `exp |
| `cluster:arith_need_entail_4946cef3` | `arith_need_entail` | 4 (0) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:place_error_84632a61` | `place_error` | 4 (0) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:arith_need_compare_cefc5d13` | `arith_need_compare` | 3 (0) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:arith_need_entail_54454361` | `arith_need_entail` | 3 (0) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:arith_need_entail_bd99f4f0` | `arith_need_entail` | 3 (0) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:arith_need_compare_23fa3c50` | `arith_need_compare` | 2 (0) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:arith_need_compare_887cd767` | `arith_need_compare` | 2 (0) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:arith_need_entail_68989015` | `arith_need_entail` | 2 (0) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:compile_or_parse_error_2b4e79af` | `compile_or_parse_error` | 2 (0) | `model_limit` | `b26cd41` — Intended Ode 2.0 static rule (required `ensures`, constant shifts, no nested calls, no aggregate array init, trace polic |
| `cluster:compile_or_parse_error_789a6336` | `compile_or_parse_error` | 2 (0) | `model_limit` | `b26cd41` — Intended Ode 2.0 static rule (required `ensures`, constant shifts, no nested calls, no aggregate array init, trace polic |
| `cluster:compile_or_parse_error_91df623a` | `compile_or_parse_error` | 2 (0) | `fixed` | `b26cd41` — Fixed `ode2_parse.py` to parse `if` statements without `else` inside `inline fn` blocks (`allow_tail=True`) instead of d |
| `cluster:concrete_counterexample_802ff8f2` | `concrete_counterexample` | 2 (0) | `model_limit` | `b26cd41` — Candidate implementation or proof gap (incomplete stub body, missing case split, false contract bound, or missing output |
| `cluster:other_5b4fe3ad` | `other` | 1 (0) | `fixed` | `b26cd41` — Classified `lowered stack usage ... exceeding declared stack(...)` as `stack_budget_exceeded` in `run_suite.py` (with un |
| `cluster:other_a0f6a59f` | `other` | 1 (0) | `fixed` | `b26cd41` — Wrapped boolean comparisons in `ensures result == (A op B)` in a named `__ode2_bool_*` spec helper in `ode2_lower.py` an |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | `b26cd41` — Sol X25519 stragglers spent 171-327s inside long proof search on large `decode` comparisons (plus 545-559s API wait |
| `straggler:x25519__gpt-6.2-sol__x86_64__exp_selfload` | `meta_speedup` | 5 (0) | `deferred` | `b26cd41` — Sol X25519 stragglers spent 171-327s inside long proof search on large `decode` comparisons (plus 545-559s API wait |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_selfload` | `meta_speedup` | 5 (0) | `deferred` | `b26cd41` — Sol X25519 stragglers spent 171-327s inside long proof search on large `decode` comparisons (plus 545-559s API wait |
| `surge:arith_need_entail` | `arith_need_entail` | 57 (0) | `fixed` | `b26cd41` — Positive funnel shift from Crucible 19 (front-end refusals dropped 136 -> 56, exposing prover obligations); top prover b |
| `surge:arith_need_compare` | `arith_need_compare` | 39 (0) | `fixed` | `b26cd41` — Positive funnel shift from Crucible 19 (front-end refusals dropped 136 -> 56, exposing prover obligations); top prover b |
| `surge:concrete_counterexample` | `concrete_counterexample` | 6 (0) | `fixed` | `b26cd41` — Positive funnel shift from Crucible 19 (front-end refusals dropped 136 -> 56, exposing prover obligations); top prover b |
| `surge:place_error` | `place_error` | 5 (0) | `fixed` | `b26cd41` — Positive funnel shift from Crucible 19 (front-end refusals dropped 136 -> 56, exposing prover obligations); top prover b |

### Automated Smell Hits
- `call_arity_mismatch`: 1 files
- `call_buf_not_words`: 3 files
