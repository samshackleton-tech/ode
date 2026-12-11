# Ode Crucible Report: `crucible21-ode2-huff-x25519-zfd-c304`

## 1. Meta (Harness, Spend, Concurrency, Self-Loaded Experience)
- **Cells:** 36 | **Strict passes:** 0/36 | **Verify2:** 0 | **Native:** 0 | **Spend:** `$28.1069`

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `claude-haiku-5.5` | `gpt-6.2-astra` | `gpt-6.2-sol` | All models |
| --- | --- | :---: | :---: | :---: | ---: |
| crucible21-ode2-huff-x25519-zfd-c304 | `x25519` | 🟥🟥🟥🟥 ($0.019 · 69.6s api · 76.8s ode) | 🟥🟥🟥🟥 ($1.907 · 302.5s api · 78.9s ode) | 🟥🟥🟥🟥 ($0.678 · 491.2s api · 337.2s ode) | **0/12** ($0.868 · 287.8s api · 164.3s ode) |
| crucible21-ode2-huff-x25519-zfd-c304 | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.027 · 126.5s api · 7.3s ode) | 🟥🟥🟥🟥 ($1.325 · 276.8s api · 93.1s ode) | 🟥🟥🟥🟥 ($0.444 · 366.8s api · 43.4s ode) | **0/12** ($0.599 · 256.7s api · 47.9s ode) |
| crucible21-ode2-huff-x25519-zfd-c304 | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.022 · 92.5s api · 11.1s ode) | 🟥🟥🟥🟥 ($2.080 · 330.6s api · 63.2s ode) | 🟥🟥🟥🟥 ($0.526 · 285.2s api · 18.7s ode) | **0/12** ($0.876 · 236.1s api · 31.0s ode) |
| **All Crucibles** | **All tasks** | **0/12** ($0.023 · 96.2s api · 31.7s ode; tot $0.27) | **0/12** ($1.770 · 303.3s api · 78.4s ode; tot $21.24) | **0/12** ($0.549 · 381.1s api · 133.1s ode; tot $6.59) | **0/36** ($0.781; tot $28.11) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| crucible21-ode2-huff-x25519-zfd-c304 | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.023 | 96.2 s | 31.7 s | **127.9 s** | $0.27 |
| crucible21-ode2-huff-x25519-zfd-c304 | `gpt-6.2-astra` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $1.770 | 303.3 s | 78.4 s | **381.7 s** | $21.24 |
| crucible21-ode2-huff-x25519-zfd-c304 | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.549 | 381.1 s | 133.1 s | **514.2 s** | $6.59 |
| **crucible21-ode2-huff-x25519-zfd-c304** | **All models** | — | **0/36 (0.0%)** | **$0.781** | **260.2 s** | **81.1 s** | **341.2 s** | **$28.11** |

### crucible21-ode2-huff-x25519-zfd-c304 — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.015 | 42.2 s | 3.2 s | **45.5 s** |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.025 | 117.6 s | 2.0 s | **119.6 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.017 | 46.5 s | 127.2 s | **173.7 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.018 | 71.9 s | 174.7 s | **246.6 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $2.673 | 308.1 s | 25.4 s | **333.5 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.699 | 319.6 s | 124.7 s | **444.2 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.579 | 281.1 s | 83.4 s | **364.6 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.675 | 301.3 s | 81.9 s | **383.2 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.596 | 495.6 s | 538.3 s | **1033.9 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.722 | 491.2 s | 633.4 s | **1124.7 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.727 | 603.6 s | 133.3 s | **736.8 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.668 | 374.3 s | 43.8 s | **418.1 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.028 | 138.5 s | 4.7 s | **143.2 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.019 | 100.8 s | 11.3 s | **112.1 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.033 | 149.5 s | 7.1 s | **156.6 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.027 | 117.1 s | 6.1 s | **123.2 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.279 | 277.9 s | 87.2 s | **365.2 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.304 | 265.1 s | 196.2 s | **461.3 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.425 | 305.5 s | 57.5 s | **363.1 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.291 | 258.5 s | 31.5 s | **290.1 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.465 | 400.3 s | 31.2 s | **431.5 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.350 | 280.6 s | 68.1 s | **348.7 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.528 | 445.5 s | 31.6 s | **477.0 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.434 | 340.8 s | 42.8 s | **383.6 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.018 | 68.9 s | 16.4 s | **85.3 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.023 | 107.1 s | 5.0 s | **112.0 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.033 | 135.5 s | 6.8 s | **142.4 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.015 | 58.4 s | 16.2 s | **74.5 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $2.178 | 360.2 s | 65.6 s | **425.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.706 | 335.2 s | 87.1 s | **422.3 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $2.915 | 316.0 s | 67.3 s | **383.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.519 | 311.0 s | 32.9 s | **343.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.493 | 290.5 s | 19.7 s | **310.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.525 | 267.8 s | 13.6 s | **281.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.523 | 271.6 s | 37.9 s | **309.5 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.563 | 311.0 s | 3.5 s | **314.5 s** |

### Paired Baseline Delta (`results-crucible20-ode2-huff-x25519-zfd-c302.json` -> `results-crucible21-ode2-huff-x25519-zfd-c304.json`)
- **Matched cells:** 36 | **Strict passes:** 0 -> **0** (+0) | **Spend:** `$25.59` -> `$28.11`

| Failure / Round Category | Baseline | Current | Delta |
| --- | ---: | ---: | ---: |
| `arith_need_compare` | 39 | 28 | **-11** |
| `place_error` | 5 | 11 | **+6** |
| `concrete_counterexample` | 6 | 2 | **-4** |
| `arith_need_entail` | 57 | 54 | **-3** |
| `other` | 2 | 5 | **+3** |
| `reg_alloc_no_free_reg` | 11 | 14 | **+3** |
| `compile_or_parse_error` | 44 | 46 | **+2** |
| `no_candidate` | 0 | 2 | **+2** |
| `trace_refusal` | 5 | 7 | **+2** |
| `unsupported_spec_or_hl` | 7 | 5 | **-2** |
| `call_write_contract` | 0 | 1 | **+1** |
| `entry_missing` | 0 | 1 | **+1** |
| `spec_name_scope` | 1 | 2 | **+1** |
| `stack_budget_exceeded` | 2 | 1 | **-1** |
| `spec_need_open` | 1 | 1 | **+0** |

### Self-Load Experience Audit (`exp_selfload` vs `exp_prompt`)
- **Matched pairs:** 18 | **Passes:** `exp_selfload` 0/18 vs `exp_prompt` 0/18 | **Latency:** `exp_selfload` faster on 10/18 pairs by active wall time (API+tool mean: 333.6s vs 348.9s)
- **No LOAD turns issued:** 1/18 (`zstd_frame_decode__claude-haiku-5.5__x86_64__exp_selfload`)
- **Skipped `field_notes.md`:** 1/18

## 2. Ode Toolchain Behavior (Steps 1–8)
- **Steps 1–2 (Zero-History Audits):** Inherited Commit 298 (`99e7b2a`), Commit 301 (`a0f65ed`), and Commit 303 (`b26cd41`); 4 zero-history Crucible 21 postmortem agents audited all 180 rounds (`$2.54`, 54 required dispositions resolved).
- **Steps 4–5 (Harness Bugs & Speedups):** Suite finished in `20.4m` (`-33.1s` vs. Crucible 20) at `$28.11` with 180/180 clean `stop` replies (`0` truncations) and 6/6 reference controls passing dual-ISA + native execution. Commit 305 (`71e6268`) classified all 5 Crucible 21 `other` diagnostics (`other_49f1f604` -> `unsupported_spec_or_hl`; `other_58af85fc`/`other_73433985` -> `place_error`) and sharpened prose-only `no_candidate` retry prompts.
- **Step 6 (Verifiers):** Zero Lean `odeverify` vs. Rust `ode-verify2` parity mismatches across all 180 rounds and 6/6 reference controls. All Commit 305 fixes achieved `M2 = 0` (zero verifier growth; all 11 Lean soundness theorems intact).
- **Step 7 (Compiler / Prover / Adviser):** Crucible 21 exposed 4 exact lowering/prover bugs that blocked near-complete Astra and Sol candidates, all fixed in Commit 305 (`71e6268`): (1) `ensures out == le_bytes(eb, [...])` was not wrapped into named `__ode2_elem_*` + `__ode2_seq_*` spec helpers (fixing this alone enabled Astra's 3,873 B `zstd_frame_decode` candidate to verify `shown` + `NATIVE_PASS 50/50` in 4.4s, 37% smaller than the reference); (2) `[u8; N]` comprehension `spec fn`s using non-bare args like `src.len` did not satisfy `Core.lean:frameRunOf` until auto-lifted into `__ode2_elem_*` helpers; (3) flattened local struct fields (`st.a` -> `st__a`) and declared `const`s were not rewritten inside loop `invariant`/`decreases` clauses; (4) `prove.py`'s `other_wraps` had to be restricted strictly to compiler-generated `__ode2_elem_*` wrappers (including those whose inner body branches) so user spec helpers like `spec.pl_u64` / `spec.hdr_p0` are never pre-expanded into `skip_frames`. Also fixed `ode2_proto.py` capability-checked `&`/`&out`/`&mut` unwrapping on `inline fn` calls and stopped canonicalizing bare local buffers in identity prefix comprehensions.
- **Step 8 (Docs & Error Messages):** Commit 305 (`71e6268`) diagnosed `-> ()` void return syntax, allowed `mix` as a local binding name, printed local + largest direct-callee stack breakdown on stack-budget errors, added local-scratch recovery hints on `&out` reads, and retained trace operand blame on `while` loops.

## 3. Ode Language Learnings & Step 9 Residual Failure RCA
- **Primary finding (closing the last 4 Ode 2.0 lowering/prover seams):** Astra's Crucible 21 `zstd_frame_decode` (`x86_64__exp_selfload`) and `x25519` (`arm64__exp_prompt`, `x86_64__exp_prompt`) candidates had already cleared syntax, types, and XXH64/field logic, stalling only on `le_bytes(eb, [...])`, flattened local struct fields in `invariant`, `const`s in `invariant`, and `other_wraps` over-unfolding `pl_u64`. Every one of those 4 bugs is fixed and causally mutation-tested in Commit 305 (`M2 = 0`).
- **Crucible 22 readiness:** With Commit 305 eliminating all 4 late-stage seams (`test_13` 13/13, 3/3 mutation kills, 191/191 full pytest), Crucible 22 tests whether pure Ode 2.0 converts those near-passing candidates into live strict dual-verified + native passes.

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:arith_need_entail_4946cef3` | `arith_need_entail` | 7 (2) | `fixed` | `71e6268` — Restricted `prove.py` `other_wraps` strictly to compiler-generated `__ode2_elem_*` wrappers so user spec helpers (`spec. |
| `cluster:other_49f1f604` | `other` | 3 (2) | `fixed` | `71e6268` — Wrapped `ensures out == le_bytes(eb, [...])` in named `__ode2_elem_*` + `__ode2_seq_*` spec helpers in `ode2_lower.py` a |
| `cluster:place_error_7dabea84` | `place_error` | 3 (2) | `fixed` | `71e6268` — Lifted `[u8; N]` comprehension `spec fn`s containing non-bare args (like `src.len`) into `__ode2_elem_*` helpers in `ode |
| `cluster:arith_need_entail_48d288d1` | `arith_need_entail` | 5 (1) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:arith_need_compare_71018635` | `arith_need_compare` | 4 (1) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:arith_need_entail_a81a8653` | `arith_need_entail` | 3 (1) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:arith_need_entail_63c4d729` | `arith_need_entail` | 2 (1) | `fixed` | `71e6268` — Restricted `prove.py` `other_wraps` strictly to compiler-generated `__ode2_elem_*` wrappers so user spec helpers (`spec. |
| `cluster:arith_need_entail_f52d8c14` | `arith_need_entail` | 2 (1) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:compile_or_parse_error_3440ddb3` | `compile_or_parse_error` | 2 (1) | `model_limit` | `71e6268` — Candidate transcription typo (50-char pin instead of 52-char pin); `ode_unified.py` already diagnoses the exact length m |
| `cluster:compile_or_parse_error_f95cfbbf` | `compile_or_parse_error` | 2 (1) | `fixed` | `71e6268` — Added local-scratch recovery guidance to `&out` read diagnostics in `ode2_type.py`; intended write-only capability rule  |
| `cluster:arith_need_compare_3053ba48` | `arith_need_compare` | 1 (1) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:arith_need_compare_309f35e9` | `arith_need_compare` | 1 (1) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:arith_need_compare_34a06848` | `arith_need_compare` | 1 (1) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:arith_need_compare_abf4e0c2` | `arith_need_compare` | 1 (1) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:arith_need_compare_c60c035e` | `arith_need_compare` | 1 (1) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:arith_need_compare_dd00c716` | `arith_need_compare` | 1 (1) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:arith_need_entail_0f36a604` | `arith_need_entail` | 1 (1) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:arith_need_entail_43449fef` | `arith_need_entail` | 1 (1) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:arith_need_entail_9dfa9f02` | `arith_need_entail` | 1 (1) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:arith_need_entail_b5c0dbc2` | `arith_need_entail` | 1 (1) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:arith_need_entail_be577394` | `arith_need_entail` | 1 (1) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:arith_need_entail_e13393f8` | `arith_need_entail` | 1 (1) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:compile_or_parse_error_2b4e79af` | `compile_or_parse_error` | 1 (1) | `model_limit` | `71e6268` — Intended Ode 2.0 static/register/trace rule; added `-> ()`, `mix`, `&out` recovery, and `while` trace-blame diagnostics  |
| `cluster:compile_or_parse_error_36ab8cf4` | `compile_or_parse_error` | 1 (1) | `model_limit` | `71e6268` — Intended Ode 2.0 static/register/trace rule; added `-> ()`, `mix`, `&out` recovery, and `while` trace-blame diagnostics  |
| `cluster:compile_or_parse_error_668dc756` | `compile_or_parse_error` | 1 (1) | `model_limit` | `71e6268` — Intended Ode 2.0 static/register/trace rule; added `-> ()`, `mix`, `&out` recovery, and `while` trace-blame diagnostics  |
| `cluster:compile_or_parse_error_6a8dd81f` | `compile_or_parse_error` | 1 (1) | `model_limit` | `71e6268` — Intended Ode 2.0 static/register/trace rule; added `-> ()`, `mix`, `&out` recovery, and `while` trace-blame diagnostics  |
| `cluster:compile_or_parse_error_97170829` | `compile_or_parse_error` | 1 (1) | `model_limit` | `71e6268` — Intended Ode 2.0 static/register/trace rule; added `-> ()`, `mix`, `&out` recovery, and `while` trace-blame diagnostics  |
| `cluster:reg_alloc_no_free_reg_c22c09f1` | `reg_alloc_no_free_reg` | 1 (1) | `model_limit` | `71e6268` — Intended Ode 2.0 static/register/trace rule; added `-> ()`, `mix`, `&out` recovery, and `while` trace-blame diagnostics  |
| `cluster:spec_name_scope_330b629f` | `spec_name_scope` | 1 (1) | `fixed` | `71e6268` — Rewrote flattened local struct fields (`st.a` -> `st__a`) and folded declared `const`s inside loop `invariant` and `decr |
| `cluster:spec_need_open_4bbceaa1` | `spec_need_open` | 1 (1) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:stack_budget_exceeded_22b27e32` | `stack_budget_exceeded` | 1 (1) | `fixed` | `71e6268` — Added local frame + largest direct callee stack breakdown in `ode_unified.py` stack-budget diagnostics. |
| `cluster:trace_refusal_4af4f678` | `trace_refusal` | 1 (1) | `model_limit` | `71e6268` — Intended Ode 2.0 static/register/trace rule; added `-> ()`, `mix`, `&out` recovery, and `while` trace-blame diagnostics  |
| `cluster:trace_refusal_8b394b7d` | `trace_refusal` | 1 (1) | `model_limit` | `71e6268` — Intended Ode 2.0 static/register/trace rule; added `-> ()`, `mix`, `&out` recovery, and `while` trace-blame diagnostics  |
| `cluster:arith_need_entail_54454361` | `arith_need_entail` | 4 (0) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:compile_or_parse_error_69ff6161` | `compile_or_parse_error` | 3 (0) | `model_limit` | `71e6268` — Intended Ode 2.0 static/register/trace rule; added `-> ()`, `mix`, `&out` recovery, and `while` trace-blame diagnostics  |
| `cluster:compile_or_parse_error_789a6336` | `compile_or_parse_error` | 3 (0) | `model_limit` | `71e6268` — Intended Ode 2.0 static/register/trace rule; added `-> ()`, `mix`, `&out` recovery, and `while` trace-blame diagnostics  |
| `cluster:compile_or_parse_error_a4a0cd69` | `compile_or_parse_error` | 3 (0) | `model_limit` | `71e6268` — Intended Ode 2.0 static/register/trace rule; added `-> ()`, `mix`, `&out` recovery, and `while` trace-blame diagnostics  |
| `cluster:arith_need_compare_cac7ca08` | `arith_need_compare` | 2 (0) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:arith_need_entail_57c1ac77` | `arith_need_entail` | 2 (0) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:arith_need_entail_68989015` | `arith_need_entail` | 2 (0) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:arith_need_entail_6a5ce413` | `arith_need_entail` | 2 (0) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:arith_need_entail_8975c11e` | `arith_need_entail` | 2 (0) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:arith_need_entail_bd99f4f0` | `arith_need_entail` | 2 (0) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:compile_or_parse_error_049ab0de` | `compile_or_parse_error` | 2 (0) | `model_limit` | `71e6268` — Intended Ode 2.0 static/register/trace rule; added `-> ()`, `mix`, `&out` recovery, and `while` trace-blame diagnostics  |
| `cluster:no_candidate_1bb6891c` | `no_candidate` | 2 (0) | `fixed` | `71e6268` — Sharpened `no_candidate` retry prompt in `run_suite.py` instructing models never to withhold complete `.ode` code in pro |
| `cluster:place_error_2b120c24` | `place_error` | 2 (0) | `model_limit` | `71e6268` — Candidate proof decomposition, stub implementation, or local frame size gap; Commit 305 fixed the underlying lowering/pr |
| `cluster:reg_alloc_no_free_reg_e0ff2d29` | `reg_alloc_no_free_reg` | 2 (0) | `model_limit` | `71e6268` — Intended Ode 2.0 static/register/trace rule; added `-> ()`, `mix`, `&out` recovery, and `while` trace-blame diagnostics  |
| `cluster:unsupported_spec_or_hl_6f8b29b3` | `unsupported_spec_or_hl` | 2 (0) | `fixed` | `71e6268` — Validated capability modes and stripped `&`/`&out`/`&mut` `RefExpr` arguments on `inline fn` calls in `ode2_proto.py` ( |
| `cluster:other_58af85fc` | `other` | 1 (0) | `fixed` | `71e6268` — Stopped canonicalizing bare local buffers in identity prefix comprehensions in `ode2_lower.py` (refused at exact invaria |
| `cluster:other_73433985` | `other` | 1 (0) | `fixed` | `71e6268` — Stopped canonicalizing bare local buffers in identity prefix comprehensions in `ode2_lower.py` (refused at exact invaria |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_selfload` | `meta_speedup` | 5 (0) | `deferred` | `71e6268` — Sol arm64 X25519 stragglers spent 160-255s in long proof search on `decode` comparisons; deferred phase profiling and me |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | `71e6268` — Sol arm64 X25519 stragglers spent 160-255s in long proof search on `decode` comparisons; deferred phase profiling and me |
| `straggler:x25519__gpt-6.2-sol__x86_64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | `71e6268` — Sol arm64 X25519 stragglers spent 160-255s in long proof search on `decode` comparisons; deferred phase profiling and me |
| `surge:place_error` | `place_error` | 11 (0) | `fixed` | `71e6268` — Fixed top drivers of place/other/scope jumps in Commit 305 (`le_bytes` wrapper, `spec fn` non-bare `FrameRun` lift, loca |

### Automated Smell Hits
- `call_buf_not_words`: 3 files
- `framerun_join_or_multibyte`: 3 files
- `inline_stack_unspill`: 1 files
