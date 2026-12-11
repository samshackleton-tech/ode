# Ode Crucible Report: `crucible19-ode2-huff-x25519-zfd-c299`

## 1. Meta (Harness, Spend, Concurrency, Self-Loaded Experience)
- **Cells:** 36 | **Strict passes:** 0/36 | **Verify2:** 0 | **Native:** 0 | **Spend:** `$25.2798`

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `claude-haiku-5.5` | `gpt-6.2-astra` | `gpt-6.2-sol` | All models |
| --- | --- | :---: | :---: | :---: | ---: |
| crucible19-ode2-huff-x25519-zfd-c299 | `x25519` | 🟥🟥🟥🟥 ($0.049 · 300.1s api · 1.9s ode) | 🟥🟥🟥🟥 ($1.577 · 293.6s api · 5.9s ode) | 🟥🟥🟥🟥 ($0.596 · 487.9s api · 10.7s ode) | **0/12** ($0.740 · 360.5s api · 6.2s ode) |
| crucible19-ode2-huff-x25519-zfd-c299 | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.039 · 223.0s api · 1.8s ode) | 🟥🟥🟥🟥 ($1.233 · 226.8s api · 10.3s ode) | 🟥🟥🟥🟥 ($0.420 · 339.4s api · 3.4s ode) | **0/12** ($0.564 · 263.1s api · 5.2s ode) |
| crucible19-ode2-huff-x25519-zfd-c299 | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.030 · 182.1s api · 6.9s ode) | 🟥🟥🟥🟥 ($1.776 · 345.7s api · 4.8s ode) | 🟥🟥🟥🟥 ($0.601 · 493.3s api · 4.1s ode) | **0/12** ($0.802 · 340.4s api · 5.3s ode) |
| **All Crucibles** | **All tasks** | **0/12** ($0.039 · 235.1s api · 3.5s ode; tot $0.47) | **0/12** ($1.529 · 288.7s api · 7.0s ode; tot $18.34) | **0/12** ($0.539 · 440.2s api · 6.1s ode; tot $6.47) | **0/36** ($0.702; tot $25.28) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| crucible19-ode2-huff-x25519-zfd-c299 | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.039 | 235.1 s | 3.5 s | **238.6 s** | $0.47 |
| crucible19-ode2-huff-x25519-zfd-c299 | `gpt-6.2-astra` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $1.529 | 288.7 s | 7.0 s | **295.7 s** | $18.34 |
| crucible19-ode2-huff-x25519-zfd-c299 | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.539 | 440.2 s | 6.1 s | **446.3 s** | $6.47 |
| **crucible19-ode2-huff-x25519-zfd-c299** | **All models** | — | **0/36 (0.0%)** | **$0.702** | **321.3 s** | **5.5 s** | **326.9 s** | **$25.28** |

### crucible19-ode2-huff-x25519-zfd-c299 — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.055 | 354.4 s | 1.6 s | **356.0 s** |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.042 | 263.9 s | 2.0 s | **265.9 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.046 | 258.5 s | 1.8 s | **260.3 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.052 | 323.8 s | 2.2 s | **325.9 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.392 | 259.9 s | 2.6 s | **262.6 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.494 | 278.1 s | 3.7 s | **281.8 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.867 | 354.6 s | 13.5 s | **368.1 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.555 | 281.7 s | 4.0 s | **285.7 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.490 | 398.0 s | 16.1 s | **414.0 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.622 | 517.1 s | 9.2 s | **526.3 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.660 | 542.0 s | 13.6 s | **555.6 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.612 | 494.6 s | 4.0 s | **498.7 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.043 | 262.9 s | 1.6 s | **264.5 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.034 | 188.9 s | 2.3 s | **191.2 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.040 | 214.8 s | 1.2 s | **216.0 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.041 | 225.5 s | 1.9 s | **227.4 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.129 | 212.6 s | 8.8 s | **221.5 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.176 | 220.2 s | 13.8 s | **234.0 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.332 | 240.6 s | 3.8 s | **244.5 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.295 | 233.8 s | 14.7 s | **248.6 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.387 | 313.1 s | 2.7 s | **315.8 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.385 | 315.2 s | 2.5 s | **317.7 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.464 | 377.9 s | 4.1 s | **382.0 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.443 | 351.3 s | 4.4 s | **355.7 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.031 | 191.0 s | 7.5 s | **198.5 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.026 | 172.6 s | 5.2 s | **177.8 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.035 | 202.4 s | 12.2 s | **214.7 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.027 | 162.3 s | 2.6 s | **164.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.758 | 359.9 s | 6.6 s | **366.5 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.619 | 311.1 s | 5.2 s | **316.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.819 | 345.8 s | 3.2 s | **349.0 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.905 | 365.9 s | 4.1 s | **370.1 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.580 | 485.1 s | 1.9 s | **487.1 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.583 | 485.3 s | 5.1 s | **490.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.646 | 527.2 s | 5.1 s | **532.3 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.594 | 475.6 s | 4.4 s | **480.0 s** |

### Paired Baseline Delta (`results-crucible18-huff-x25519-zfd-c286.json` -> `results-crucible19-ode2-huff-x25519-zfd-c299.json`)
- **Matched cells:** 36 | **Strict passes:** 8 -> **0** (-8) | **Spend:** `$25.78` -> `$25.28`
- **PASS -> FAIL flips:**
  - `x25519` `gpt-6.2-astra` `arm64` `exp_prompt`: `['arith_need_entail', 'arith_need_entail', 'arith_need_entail', 'arith_need_entail', 'passed']` -> `['compile_or_parse_error', 'compile_or_parse_error', 'compile_or_parse_error', 'unsupported_spec_or_hl', 'unsupported_spec_or_hl']`
  - `x25519` `gpt-6.2-astra` `arm64` `exp_selfload`: `['arith_need_entail', 'arith_need_entail', 'arith_need_entail', 'arith_need_entail', 'passed']` -> `['compile_or_parse_error', 'unsupported_spec_or_hl', 'reg_alloc_no_free_reg', 'unsupported_spec_or_hl', 'unsupported_spec_or_hl']`
  - `x25519` `gpt-6.2-astra` `x86_64` `exp_prompt`: `['arith_need_entail', 'arith_need_entail', 'spec_need_open', 'passed']` -> `['unsupported_spec_or_hl', 'unsupported_spec_or_hl', 'unsupported_spec_or_hl', 'arith_need_entail', 'unsupported_spec_or_hl']`
  - `x25519` `gpt-6.2-astra` `x86_64` `exp_selfload`: `['arith_need_entail', 'arith_need_entail', 'passed']` -> `['compile_or_parse_error', 'compile_or_parse_error', 'unsupported_spec_or_hl', 'unsupported_spec_or_hl', 'unsupported_spec_or_hl']`
  - `zstd_frame_decode` `gpt-6.2-astra` `arm64` `exp_prompt`: `['arith_need_compare', 'arith_need_entail', 'passed']` -> `['compile_or_parse_error', 'compile_or_parse_error', 'unsupported_spec_or_hl', 'unsupported_spec_or_hl', 'arith_need_compare']`
  - `zstd_frame_decode` `gpt-6.2-astra` `arm64` `exp_selfload`: `['arith_need_entail', 'arith_need_entail', 'arith_need_entail', 'passed']` -> `['compile_or_parse_error', 'compile_or_parse_error', 'unsupported_spec_or_hl', 'arith_need_compare', 'arith_need_compare']`
  - `zstd_frame_decode` `gpt-6.2-astra` `x86_64` `exp_prompt`: `['arith_need_compare', 'arith_need_compare', 'arith_need_entail', 'spec_need_open', 'passed']` -> `['trace_refusal', 'trace_refusal', 'compile_or_parse_error', 'unsupported_spec_or_hl', 'unsupported_spec_or_hl']`
  - `zstd_frame_decode` `gpt-6.2-astra` `x86_64` `exp_selfload`: `['trace_refusal', 'arith_need_compare', 'arith_need_compare', 'arith_need_entail', 'passed']` -> `['compile_or_parse_error', 'unsupported_spec_or_hl', 'unsupported_spec_or_hl', 'arith_need_compare', 'arith_need_compare']`

| Failure / Round Category | Baseline | Current | Delta |
| --- | ---: | ---: | ---: |
| `compile_or_parse_error` | 23 | 82 | **+59** |
| `arith_need_entail` | 63 | 7 | **-56** |
| `unsupported_spec_or_hl` | 0 | 38 | **+38** |
| `arith_need_compare` | 32 | 9 | **-23** |
| `place_error` | 15 | 0 | **-15** |
| `trace_refusal` | 2 | 16 | **+14** |
| `passed` | 8 | 0 | **-8** |
| `reg_alloc_no_free_reg` | 13 | 17 | **+4** |
| `spec_fact_form` | 3 | 0 | **-3** |
| `spec_need_open` | 3 | 0 | **-3** |
| `concrete_counterexample` | 2 | 0 | **-2** |
| `calling_syntax_error` | 0 | 1 | **+1** |
| `no_candidate` | 2 | 3 | **+1** |
| `other` | 0 | 1 | **+1** |
| `output_token_limit` | 5 | 4 | **-1** |
| `output_token_limit_partial` | 1 | 2 | **+1** |
| `spec_operand_kind` | 1 | 0 | **-1** |
| `stack_budget_exceeded` | 1 | 0 | **-1** |

### Self-Load Experience Audit (`exp_selfload` vs `exp_prompt`)
- **Matched pairs:** 18 | **Passes:** `exp_selfload` 0/18 vs `exp_prompt` 0/18 | **Latency:** `exp_selfload` faster on 9/18 pairs by active wall time (API+tool mean: 319.9s vs 333.8s)
- **Zero-file loads (`[]`):** 1/18 (`zstd_frame_decode__claude-haiku-5.5__x86_64__exp_selfload`)
- **Skipped `field_notes.md`:** 1/18

## 2. Ode Toolchain Behavior (Steps 1–8)
- **Steps 1–2 (Zero-History Audits):** 8 zero-history audit runs across `Core.lean`, `verify2-rs/src/`, `ode_audit.py`, and `ode2_*.py` (`$1.22` total); 13 findings landed in Commit 298 (`99e7b2a`), plus 6 dogfooding compiler fixes landed while porting the 3 tasks to pure Ode 2.0 in Commit 299 (`de066c0`).
- **Steps 4–5 (Harness Bugs & Speedups):** Crucible 19 finished all 36 cells in 18.9 min (`$25.28`); 6/6 reference controls passed dual verification and native execution on Linux x86-64 and Apple Silicon (`50/50`, `26/26` in 3.02s, `56/56`). Commit 301 (`a0f65ed`) fixed `classify_failure` for `other_d826c5b2` (`call_contract_args`), persisted `native_status` and `verify2_pass` on every attempted round, recorded `queue_wait_s` and LOAD token/cache metrics, retained late LOAD files across `latest` compaction, and labeled API+tool vs. active wall means distinctly. Haiku R1 truncation at `effort=medium` (6/12 Haiku cells, 847s) is targeted by testing `effort_by_model: {"anthropic/claude-haiku-5.5": "low"}` in Crucible 20.
- **Step 6 (Verifiers):** Zero Lean `odeverify` vs. Rust `ode-verify2` parity mismatches across all 180 rounds and 6/6 reference controls. Fixed `proof-core/built.py` in Commit 301 (`a0f65ed`) so `odespec` is always built and freshness-checked alongside `odeverify` and `odeprove`.
- **Step 7 (Compiler / Prover / Adviser):** The drop from 8/36 (Crucible 18) to 0/36 was caused primarily by 136/180 early front-end/contract refusals on the brand-new Ode 2.0 compiler (82 compile/parse, 38 contract lowering, 16 trace refusals). Commit 301 (`a0f65ed`) fixed all top front-end bugs: nested `select(...)` false refusal (13 rounds), write-only `&out` and `const` trace cleanliness bugs (16 rounds), generalized loop prefix comprehensions with alpha-matched caching and exact bound checks (16 rounds), named integer `const` resolution in `requires` (3+ rounds), `inline fn` `&`/`&out` `RefExpr` unwrapping, fixed-size `&[u8; N]` -> `&[u8]` slice coercion, and `ensures result < K` refinement folding. Replaying 7 saved Crucible 19 candidates on Commit 301 advanced 7/7 past their blockers (2 reaching the prover directly).
- **Step 8 (Docs & Error Messages):** Purged all stale pre-2.0 diagnostic strings (`stack(arch)`, `maintains`, `join maintains`, `returns`, `def`, mangled `m1__` names) from `hl_alloc.py`, `ode_hl.py`, `ode_audit.py`, and `ode_unified.py`; added explicit Ode 2.0 source-line diagnostics for invalid `requires`/`ensures`, missing `ensures result == ...`, `stack(...)` on locals/params, missing `: TYPE` on `const`, and `for <arch>` before `{`; sharpened `docs/QUICKSTART.md` (`3,360` words `<= 3,481`).

## 3. Ode Language Learnings & Step 9 Residual Failure RCA
- **Primary finding:** Because Crucible 19 was the first live 36-cell evaluation on pure Ode 2.0, almost every cell exhausted its 5 rounds fighting brand-new front-end bugs and stale pre-2.0 allocator hints (`stack(arm64) var b` silently misparsed into a dead call!) before reaching arithmetic or proof composition. All 8 Astra PASS->FAIL flips from Crucible 18 (4 `x25519` + 4 `zstd_frame_decode`) stalled in compile/parse, contract lowering, or trace-refusal rounds rather than arithmetic limits.
- **Secondary residual gaps (deferred to Crucible 20 empirical measurement):** After Commit 301 clears the early front-end wall, Crucible 20 will cleanly measure true Ode 2.0 pass lift on all 3 tasks (including whether `x25519` and `zstd_frame_decode` need read-only struct-field bounds in `requires`, initialized local-struct `&` call arguments, or small finite-case spec simplification). No verifier expansion is justified until Crucible 20 measures the post-Commit-301 baseline.

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:unsupported_spec_or_hl_5b06f14e` | `unsupported_spec_or_hl` | 16 (2) | `fixed` | `a0f65ed` — Folded `ensures result < K` / `<= K` into return refinements and rejected non-equality `ensures` clauses at their exact  |
| `cluster:compile_or_parse_error_1cbde686` | `compile_or_parse_error` | 13 (2) | `fixed` | `a0f65ed` — Allowed nested `select(...)` and scalar casts inside select arms in `ode2_type.py`; named offending callee and qualified |
| `cluster:compile_or_parse_error_8aeec87b` | `compile_or_parse_error` | 11 (2) | `fixed` | `a0f65ed` — Generalized loop prefix comprehensions in `ode2_lower.py`: verify matching upper bounds, canonicalize identity comprehen |
| `cluster:compile_or_parse_error_b8bb856d` | `compile_or_parse_error` | 5 (1) | `fixed` | `a0f65ed` — Generalized loop prefix comprehensions in `ode2_lower.py`: verify matching upper bounds, canonicalize identity comprehen |
| `cluster:arith_need_entail_48d288d1` | `arith_need_entail` | 2 (1) | `model_limit` | `a0f65ed` — Candidate proof/implementation gap (missing case split, missing limb bound, or placeholder stub body). Removed stale pr |
| `cluster:compile_or_parse_error_8ec1e887` | `compile_or_parse_error` | 2 (1) | `fixed` | `a0f65ed` — Sharpened Ode 2.0 diagnostics: concrete `ensures` example on missing contracts, both line numbers on duplicate struct-fi |
| `cluster:reg_alloc_no_free_reg_3da2a98e` | `reg_alloc_no_free_reg` | 2 (1) | `fixed` | `a0f65ed` — Replaced all stale pre-2.0 `stack(arch)`/`maintains` register-allocator hints in `hl_alloc.py` and `ode_hl.py` with pure |
| `cluster:reg_alloc_no_free_reg_eeb180a1` | `reg_alloc_no_free_reg` | 2 (1) | `fixed` | `a0f65ed` — Replaced all stale pre-2.0 `stack(arch)`/`maintains` register-allocator hints in `hl_alloc.py` and `ode_hl.py` with pure |
| `cluster:reg_alloc_no_free_reg_fcdc2f19` | `reg_alloc_no_free_reg` | 2 (1) | `fixed` | `a0f65ed` — Replaced all stale pre-2.0 `stack(arch)`/`maintains` register-allocator hints in `hl_alloc.py` and `ode_hl.py` with pure |
| `cluster:unsupported_spec_or_hl_17d49259` | `unsupported_spec_or_hl` | 2 (1) | `fixed` | `a0f65ed` — Diagnosed non-linear struct-field reads and spec-fn calls in `requires` at their exact `.ode` source line in `ode2_lowe |
| `cluster:arith_need_compare_0a452dd5` | `arith_need_compare` | 1 (1) | `model_limit` | `a0f65ed` — Candidate proof/implementation gap (missing case split, missing limb bound, or placeholder stub body). Removed stale pr |
| `cluster:arith_need_compare_1a4a9f97` | `arith_need_compare` | 1 (1) | `model_limit` | `a0f65ed` — Candidate proof/implementation gap (missing case split, missing limb bound, or placeholder stub body). Removed stale pr |
| `cluster:arith_need_compare_3ca38b84` | `arith_need_compare` | 1 (1) | `model_limit` | `a0f65ed` — Candidate proof/implementation gap (missing case split, missing limb bound, or placeholder stub body). Removed stale pr |
| `cluster:arith_need_compare_b8ba58fa` | `arith_need_compare` | 1 (1) | `model_limit` | `a0f65ed` — Candidate proof/implementation gap (missing case split, missing limb bound, or placeholder stub body). Removed stale pr |
| `cluster:arith_need_entail_57c1ac77` | `arith_need_entail` | 1 (1) | `model_limit` | `a0f65ed` — Candidate proof/implementation gap (missing case split, missing limb bound, or placeholder stub body). Removed stale pr |
| `cluster:arith_need_entail_d079beb5` | `arith_need_entail` | 1 (1) | `model_limit` | `a0f65ed` — Candidate proof/implementation gap (missing case split, missing limb bound, or placeholder stub body). Removed stale pr |
| `cluster:calling_syntax_error_b3619046` | `calling_syntax_error` | 1 (1) | `fixed` | `a0f65ed` — Enforced `ensures result == EXPR` on every non-void `fn` at `ode2_lower.py` source level before calling-clause emission. |
| `cluster:compile_or_parse_error_01914b7a` | `compile_or_parse_error` | 1 (1) | `fixed` | `a0f65ed` — Sharpened Ode 2.0 diagnostics: concrete `ensures` example on missing contracts, both line numbers on duplicate struct-fi |
| `cluster:compile_or_parse_error_01dc5f37` | `compile_or_parse_error` | 1 (1) | `fixed` | `a0f65ed` — Sharpened Ode 2.0 diagnostics: concrete `ensures` example on missing contracts, both line numbers on duplicate struct-fi |
| `cluster:compile_or_parse_error_10c62216` | `compile_or_parse_error` | 1 (1) | `fixed` | `a0f65ed` — Sharpened Ode 2.0 diagnostics: concrete `ensures` example on missing contracts, both line numbers on duplicate struct-fi |
| `cluster:compile_or_parse_error_1424dbad` | `compile_or_parse_error` | 1 (1) | `fixed` | `a0f65ed` — Sharpened Ode 2.0 diagnostics: concrete `ensures` example on missing contracts, both line numbers on duplicate struct-fi |
| `cluster:compile_or_parse_error_8f9d5056` | `compile_or_parse_error` | 1 (1) | `fixed` | `a0f65ed` — Sharpened Ode 2.0 diagnostics: concrete `ensures` example on missing contracts, both line numbers on duplicate struct-fi |
| `cluster:compile_or_parse_error_d660fcaf` | `compile_or_parse_error` | 1 (1) | `fixed` | `a0f65ed` — Auto-coerced fixed-size `&[u8; N]` array arguments to `(ptr, N)` when calling functions expecting `&[u8]` slice paramete |
| `cluster:compile_or_parse_error_f95cfbbf` | `compile_or_parse_error` | 1 (1) | `fixed` | `a0f65ed` — Intended Ode 2.0 capability (`&out` write-only) and Option 1A (`var :=`) rules; reinforced cleanly in updated `docs/QUIC |
| `cluster:other_d826c5b2` | `other` | 1 (1) | `fixed` | `a0f65ed` — Fixed `run_suite.py::classify_failure` to classify `a called function is given a run of bytes...` as `call_contract_args |
| `cluster:reg_alloc_no_free_reg_5e18b0e1` | `reg_alloc_no_free_reg` | 1 (1) | `fixed` | `a0f65ed` — Replaced all stale pre-2.0 `stack(arch)`/`maintains` register-allocator hints in `hl_alloc.py` and `ode_hl.py` with pure |
| `cluster:reg_alloc_no_free_reg_bf55b4b4` | `reg_alloc_no_free_reg` | 1 (1) | `fixed` | `a0f65ed` — Replaced all stale pre-2.0 `stack(arch)`/`maintains` register-allocator hints in `hl_alloc.py` and `ode_hl.py` with pure |
| `cluster:reg_alloc_no_free_reg_cad6bbe3` | `reg_alloc_no_free_reg` | 1 (1) | `fixed` | `a0f65ed` — Replaced all stale pre-2.0 `stack(arch)`/`maintains` register-allocator hints in `hl_alloc.py` and `ode_hl.py` with pure |
| `cluster:unsupported_spec_or_hl_4f78c5be` | `unsupported_spec_or_hl` | 1 (1) | `fixed` | `a0f65ed` — Resolved non-shadowed declared integer `const`s in `requires` in both `ode2_lower.py` and `statement.py::linear_expr`. |
| `cluster:unsupported_spec_or_hl_55ef2f30` | `unsupported_spec_or_hl` | 1 (1) | `fixed` | `a0f65ed` — Diagnosed non-linear struct-field reads and spec-fn calls in `requires` at their exact `.ode` source line in `ode2_lowe |
| `cluster:unsupported_spec_or_hl_94c50edd` | `unsupported_spec_or_hl` | 1 (1) | `fixed` | `a0f65ed` — Resolved non-shadowed declared integer `const`s in `requires` in both `ode2_lower.py` and `statement.py::linear_expr`. |
| `cluster:unsupported_spec_or_hl_d1a93400` | `unsupported_spec_or_hl` | 1 (1) | `fixed` | `a0f65ed` — Resolved non-shadowed declared integer `const`s in `requires` in both `ode2_lower.py` and `statement.py::linear_expr`. |
| `cluster:unsupported_spec_or_hl_e48da21d` | `unsupported_spec_or_hl` | 1 (1) | `fixed` | `a0f65ed` — Diagnosed non-linear struct-field reads and spec-fn calls in `requires` at their exact `.ode` source line in `ode2_lowe |
| `cluster:trace_refusal_2bb08937` | `trace_refusal` | 14 (0) | `fixed` | `a0f65ed` — Fixed `ode2_type.py` trace propagation: ignored write-only `&out` args in return trace cleanliness, propagated trace cle |
| `cluster:compile_or_parse_error_5e4f3e07` | `compile_or_parse_error` | 10 (0) | `fixed` | `a0f65ed` — Added construct-specific Ode 2.0 parser diagnostics in `ode2_parse.py` for missing `: TYPE` on `const`, `for <arch>` bef |
| `cluster:output_token_limit_625e8a61` | `output_token_limit` | 4 (0) | `deferred` | `a0f65ed` — Haiku R1 reasoning truncation at `effort=medium` (6/12 Haiku cells, 847s); testing `effort_by_model: {'anthropic/claude- |
| `cluster:compile_or_parse_error_05e7d1b3` | `compile_or_parse_error` | 3 (0) | `fixed` | `a0f65ed` — Added construct-specific Ode 2.0 parser diagnostics in `ode2_parse.py` for missing `: TYPE` on `const`, `for <arch>` bef |
| `cluster:compile_or_parse_error_69ff6161` | `compile_or_parse_error` | 3 (0) | `fixed` | `a0f65ed` — Intended Ode 2.0 capability (`&out` write-only) and Option 1A (`var :=`) rules; reinforced cleanly in updated `docs/QUIC |
| `cluster:no_candidate_1bb6891c` | `no_candidate` | 3 (0) | `deferred` | `a0f65ed` — Haiku R1 reasoning truncation at `effort=medium` (6/12 Haiku cells, 847s); testing `effort_by_model: {'anthropic/claude- |
| `cluster:compile_or_parse_error_29c22d10` | `compile_or_parse_error` | 2 (0) | `fixed` | `a0f65ed` — Fixed `ode2_type.py` trace propagation: ignored write-only `&out` args in return trace cleanliness, propagated trace cle |
| `cluster:compile_or_parse_error_837b6fb8` | `compile_or_parse_error` | 2 (0) | `fixed` | `a0f65ed` — Added construct-specific Ode 2.0 parser diagnostics in `ode2_parse.py` for missing `: TYPE` on `const`, `for <arch>` bef |
| `cluster:compile_or_parse_error_d65a9b94` | `compile_or_parse_error` | 2 (0) | `fixed` | `a0f65ed` — Sharpened Ode 2.0 diagnostics: concrete `ensures` example on missing contracts, both line numbers on duplicate struct-fi |
| `cluster:output_token_limit_parti_c8d3205b` | `output_token_limit_partial` | 2 (0) | `deferred` | `a0f65ed` — Haiku R1 reasoning truncation at `effort=medium` (6/12 Haiku cells, 847s); testing `effort_by_model: {'anthropic/claude- |
| `cluster:reg_alloc_no_free_reg_dac0c8d1` | `reg_alloc_no_free_reg` | 2 (0) | `fixed` | `a0f65ed` — Replaced all stale pre-2.0 `stack(arch)`/`maintains` register-allocator hints in `hl_alloc.py` and `ode_hl.py` with pure |
| `cluster:trace_refusal_be38ddf7` | `trace_refusal` | 2 (0) | `fixed` | `a0f65ed` — Fixed `ode2_type.py` trace propagation: ignored write-only `&out` args in return trace cleanliness, propagated trace cle |
| `cluster:unsupported_spec_or_hl_29e5708a` | `unsupported_spec_or_hl` | 2 (0) | `fixed` | `a0f65ed` — Fixed `ode2_proto.py` `_expand_inline_call` to unwrap `&` and `&out` `RefExpr` arguments (matching `&mut`) so `inline fn |
| `cluster:unsupported_spec_or_hl_6f8b29b3` | `unsupported_spec_or_hl` | 2 (0) | `fixed` | `a0f65ed` — Fixed `ode2_proto.py` `_expand_inline_call` to unwrap `&` and `&out` `RefExpr` arguments (matching `&mut`) so `inline fn |
| `cluster:unsupported_spec_or_hl_e1a076f6` | `unsupported_spec_or_hl` | 2 (0) | `fixed` | `a0f65ed` — Diagnosed non-linear struct-field reads and spec-fn calls in `requires` at their exact `.ode` source line in `ode2_lowe |
| `surge:compile_or_parse_error` | `compile_or_parse_error` | 82 (0) | `fixed` | `a0f65ed` — Root-caused and fixed all top contributors in Commit 301 (nested `select`, prefix comprehensions, named `const`s in `req |
| `surge:unsupported_spec_or_hl` | `unsupported_spec_or_hl` | 38 (0) | `fixed` | `a0f65ed` — Root-caused and fixed all top contributors in Commit 301 (nested `select`, prefix comprehensions, named `const`s in `req |
| `surge:trace_refusal` | `trace_refusal` | 16 (0) | `fixed` | `a0f65ed` — Fixed `ode2_type.py` trace propagation: ignored write-only `&out` args in return trace cleanliness, propagated trace cle |

### Automated Smell Hits
- `call_arity_mismatch`: 1 files
