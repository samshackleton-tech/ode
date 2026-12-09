# Results: Pre-Registered Cold-Room Suite `crucible13-huff-x25519-zfd-c256`

- **Pre-registration commit:** `912c97d4ae583f1089583b78566d955626955f21`
- **Finished (UTC):** `2026-12-09T20:18:54Z`
- **Strict pass rate:** **1/36** finished cells
- **Independent second verifier (`ode-verify2`):** **1/1** passing cells dual-verified
- **Real-silicon native harness:** **1/1** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **1/36** finished cells
- **Total rounds / API spend:** 177 rounds, **$27.27** USD

## Arm-by-Arm Controlled A/B Comparison

Each row summarizes all cells assigned to one experimental arm: pass rate, rounds and time to pass, API cost, and efficiency of verified code.

| Arm | Passes | Mean rounds (pass) | Mean tool s | Mean total s | Cost (USD) | Mean insns | Mean `cyc/B` | Mean saved regs | Mean stack B | Spills / `stack var` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `exp_prompt` | **0/18** | — | 65.80 | 431.4 | $14.09 | — | — | — | — | — |
| `exp_selfload` | **1/18** | 5.00 | 48.70 | 376.8 | $13.19 | 1125.0 | — | — | — | — |

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.05 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (place_error) | 5 | — | — | $0.02 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.82 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (place_error) | 5 | — | — | $2.01 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (spec_need_open) | 5 | — | — | $1.77 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $1.75 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.62 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.53 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.66 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $0.54 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (output_token_limit) | 5 | — | — | $0.06 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (prover_fast_fail) | 5 | — | — | $0.05 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.05 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.06 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.29 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (place_error) | 5 | — | — | $1.34 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (spec_depth_limit) | 5 | — | — | $1.33 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | PASS (R5, best R5) | 5 | — | — | $1.34 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.53 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.45 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (spec_depth_limit) | 5 | — | — | $0.55 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.42 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (output_token_limit) | 2 | — | — | $0.04 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (place_error) | 5 | — | — | $0.04 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (place_error) | 5 | — | — | $0.04 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.94 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (spec_fact_form) | 5 | — | — | $1.68 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $2.15 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $1.77 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.63 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.48 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.54 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (place_error) | 5 | — | — | $0.64 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 71 |
| `arith_need_compare` | 23 |
| `place_error` | 19 |
| `compile_or_parse_error` | 17 |
| `reg_alloc_no_free_reg` | 17 |
| `spec_depth_limit` | 8 |
| `output_token_limit` | 7 |
| `stack_budget_exceeded` | 3 |
| `no_candidate` | 2 |
| `spec_fact_form` | 2 |
| `spec_need_open` | 2 |
| `calling_syntax_error` | 1 |
| `entry_missing` | 1 |
| `other` | 1 |
| `prover_fast_fail` | 1 |
| `spec_unsupported_op` | 1 |

## Before vs. After Comparison (`crucible12-huff-x25519-zfd-c247` -> `crucible13-huff-x25519-zfd-c256`)

The first table compares totals over the 36 cells that both runs have (the same task, model, target, and arm); each cell was run once in each run, so a difference in one cell may be chance. The second table sets each such cell of the two runs side by side.

| Metric (over the 36 shared cells) | `crucible12-huff-x25519-zfd-c247` | `crucible13-huff-x25519-zfd-c256` | Delta |
| --- | --- | --- | --- |
| Strict passes | 5/36 | 1/36 | -4 |
| Total rounds | 178 | 177 | -1 |
| Total API spend (USD) | $26.93 | $27.27 | $+0.34 |
| Failing rounds: `arith_need_compare` | 20 | 23 | +3 |
| Failing rounds: `arith_need_entail` | 61 | 71 | +10 |
| Failing rounds: `calling_syntax_error` | 2 | 1 | -1 |
| Failing rounds: `compile_or_parse_error` | 22 | 17 | -5 |
| Failing rounds: `concrete_counterexample` | 2 | 0 | -2 |
| Failing rounds: `entry_missing` | 0 | 1 | +1 |
| Failing rounds: `no_candidate` | 3 | 2 | -1 |
| Failing rounds: `other` | 5 | 1 | -4 |
| Failing rounds: `output_token_limit` | 7 | 7 | +0 |
| Failing rounds: `place_error` | 5 | 19 | +14 |
| Failing rounds: `prover_fast_fail` | 0 | 1 | +1 |
| Failing rounds: `reg_alloc_no_free_reg` | 24 | 17 | -7 |
| Failing rounds: `spec_depth_limit` | 8 | 8 | +0 |
| Failing rounds: `spec_fact_form` | 1 | 2 | +1 |
| Failing rounds: `spec_name_scope` | 1 | 0 | -1 |
| Failing rounds: `spec_need_open` | 0 | 2 | +2 |
| Failing rounds: `spec_unsupported_op` | 8 | 1 | -7 |
| Failing rounds: `stack_budget_exceeded` | 3 | 3 | +0 |
| Failing rounds: `trace_refusal` | 1 | 0 | -1 |

| Task | Model | Target | Arm | `crucible12-huff-x25519-zfd-c247` | `crucible13-huff-x25519-zfd-c256` |
| --- | --- | --- | --- | --- | --- |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL ($0.02) | FAIL ($0.04) |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL ($0.01) | FAIL ($0.05) |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL ($0.04) | FAIL ($0.02) |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL ($0.05) | FAIL ($0.02) |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL ($2.03) | FAIL ($1.82) |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | PASS (R5, $1.85) | FAIL ($2.01) |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL ($1.79) | FAIL ($1.77) |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | PASS (R5, $2.08) | FAIL ($1.75) |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL ($0.57) | FAIL ($0.62) |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL ($0.56) | FAIL ($0.53) |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL ($0.63) | FAIL ($0.66) |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL ($0.55) | FAIL ($0.54) |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL ($0.05) | FAIL ($0.06) |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL ($0.04) | FAIL ($0.05) |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL ($0.06) | FAIL ($0.05) |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL ($0.05) | FAIL ($0.06) |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL ($1.35) | FAIL ($1.29) |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL ($1.29) | FAIL ($1.34) |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | PASS (R5, $1.47) | FAIL ($1.33) |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL ($1.25) | PASS (R5, $1.34) |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL ($0.45) | FAIL ($0.53) |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | PASS (R3, $0.26) | FAIL ($0.45) |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL ($0.45) | FAIL ($0.55) |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | PASS (R5, $0.41) | FAIL ($0.42) |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL ($0.04) | FAIL ($0.04) |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL ($0.05) | FAIL ($0.03) |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL ($0.07) | FAIL ($0.04) |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL ($0.06) | FAIL ($0.04) |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL ($1.75) | FAIL ($1.94) |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL ($1.62) | FAIL ($1.68) |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL ($1.94) | FAIL ($2.15) |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL ($1.86) | FAIL ($1.77) |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL ($0.58) | FAIL ($0.63) |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL ($0.54) | FAIL ($0.48) |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL ($0.60) | FAIL ($0.54) |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL ($0.50) | FAIL ($0.64) |
