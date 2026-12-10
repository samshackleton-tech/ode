# Results: Pre-Registered Cold-Room Suite `crucible15-huff-x25519-zfd-c268`

- **Pre-registration commit:** `1b72e716ed5bc6fe7a4b284bab119f84d85ed30c`
- **Finished (UTC):** `2026-12-10T04:56:51Z`
- **Strict pass rate:** **5/36** finished cells
- **Independent second verifier (`ode-verify2`):** **5/5** passing cells dual-verified
- **Real-silicon native harness:** **5/5** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **5/36** finished cells
- **Total rounds / API spend:** 177 rounds, **$25.66** USD

## Arm-by-Arm Controlled A/B Comparison

Each row summarizes all cells assigned to one experimental arm: pass rate, rounds and time to pass, API cost, and efficiency of verified code.

| Arm | Passes | Mean rounds (pass) | Mean tool s | Mean total s | Cost (USD) | Mean insns | Mean `cyc/B` | Mean saved regs | Mean stack B | Spills / `stack var` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `exp_prompt` | **1/18** | 5.00 | 66.94 | 344.2 | $13.53 | 2937.0 | — | — | — | — |
| `exp_selfload` | **4/18** | 4.25 | 59.19 | 347.9 | $12.13 | 1924.5 | — | — | — | — |

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (other) | 5 | — | — | $0.02 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (no_candidate) | 5 | — | — | $0.03 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.02 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (place_error) | 5 | — | — | $0.06 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.61 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | PASS (R4, best R4) | 4 | — | — | $1.40 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | PASS (R5, best R5) | 5 | — | — | $2.07 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | PASS (R4, best R4) | 4 | — | — | $1.60 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.61 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $0.54 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.53 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $0.58 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.05 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.05 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.28 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | PASS (R4, best R4) | 4 | — | — | $0.98 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $1.42 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | PASS (R5, best R5) | 5 | — | — | $1.28 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.53 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $0.44 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.42 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $0.42 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.05 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (place_error) | 5 | — | — | $0.05 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (place_error) | 5 | — | — | $0.03 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (calling_syntax_error) | 5 | — | — | $0.05 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.96 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $1.77 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.70 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $1.80 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.61 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $0.51 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.58 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.54 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 66 |
| `arith_need_compare` | 37 |
| `compile_or_parse_error` | 22 |
| `reg_alloc_no_free_reg` | 14 |
| `place_error` | 11 |
| `no_candidate` | 7 |
| `output_token_limit` | 4 |
| `spec_fact_form` | 4 |
| `spec_need_open` | 2 |
| `stack_budget_exceeded` | 2 |
| `calling_syntax_error` | 1 |
| `concrete_counterexample` | 1 |
| `other` | 1 |
