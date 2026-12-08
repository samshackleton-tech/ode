# Results: Pre-Registered Cold-Room Suite `crucible10-huff-x25519-zfd-c221`

- **Pre-registration commit:** `00c24af0eaaeb4c832ae3515baa4424f3a461bbf`
- **Finished (UTC):** `2026-12-08T06:54:05Z`
- **Strict pass rate:** **5/36** finished cells
- **Independent second verifier (`ode-verify2`):** **5/5** passing cells dual-verified
- **Real-silicon native harness:** **4/5** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **4/36** finished cells
- **Total rounds / API spend:** 178 rounds, **$27.21** USD

## Arm-by-Arm Controlled A/B Comparison

Each row summarizes all cells assigned to one experimental arm: pass rate, rounds and time to pass, API cost, and efficiency of verified code.

| Arm | Passes | Mean rounds (pass) | Mean tool s | Mean total s | Cost (USD) | Mean insns | Mean `cyc/B` | Mean saved regs | Mean stack B | Spills / `stack var` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `exp_prompt` | **3/18** | 4.67 | 41.28 | 348.2 | $13.96 | 2385.3 | — | 1.50 | 768.0 | 0 / 0 |
| `exp_selfload` | **2/18** | 4.50 | 43.50 | 344.7 | $13.25 | 2248.0 | — | 1.50 | 768.0 | 0 / 0 |

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (other) | 5 | — | — | $0.02 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.02 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (place_error) | 5 | — | — | $0.02 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | PASS (R4, best R4) | 4 | — | — | $1.81 | shown | fail |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | PASS (R5, best R5) | 5 | — | — | $1.79 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | PASS (R5, best R5) | 5 | — | — | $1.95 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $1.99 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.53 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $0.51 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.64 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (other) | 5 | — | — | $0.56 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.04 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.06 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.04 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.05 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (place_error) | 5 | — | — | $1.37 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $1.30 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | PASS (R5, best R5) | 5 | — | — | $1.49 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $1.39 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.45 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.38 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.45 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | PASS (R4, best R4) | 4 | — | — | $0.37 | shown | NATIVE_PASS 50/50 |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.05 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.05 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.04 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.05 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $2.10 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (spec_depth_limit) | 5 | — | — | $1.79 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (spec_need_open) | 5 | — | — | $1.66 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (other) | 5 | — | — | $1.73 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.56 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (place_error) | 5 | — | — | $0.57 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.72 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (other) | 5 | — | — | $0.62 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 61 |
| `compile_or_parse_error` | 32 |
| `reg_alloc_no_free_reg` | 18 |
| `place_error` | 17 |
| `arith_need_compare` | 13 |
| `unsupported_spec_or_hl` | 12 |
| `other` | 11 |
| `output_token_limit` | 3 |
| `output_token_limit_partial` | 3 |
| `spec_depth_limit` | 1 |
| `spec_need_open` | 1 |
| `word_vector_rule` | 1 |
