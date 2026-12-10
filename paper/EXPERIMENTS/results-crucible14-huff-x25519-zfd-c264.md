# Results: Pre-Registered Cold-Room Suite `crucible14-huff-x25519-zfd-c264`

- **Pre-registration commit:** `a41b8a113715d3bbe936556e51eb0e4471301d79`
- **Finished (UTC):** `2026-12-10T02:09:12Z`
- **Strict pass rate:** **2/36** finished cells
- **Independent second verifier (`ode-verify2`):** **2/2** passing cells dual-verified
- **Real-silicon native harness:** **2/2** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **2/36** finished cells
- **Total rounds / API spend:** 179 rounds, **$25.92** USD

## Arm-by-Arm Controlled A/B Comparison

Each row summarizes all cells assigned to one experimental arm: pass rate, rounds and time to pass, API cost, and efficiency of verified code.

| Arm | Passes | Mean rounds (pass) | Mean tool s | Mean total s | Cost (USD) | Mean insns | Mean `cyc/B` | Mean saved regs | Mean stack B | Spills / `stack var` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `exp_prompt` | **2/18** | 4.50 | 62.63 | 406.0 | $12.95 | 3043.5 | — | — | — | — |
| `exp_selfload` | **0/18** | — | 73.00 | 381.3 | $12.97 | — | — | — | — | — |

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.03 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $0.05 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.02 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (place_error) | 5 | — | — | $0.02 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | PASS (R4, best R4) | 4 | — | — | $1.60 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $1.95 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | PASS (R5, best R5) | 5 | — | — | $1.96 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (spec_need_open) | 5 | — | — | $1.77 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.65 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $0.52 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.57 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.52 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.07 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.03 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.05 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.06 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.25 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $1.44 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.36 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (spec_depth_limit) | 5 | — | — | $1.29 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.39 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (spec_need_open) | 5 | — | — | $0.39 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.49 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.36 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.06 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.04 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.06 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (place_error) | 5 | — | — | $0.04 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.57 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $1.73 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (spec_fact_form) | 5 | — | — | $1.76 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (place_error) | 5 | — | — | $1.81 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (spec_need_open) | 5 | — | — | $0.52 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (place_error) | 5 | — | — | $0.46 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.54 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.50 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 58 |
| `arith_need_compare` | 25 |
| `compile_or_parse_error` | 24 |
| `place_error` | 18 |
| `reg_alloc_no_free_reg` | 17 |
| `spec_depth_limit` | 8 |
| `spec_fact_form` | 8 |
| `spec_need_open` | 7 |
| `output_token_limit` | 5 |
| `call_write_contract` | 1 |
| `calling_syntax_error` | 1 |
| `no_candidate` | 1 |
| `other` | 1 |
| `output_token_limit_partial` | 1 |
| `stack_budget_exceeded` | 1 |
| `unsupported_spec_or_hl` | 1 |
