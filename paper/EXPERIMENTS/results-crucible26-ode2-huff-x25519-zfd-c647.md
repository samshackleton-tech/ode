# Results: Pre-Registered Cold-Room Suite `crucible26-ode2-huff-x25519-zfd-c647`

- **Pre-registration commit:** `20b43d1eb50c2c31d0e024f01ce94c29d6d3e99b`
- **Finished (UTC):** `2026-12-15T08:49:28Z`
- **Strict pass rate:** **7/36** finished cells
- **Independent second verifier (`ode-verify2`):** **7/7** passing cells dual-verified
- **Real-silicon native harness:** **7/7** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **7/36** finished cells
- **Total rounds / API spend:** 172 rounds, **$25.93** USD

## Arm-by-Arm Controlled A/B Comparison

Each row summarizes all cells assigned to one experimental arm: pass rate, rounds and time to pass, API cost, and efficiency of verified code.

| Arm | Passes | Mean rounds (pass) | Mean tool s | Mean total s | Cost (USD) | Mean insns | Mean `cyc/B` | Mean saved regs | Mean stack B | Spills / `stack var` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `exp_prompt` | **4/18** | 3.50 | 114.36 | 379.9 | $12.89 | 1034.5 | — | — | — | — |
| `exp_selfload` | **3/18** | 4.33 | 71.30 | 309.5 | $13.04 | 1396.3 | — | — | — | — |

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.05 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $0.02 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (concrete_counterexample) | 5 | — | — | $0.04 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.01 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.79 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (place_error) | 5 | — | — | $1.87 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (place_error) | 5 | — | — | $2.22 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | PASS (R5, best R5) | 5 | — | — | $1.98 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.72 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.67 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.72 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.69 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.03 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (place_error) | 5 | — | — | $0.03 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | PASS (R3, best R3) | 3 | — | — | $0.79 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $1.42 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | PASS (R4, best R4) | 4 | — | — | $1.12 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | PASS (R3, best R3) | 3 | — | — | $0.96 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | PASS (R3, best R3) | 3 | — | — | $0.30 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (concrete_counterexample) | 5 | — | — | $0.41 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | PASS (R4, best R4) | 4 | — | — | $0.38 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | PASS (R5, best R5) | 5 | — | — | $0.35 | shown | NATIVE_PASS 50/50 |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.02 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $0.01 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.02 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $0.01 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.61 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $1.60 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (spec_need_open) | 5 | — | — | $1.78 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $1.88 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.58 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.53 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.70 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.57 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 57 |
| `compile_or_parse_error` | 26 |
| `arith_need_compare` | 19 |
| `trace_refusal` | 16 |
| `concrete_counterexample` | 13 |
| `reg_alloc_no_free_reg` | 11 |
| `place_error` | 10 |
| `stack_budget_exceeded` | 6 |
| `spec_need_open` | 3 |
| `no_candidate` | 2 |
| `spec_fact_form` | 1 |
| `unsupported_spec_or_hl` | 1 |
