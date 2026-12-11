# Results: Pre-Registered Cold-Room Suite `crucible21-ode2-huff-x25519-zfd-c304`

- **Pre-registration commit:** `26b67b3ad761356bc41f1d94c669b24ff45fcfd1`
- **Finished (UTC):** `2026-12-11T07:22:49Z`
- **Strict pass rate:** **0/36** finished cells
- **Independent second verifier (`ode-verify2`):** **0/0** passing cells dual-verified
- **Real-silicon native harness:** **0/0** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **0/36** finished cells
- **Total rounds / API spend:** 180 rounds, **$28.11** USD

## Arm-by-Arm Controlled A/B Comparison

Each row summarizes all cells assigned to one experimental arm: pass rate, rounds and time to pass, API cost, and efficiency of verified code.

| Arm | Passes | Mean rounds (pass) | Mean tool s | Mean total s | Cost (USD) | Mean insns | Mean `cyc/B` | Mean saved regs | Mean stack B | Spills / `stack var` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `exp_prompt` | **0/18** | — | 74.66 | 348.9 | $15.52 | — | — | — | — | — |
| `exp_selfload` | **0/18** | — | 87.47 | 333.5 | $12.58 | — | — | — | — | — |

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.01 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.02 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.02 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.02 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (other) | 5 | — | — | $2.67 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $1.70 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (spec_name_scope) | 5 | — | — | $1.58 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $1.68 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.60 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.72 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.73 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $0.67 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.03 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.03 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.03 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.28 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (spec_need_open) | 5 | — | — | $1.30 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.42 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (other) | 5 | — | — | $1.29 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (place_error) | 5 | — | — | $0.46 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.35 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.53 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.43 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.02 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (trace_refusal) | 5 | — | — | $0.03 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $0.01 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (place_error) | 5 | — | — | $2.18 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $1.71 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $2.92 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $1.52 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.49 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.52 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.52 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (trace_refusal) | 5 | — | — | $0.56 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 54 |
| `compile_or_parse_error` | 46 |
| `arith_need_compare` | 28 |
| `reg_alloc_no_free_reg` | 14 |
| `place_error` | 11 |
| `trace_refusal` | 7 |
| `other` | 5 |
| `unsupported_spec_or_hl` | 5 |
| `concrete_counterexample` | 2 |
| `no_candidate` | 2 |
| `spec_name_scope` | 2 |
| `call_write_contract` | 1 |
| `entry_missing` | 1 |
| `spec_need_open` | 1 |
| `stack_budget_exceeded` | 1 |
