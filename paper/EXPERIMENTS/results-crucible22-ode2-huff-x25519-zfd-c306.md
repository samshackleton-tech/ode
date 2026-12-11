# Results: Pre-Registered Cold-Room Suite `crucible22-ode2-huff-x25519-zfd-c306`

- **Pre-registration commit:** `e7437470ec14f3f496781ede87b10d1b675a1e18`
- **Finished (UTC):** `2026-12-11T08:19:19Z`
- **Strict pass rate:** **1/36** finished cells
- **Independent second verifier (`ode-verify2`):** **1/1** passing cells dual-verified
- **Real-silicon native harness:** **1/1** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **1/36** finished cells
- **Total rounds / API spend:** 179 rounds, **$28.36** USD

## Arm-by-Arm Controlled A/B Comparison

Each row summarizes all cells assigned to one experimental arm: pass rate, rounds and time to pass, API cost, and efficiency of verified code.

| Arm | Passes | Mean rounds (pass) | Mean tool s | Mean total s | Cost (USD) | Mean insns | Mean `cyc/B` | Mean saved regs | Mean stack B | Spills / `stack var` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `exp_prompt` | **0/18** | — | 71.39 | 341.1 | $15.04 | — | — | — | — | — |
| `exp_selfload` | **1/18** | 4.00 | 71.80 | 323.0 | $13.32 | 1009.0 | — | — | — | — |

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.02 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $0.02 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.02 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $0.03 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.64 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (spec_need_open) | 5 | — | — | $1.51 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.97 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $1.83 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.67 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.71 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.67 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.73 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (place_error) | 5 | — | — | $0.02 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.03 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $1.40 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | PASS (R4, best R4) | 4 | — | — | $0.94 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $2.11 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $1.47 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.44 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.40 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.55 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $0.44 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (place_error) | 5 | — | — | $0.03 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.01 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (place_error) | 5 | — | — | $0.02 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $2.19 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $1.90 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $2.11 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $2.25 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.60 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $0.52 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.56 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.50 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 57 |
| `arith_need_compare` | 43 |
| `compile_or_parse_error` | 35 |
| `reg_alloc_no_free_reg` | 12 |
| `place_error` | 8 |
| `unsupported_spec_or_hl` | 7 |
| `trace_refusal` | 5 |
| `stack_budget_exceeded` | 4 |
| `concrete_counterexample` | 2 |
| `no_candidate` | 2 |
| `call_contract_args` | 1 |
| `spec_fact_form` | 1 |
| `spec_need_open` | 1 |
