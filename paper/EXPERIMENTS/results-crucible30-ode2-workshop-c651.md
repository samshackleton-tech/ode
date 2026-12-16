# Results: Pre-Registered Cold-Room Suite `crucible30-ode2-workshop-c651`

- **Pre-registration commit:** `14562d9884c5c6dcb21277f4b7abe2ef384578f5`
- **Finished (UTC):** `2026-12-15T21:17:55Z`
- **Strict pass rate:** **22/72** finished cells
- **Independent second verifier (`ode-verify2`):** 23 successful audits, including late results
- **Real-silicon native harness:** 23 passes on matching hardware, including late results
- **Dual-verified + native intersection:** **22/72** finished cells
- **Total rounds / API spend:** 1744 rounds, **$95.44** USD

### Time to a working library

A miss counts as 720 seconds. The columns count complete deliveries by each time, out of 36 assignments per workflow.

| Workflow | Mean wait | 120 s | 300 s | 600 s | 720 s | Late passes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| batch | 615.60 s | 0 | 4 | 10 | 10 | 1 |
| workshop | 575.19 s | 4 | 8 | 9 | 12 | 0 |

Mean seconds saved per assignment by the Workshop: +40.41.
Pairs delivered on time: both 9, batch only 1, Workshop only 3, neither 23.

## Arm-by-Arm Controlled A/B Comparison

Each row summarizes all cells assigned to one experimental arm: pass rate, rounds and time to pass, API cost, and efficiency of verified code.

| Arm | Passes | Mean rounds (pass) | Mean tool s | Mean total s | Cost (USD) | Mean insns | Mean `cyc/B` | Mean saved regs | Mean stack B | Spills / `stack var` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `batch_prompt` | **5/18** | 4.60 | 155.63 | 617.2 | $19.41 | 1265.6 | — | — | — | — |
| `batch_selfload` | **5/18** | 5.80 | 184.30 | 642.2 | $20.80 | 1289.8 | — | — | — | — |
| `workshop_prompt` | **6/18** | 2.00 | 161.85 | 503.4 | $24.28 | 1405.3 | — | — | — | — |
| `workshop_selfload` | **6/18** | 8.33 | 247.62 | 595.8 | $30.95 | 1926.7 | — | — | — | — |

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `batch_prompt` | MISS (window_closed) | 33 | — | — | $0.05 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `batch_selfload` | MISS (window_closed) | 35 | — | — | $0.05 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `workshop_prompt` | MISS (window_closed) | 75 | — | — | $0.15 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `workshop_selfload` | MISS (window_closed) | 25 | — | — | $0.05 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `batch_prompt` | MISS (window_closed) | 52 | — | — | $0.07 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `batch_selfload` | MISS (window_closed) | 51 | — | — | $0.07 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `workshop_prompt` | MISS (window_closed) | 36 | — | — | $0.10 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `workshop_selfload` | MISS (window_closed) | 62 | — | — | $0.21 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `batch_prompt` | MISS (window_closed) | 5 | — | — | $2.02 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `batch_selfload` | LATE (728.272 s) | 6 | — | — | $2.34 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `workshop_prompt` | PASS (322.614 s) | 1 | — | — | $1.43 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `workshop_selfload` | PASS (637.257 s) | 1 | — | — | $1.48 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `batch_prompt` | PASS (343.062 s) | 3 | — | — | $1.39 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `batch_selfload` | PASS (585.685 s) | 4 | — | — | $2.47 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `workshop_prompt` | PASS (211.204 s) | 1 | — | — | $1.53 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `workshop_selfload` | PASS (185.112 s) | 1 | — | — | $1.29 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `batch_prompt` | MISS (window_closed) | 3 | — | — | $0.59 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `batch_selfload` | MISS (window_closed) | 6 | — | — | $0.90 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `workshop_prompt` | MISS (window_closed) | 10 | — | — | $1.85 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `workshop_selfload` | MISS (window_closed) | 20 | — | — | $1.30 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `batch_prompt` | MISS (window_closed) | 6 | — | — | $1.17 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `batch_selfload` | MISS (window_closed) | 5 | — | — | $0.96 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `workshop_prompt` | MISS (window_closed) | 11 | — | — | $1.55 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `workshop_selfload` | MISS (window_closed) | 4 | — | — | $1.05 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `batch_prompt` | MISS (window_closed) | 44 | — | — | $0.12 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `batch_selfload` | MISS (window_closed) | 15 | — | — | $0.04 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `workshop_prompt` | MISS (window_closed) | 80 | — | — | $0.15 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `workshop_selfload` | MISS (window_closed) | 79 | — | — | $0.25 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `batch_prompt` | MISS (window_closed) | 43 | — | — | $0.12 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `batch_selfload` | MISS (window_closed) | 45 | — | — | $0.12 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `workshop_prompt` | MISS (window_closed) | 81 | — | — | $0.16 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `workshop_selfload` | MISS (window_closed) | 72 | — | — | $0.16 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `batch_prompt` | PASS (444.615 s) | 8 | — | — | $1.89 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `batch_selfload` | PASS (305.506 s) | 5 | — | — | $1.42 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `workshop_prompt` | PASS (104.608 s) | 2 | — | — | $0.70 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `workshop_selfload` | PASS (98.555 s) | 2 | — | — | $0.68 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `batch_prompt` | PASS (174.725 s) | 3 | — | — | $0.96 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `batch_selfload` | PASS (252.360 s) | 4 | — | — | $1.38 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `workshop_prompt` | PASS (103.301 s) | 1 | — | — | $0.80 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `workshop_selfload` | PASS (102.919 s) | 2 | — | — | $0.87 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `batch_prompt` | PASS (367.848 s) | 6 | — | — | $0.53 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `batch_selfload` | PASS (242.540 s) | 5 | — | — | $0.39 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `workshop_prompt` | PASS (155.146 s) | 4 | — | — | $0.23 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `workshop_selfload` | MISS (api_error) | 1 | — | — | $0.78 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `batch_prompt` | PASS (191.995 s) | 3 | — | — | $0.27 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `batch_selfload` | PASS (533.275 s) | 11 | — | — | $0.94 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `workshop_prompt` | PASS (129.935 s) | 3 | — | — | $0.27 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `workshop_selfload` | PASS (661.017 s) | 21 | — | — | $2.83 | shown | NATIVE_PASS 50/50 |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `batch_prompt` | MISS (window_closed) | 25 | — | — | $0.13 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `batch_selfload` | MISS (window_closed) | 78 | — | — | $0.10 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `workshop_prompt` | MISS (window_closed) | 63 | — | — | $0.18 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `workshop_selfload` | MISS (window_closed) | 69 | — | — | $0.19 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `batch_prompt` | MISS (window_closed) | 72 | — | — | $0.12 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `batch_selfload` | MISS (window_closed) | 81 | — | — | $0.11 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `workshop_prompt` | MISS (window_closed) | 49 | — | — | $0.17 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `workshop_selfload` | MISS (window_closed) | 69 | — | — | $0.22 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `batch_prompt` | MISS (window_closed) | 9 | — | — | $4.47 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `batch_selfload` | MISS (window_closed) | 8 | — | — | $3.33 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `workshop_prompt` | MISS (window_closed) | 18 | — | — | $5.36 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `workshop_selfload` | MISS (window_closed) | 32 | — | — | $9.55 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `batch_prompt` | MISS (window_closed) | 8 | — | — | $3.25 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `batch_selfload` | MISS (window_closed) | 8 | — | — | $3.76 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `workshop_prompt` | MISS (window_closed) | 24 | — | — | $8.06 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `workshop_selfload` | PASS (715.236 s) | 23 | — | — | $5.72 | shown | NATIVE_PASS 56/56 |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `batch_prompt` | MISS (window_closed) | 10 | — | — | $1.10 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `batch_selfload` | MISS (window_closed) | 10 | — | — | $1.22 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `workshop_prompt` | MISS (window_closed) | 37 | — | — | $1.40 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `workshop_selfload` | MISS (window_closed) | 26 | — | — | $1.86 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `batch_prompt` | MISS (window_closed) | 9 | — | — | $1.17 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `batch_selfload` | MISS (window_closed) | 9 | — | — | $1.19 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `workshop_prompt` | MISS (api_error) | 1 | — | — | $0.19 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `workshop_selfload` | MISS (window_closed) | 10 | — | — | $2.45 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_compare` | 670 |
| `arith_need_below` | 502 |
| `arith_need_entail` | 206 |
| `compile_or_parse_error` | 123 |
| `place_error` | 100 |
| `trace_refusal` | 33 |
| `call_contract_args` | 28 |
| `no_candidate` | 14 |
| `call_write_contract` | 13 |
| `reg_alloc_no_free_reg` | 8 |
| `unsupported_spec_or_hl` | 6 |
| `other` | 5 |
| `concrete_counterexample` | 3 |
| `spec_need_open` | 3 |
| `stack_budget_exceeded` | 3 |
| `api_error` | 2 |
| `spec_fact_form` | 1 |
| `spec_name_scope` | 1 |
