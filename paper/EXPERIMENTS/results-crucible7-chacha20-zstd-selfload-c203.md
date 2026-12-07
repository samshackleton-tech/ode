# Results: Pre-Registered Cold-Room Suite `crucible7-chacha20-zstd-selfload-c203`

- **Pre-registration commit:** `9fb98df2c557414bad75a77558c9b7c9e4de998f`
- **Finished (UTC):** `2026-12-07T14:53:50Z`
- **Strict pass rate:** **0/24** finished cells
- **Independent second verifier (`ode-verify2`):** **0/0** passing cells dual-verified
- **Real-silicon native harness:** **0/0** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **0/24** finished cells
- **Total rounds / API spend:** 120 rounds, **$15.53** USD

## Arm-by-Arm Controlled A/B Comparison

Each row summarizes all cells assigned to one experimental arm: pass rate, rounds and time to pass, API cost, and efficiency of verified code.

| Arm | Passes | Mean rounds (pass) | Mean tool s | Mean total s | Cost (USD) | Mean insns | Mean `cyc/B` | Mean saved regs | Mean stack B | Spills / `stack var` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `exp_prompt` | **0/12** | — | 38.13 | 194.6 | $8.24 | — | — | — | — | — |
| `exp_selfload` | **0/12** | — | 42.66 | 201.5 | $7.29 | — | — | — | — | — |

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.65 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (spec_need_open) | 5 | — | — | $1.17 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.66 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (stack_budget_exceeded) | 5 | — | — | $1.50 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.38 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (spec_need_open) | 5 | — | — | $0.40 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.42 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.38 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `arm64` | `exp_prompt` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.10 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `arm64` | `exp_selfload` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.25 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `x86_64` | `exp_prompt` | FAIL (prover_fact_cap) | 5 | — | — | $0.06 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `x86_64` | `exp_selfload` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.12 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $1.24 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $1.19 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $1.64 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $1.23 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.45 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.46 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.45 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.37 | — | not_run |
| `zstd_frame_decode` | `qwen/qwen4-max` | `arm64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.08 | — | not_run |
| `zstd_frame_decode` | `qwen/qwen4-max` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.11 | — | not_run |
| `zstd_frame_decode` | `qwen/qwen4-max` | `x86_64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.11 | — | not_run |
| `zstd_frame_decode` | `qwen/qwen4-max` | `x86_64` | `exp_selfload` | FAIL (other) | 5 | — | — | $0.11 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `compile_or_parse_error` | 36 |
| `arith_need_entail` | 29 |
| `reg_alloc_no_free_reg` | 16 |
| `arith_need_compare` | 12 |
| `stack_budget_exceeded` | 12 |
| `unsupported_spec_or_hl` | 5 |
| `other` | 3 |
| `place_error` | 3 |
| `spec_need_open` | 3 |
| `prover_fact_cap` | 1 |
