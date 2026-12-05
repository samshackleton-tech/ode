# Results: Pre-Registered Cold-Room Suite `crucible1-chacha20-poly1305-selfload-c166`

- **Pre-registration commit:** `693aaccdc6523df2a7e8a7bf54aded363fb5b3dd`
- **Finished (UTC):** `2026-12-05T22:35:17Z`
- **Strict pass rate:** **0/8** finished cells
- **Independent second verifier (`ode-verify2`):** **0/0** passing cells dual-verified
- **Real-silicon native harness:** **0/0** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **0/8** finished cells
- **Total rounds / API spend:** 25 rounds, **$2.86** USD

## Arm-by-Arm Controlled A/B Comparison

Each row summarizes all cells assigned to one experimental arm: pass rate, rounds and time to pass, API cost, and efficiency of verified code.

| Arm | Passes | Mean rounds (pass) | Mean tool s | Mean total s | Cost (USD) | Mean insns | Mean `cyc/B` | Mean saved regs | Mean stack B | Spills / `stack var` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `exp_prompt` | **0/4** | — | 17.66 | 433.3 | $1.56 | — | — | — | — | — |
| `exp_selfload` | **0/4** | — | 8.83 | 388.2 | $1.30 | — | — | — | — | — |

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (word_vector_rule) | 5 | — | — | $0.44 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (api_error) | 2 | — | — | $0.13 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (spec_need_open) | 5 | — | — | $0.49 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (spec_need_open) | 5 | — | — | $0.49 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `arm64` | `exp_prompt` | FAIL (output_token_limit) | 2 | — | — | $0.30 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `arm64` | `exp_selfload` | FAIL (output_token_limit) | 2 | — | — | $0.33 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `x86_64` | `exp_prompt` | FAIL (output_token_limit) | 2 | — | — | $0.34 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `x86_64` | `exp_selfload` | FAIL (output_token_limit) | 2 | — | — | $0.34 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `output_token_limit` | 8 |
| `spec_need_open` | 4 |
| `compile_or_parse_error` | 3 |
| `reg_alloc_no_free_reg` | 3 |
| `word_vector_rule` | 3 |
| `place_error` | 2 |
| `api_error` | 1 |
| `stack_budget_exceeded` | 1 |
