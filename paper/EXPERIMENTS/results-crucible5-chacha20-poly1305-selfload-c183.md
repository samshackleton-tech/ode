# Results: Pre-Registered Cold-Room Suite `crucible5-chacha20-poly1305-selfload-c183`

- **Pre-registration commit:** `265c9756a191e5e7c789fc5e0f3030949b7d4214`
- **Finished (UTC):** `2026-12-06T06:43:01Z`
- **Strict pass rate:** **0/12** finished cells
- **Independent second verifier (`ode-verify2`):** **0/0** passing cells dual-verified
- **Real-silicon native harness:** **0/0** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **0/12** finished cells
- **Total rounds / API spend:** 60 rounds, **$7.77** USD

## Arm-by-Arm Controlled A/B Comparison

Each row summarizes all cells assigned to one experimental arm: pass rate, rounds and time to pass, API cost, and efficiency of verified code.

| Arm | Passes | Mean rounds (pass) | Mean tool s | Mean total s | Cost (USD) | Mean insns | Mean `cyc/B` | Mean saved regs | Mean stack B | Spills / `stack var` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `exp_prompt` | **0/6** | — | 119.87 | 342.2 | $4.07 | — | — | — | — | — |
| `exp_selfload` | **0/6** | — | 67.76 | 264.0 | $3.70 | — | — | — | — | — |

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.26 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $1.16 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.35 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (other) | 5 | — | — | $1.50 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.49 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.40 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (spec_depth_limit) | 5 | — | — | $0.60 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (spec_depth_limit) | 5 | — | — | $0.38 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `arm64` | `exp_prompt` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.11 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.13 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `x86_64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.26 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `x86_64` | `exp_selfload` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $0.13 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `stack_budget_exceeded` | 12 |
| `arith_need_entail` | 11 |
| `compile_or_parse_error` | 11 |
| `reg_alloc_no_free_reg` | 7 |
| `arith_need_compare` | 6 |
| `other` | 3 |
| `spec_depth_limit` | 3 |
| `place_error` | 2 |
| `spec_need_open` | 2 |
| `unsupported_spec_or_hl` | 2 |
| `prover_fast_fail` | 1 |
