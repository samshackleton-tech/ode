# Results: Pre-Registered Cold-Room Suite `crucible6-chacha20-poly1305-selfload-c196`

- **Pre-registration commit:** `fea4c99c319dead11a3708f5e50326ccd63f3e69`
- **Finished (UTC):** `2026-12-06T21:50:30Z`
- **Strict pass rate:** **3/12** finished cells
- **Independent second verifier (`ode-verify2`):** **3/3** passing cells dual-verified
- **Real-silicon native harness:** **3/3** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **3/12** finished cells
- **Total rounds / API spend:** 59 rounds, **$6.87** USD

## Arm-by-Arm Controlled A/B Comparison

Each row summarizes all cells assigned to one experimental arm: pass rate, rounds and time to pass, API cost, and efficiency of verified code.

| Arm | Passes | Mean rounds (pass) | Mean tool s | Mean total s | Cost (USD) | Mean insns | Mean `cyc/B` | Mean saved regs | Mean stack B | Spills / `stack var` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `exp_prompt` | **2/6** | 4.50 | 73.76 | 212.5 | $3.32 | 2632.0 | — | 5.00 | 1344.0 | 0 / 57 |
| `exp_selfload` | **1/6** | 5.00 | 60.15 | 219.5 | $3.55 | 2766.0 | — | 2.00 | 1328.0 | 0 / 28 |

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | PASS (R5, best R5) | 5 | — | — | $1.22 | shown | NATIVE_PASS 54/54 |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (spec_depth_limit) | 5 | — | — | $1.38 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | PASS (R4, best R4) | 4 | — | — | $1.16 | shown | NATIVE_PASS 54/54 |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | PASS (R5, best R5) | 5 | — | — | $1.11 | shown | NATIVE_PASS 54/54 |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (spec_need_open) | 5 | — | — | $0.35 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (place_error) | 5 | — | — | $0.31 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (other) | 5 | — | — | $0.39 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.41 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.06 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.10 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `x86_64` | `exp_prompt` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.13 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `x86_64` | `exp_selfload` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $0.25 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 18 |
| `compile_or_parse_error` | 11 |
| `stack_budget_exceeded` | 11 |
| `reg_alloc_no_free_reg` | 6 |
| `place_error` | 3 |
| `other` | 2 |
| `prover_fact_cap` | 1 |
| `prover_fast_fail` | 1 |
| `spec_depth_limit` | 1 |
| `spec_need_open` | 1 |
| `unsupported_spec_or_hl` | 1 |
