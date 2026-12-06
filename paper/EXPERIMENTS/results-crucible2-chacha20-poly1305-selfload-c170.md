# Results: Pre-Registered Cold-Room Suite `crucible2-chacha20-poly1305-selfload-c170`

- **Pre-registration commit:** `0ca1b324f3a0f82fa929369fbf5196556bb096f1`
- **Finished (UTC):** `2026-12-05T23:54:24Z`
- **Strict pass rate:** **0/8** finished cells
- **Independent second verifier (`ode-verify2`):** **0/0** passing cells dual-verified
- **Real-silicon native harness:** **0/0** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **0/8** finished cells
- **Total rounds / API spend:** 31 rounds, **$3.54** USD

## Arm-by-Arm Controlled A/B Comparison

Each row summarizes all cells assigned to one experimental arm: pass rate, rounds and time to pass, API cost, and efficiency of verified code.

| Arm | Passes | Mean rounds (pass) | Mean tool s | Mean total s | Cost (USD) | Mean insns | Mean `cyc/B` | Mean saved regs | Mean stack B | Spills / `stack var` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `exp_prompt` | **0/4** | — | 31.87 | 594.9 | $1.81 | — | — | — | — | — |
| `exp_selfload` | **0/4** | — | 64.05 | 510.0 | $1.73 | — | — | — | — | — |

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.52 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $0.52 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.39 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (spec_depth_limit) | 5 | — | — | $0.59 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `arm64` | `exp_prompt` | FAIL (concrete_counterexample) | 5 | — | — | $0.56 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `arm64` | `exp_selfload` | FAIL (output_token_limit) | 2 | — | — | $0.33 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `x86_64` | `exp_prompt` | FAIL (output_token_limit) | 2 | — | — | $0.34 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `x86_64` | `exp_selfload` | FAIL (output_token_limit) | 2 | — | — | $0.30 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `output_token_limit` | 8 |
| `arith_need_entail` | 4 |
| `reg_alloc_no_free_reg` | 3 |
| `stack_budget_exceeded` | 3 |
| `word_vector_rule` | 3 |
| `compile_or_parse_error` | 2 |
| `concrete_counterexample` | 2 |
| `spec_depth_limit` | 2 |
| `spec_need_open` | 2 |
| `arith_need_compare` | 1 |
| `place_error` | 1 |
