# Results: Pre-Registered Cold-Room Suite `crucible4-chacha20-poly1305-selfload-c178`

- **Pre-registration commit:** `f33e64ac671959707acb005af3c8066cb4028894`
- **Finished (UTC):** `2026-12-06T03:06:05Z`
- **Strict pass rate:** **0/8** finished cells
- **Independent second verifier (`ode-verify2`):** **0/0** passing cells dual-verified
- **Real-silicon native harness:** **0/0** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **0/8** finished cells
- **Total rounds / API spend:** 40 rounds, **$2.17** USD

## Arm-by-Arm Controlled A/B Comparison

Each row summarizes all cells assigned to one experimental arm: pass rate, rounds and time to pass, API cost, and efficiency of verified code.

| Arm | Passes | Mean rounds (pass) | Mean tool s | Mean total s | Cost (USD) | Mean insns | Mean `cyc/B` | Mean saved regs | Mean stack B | Spills / `stack var` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `exp_prompt` | **0/4** | — | 20.48 | 177.8 | $1.07 | — | — | — | — | — |
| `exp_selfload` | **0/4** | — | 40.20 | 196.8 | $1.10 | — | — | — | — | — |

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (prover_fast_fail) | 5 | — | — | $0.40 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.41 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (other) | 5 | — | — | $0.40 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (prover_fast_fail) | 5 | — | — | $0.37 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `arm64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.13 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.17 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `x86_64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.14 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `x86_64` | `exp_selfload` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.14 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `reg_alloc_no_free_reg` | 12 |
| `compile_or_parse_error` | 8 |
| `prover_fast_fail` | 8 |
| `arith_need_entail` | 6 |
| `other` | 2 |
| `stack_budget_exceeded` | 2 |
| `unsupported_spec_or_hl` | 2 |
