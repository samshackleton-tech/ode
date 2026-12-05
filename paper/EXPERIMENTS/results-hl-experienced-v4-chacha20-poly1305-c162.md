# Results: Pre-Registered Cold-Room Suite `hl-experienced-v4-chacha20-poly1305-c162`

- **Pre-registration commit:** `3a9c47a5ba070cdd97c4304aef79babd8ff5d75d`
- **Finished (UTC):** `2026-12-05T20:20:09Z`
- **Strict pass rate:** **0/4** finished cells
- **Independent second verifier (`ode-verify2`):** **0/0** passing cells dual-verified
- **Real-silicon native harness:** **0/0** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **0/4** finished cells
- **Total rounds / API spend:** 17 rounds, **$2.25** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.53 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.50 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.61 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `x86_64` | `ode` | FAIL (output_token_limit_partial) | 2 | — | — | $0.61 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 5 |
| `spec_need_open` | 3 |
| `compile_or_parse_error` | 2 |
| `reg_alloc_no_free_reg` | 2 |
| `arith_need_compare` | 1 |
| `concrete_counterexample` | 1 |
| `other` | 1 |
| `output_token_limit` | 1 |
| `output_token_limit_partial` | 1 |
