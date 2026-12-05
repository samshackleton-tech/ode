# Results: Pre-Registered Cold-Room Suite `hl-experienced-v4-chacha20-poly1305-c156`

- **Pre-registration commit:** `b48aa4ae62a72f95418bbb7b36ddd031e132c0a9`
- **Finished (UTC):** `2026-12-05T17:43:29Z`
- **Strict pass rate:** **0/4** finished cells
- **Independent second verifier (`ode-verify2`):** **0/0** passing cells dual-verified
- **Real-silicon native harness:** **0/0** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **0/4** finished cells
- **Total rounds / API spend:** 20 rounds, **$2.32** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `arm64` | `ode` | FAIL (prover_fact_cap) | 5 | — | — | $0.50 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.50 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `arm64` | `ode` | FAIL (place_error) | 5 | — | — | $0.70 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.62 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 6 |
| `reg_alloc_no_free_reg` | 5 |
| `compile_or_parse_error` | 2 |
| `place_error` | 2 |
| `prover_fact_cap` | 2 |
| `spec_need_open` | 2 |
| `unsupported_spec_or_hl` | 1 |
