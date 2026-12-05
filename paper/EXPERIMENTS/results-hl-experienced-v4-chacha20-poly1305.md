# Results: Pre-Registered Cold-Room Suite `hl-experienced-v4-chacha20-poly1305`

- **Pre-registration commit:** `a927500d0441c0ea40a02c10ce8457ce56e52fee`
- **Finished (UTC):** `2026-12-05T17:06:38Z`
- **Strict pass rate:** **0/6** finished cells
- **Independent second verifier (`ode-verify2`):** **0/0** passing cells dual-verified
- **Real-silicon native harness:** **0/0** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **0/6** finished cells
- **Total rounds / API spend:** 30 rounds, **$2.28** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `chacha20_poly1305` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (prover_fast_fail) | 5 | — | — | $0.04 | — | not_run |
| `chacha20_poly1305` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (prover_fact_cap) | 5 | — | — | $0.05 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `arm64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.57 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.48 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `arm64` | `ode` | FAIL (word_vector_rule) | 5 | — | — | $0.61 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.52 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `reg_alloc_no_free_reg` | 10 |
| `other` | 4 |
| `spec_need_open` | 4 |
| `concrete_counterexample` | 2 |
| `prover_fact_cap` | 2 |
| `prover_fast_fail` | 2 |
| `word_vector_rule` | 2 |
| `arith_need_entail` | 1 |
| `compile_or_parse_error` | 1 |
| `place_error` | 1 |
| `unsupported_spec_or_hl` | 1 |
