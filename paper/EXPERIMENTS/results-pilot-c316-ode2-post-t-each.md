# Results: Pre-Registered Cold-Room Suite `pilot-c316-ode2-post-t-each`

- **Pre-registration commit:** `1240ed2887dd7358450eacc909c0edede90502b2`
- **Finished (UTC):** `2026-12-11T12:08:04Z`
- **Strict pass rate:** **0/12** finished cells
- **Independent second verifier (`ode-verify2`):** **0/0** passing cells dual-verified
- **Real-silicon native harness:** **0/0** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **0/12** finished cells
- **Total rounds / API spend:** 60 rounds, **$12.38** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Verdict | Rounds | Cost (USD) | Code | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | FAIL (arith_need_entail) | 5 | $1.68 | — | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | FAIL (spec_need_open) | 5 | $1.80 | — | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | FAIL (arith_need_entail) | 5 | $0.58 | — | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | FAIL (arith_need_entail) | 5 | $0.62 | — | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | FAIL (place_error) | 5 | $1.11 | — | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | FAIL (arith_need_entail) | 5 | $1.34 | — | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | FAIL (reg_alloc_no_free_reg) | 5 | $0.36 | — | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | FAIL (arith_need_compare) | 5 | $0.39 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | FAIL (arith_need_entail) | 5 | $1.63 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | FAIL (arith_need_entail) | 5 | $1.77 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | FAIL (spec_fact_form) | 5 | $0.52 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | FAIL (arith_need_entail) | 5 | $0.58 | — | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 29 |
| `compile_or_parse_error` | 12 |
| `arith_need_compare` | 5 |
| `place_error` | 4 |
| `reg_alloc_no_free_reg` | 2 |
| `spec_fact_form` | 2 |
| `unsupported_spec_or_hl` | 2 |
| `other` | 1 |
| `spec_need_open` | 1 |
| `stack_budget_exceeded` | 1 |
| `trace_refusal` | 1 |
