# Results: Pre-Registered Cold-Room Suite `pilot-c311-ode2-struct-chain`

- **Pre-registration commit:** `b438b05500f30b308af9b8c802ecc83272f2a4a5`
- **Finished (UTC):** `2026-12-11T10:59:54Z`
- **Strict pass rate:** **0/12** finished cells
- **Independent second verifier (`ode-verify2`):** **0/0** passing cells dual-verified
- **Real-silicon native harness:** **0/0** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **0/12** finished cells
- **Total rounds / API spend:** 60 rounds, **$13.01** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Verdict | Rounds | Cost (USD) | Code | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | FAIL (arith_need_entail) | 5 | $1.75 | — | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | FAIL (arith_need_entail) | 5 | $1.73 | — | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | FAIL (arith_need_entail) | 5 | $0.59 | — | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | FAIL (compile_or_parse_error) | 5 | $0.52 | — | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | FAIL (arith_need_entail) | 5 | $1.51 | — | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | FAIL (arith_need_entail) | 5 | $1.44 | — | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | FAIL (arith_need_entail) | 5 | $0.34 | — | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | FAIL (arith_need_entail) | 5 | $0.39 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | FAIL (arith_need_compare) | 5 | $1.80 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | FAIL (spec_fact_form) | 5 | $1.85 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | FAIL (arith_need_entail) | 5 | $0.46 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | FAIL (trace_refusal) | 5 | $0.63 | — | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 26 |
| `arith_need_compare` | 12 |
| `compile_or_parse_error` | 8 |
| `reg_alloc_no_free_reg` | 4 |
| `unsupported_spec_or_hl` | 4 |
| `concrete_counterexample` | 2 |
| `place_error` | 1 |
| `spec_fact_form` | 1 |
| `stack_budget_exceeded` | 1 |
| `trace_refusal` | 1 |
