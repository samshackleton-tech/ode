# Results: Pre-Registered Cold-Room Suite `pilot-c325-ode2-tighten-diag`

- **Pre-registration commit:** `17f32c18b1d12aab26aa89709d22680b841e7dae`
- **Finished (UTC):** `2026-12-11T15:00:03Z`
- **Strict pass rate:** **0/12** finished cells
- **Independent second verifier (`ode-verify2`):** **0/0** passing cells dual-verified
- **Real-silicon native harness:** **0/0** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **0/12** finished cells
- **Total rounds / API spend:** 60 rounds, **$11.96** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Verdict | Rounds | Cost (USD) | Code | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | FAIL (arith_need_entail) | 5 | $1.41 | — | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | FAIL (arith_need_entail) | 5 | $1.80 | — | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | FAIL (unsupported_spec_or_hl) | 5 | $0.62 | — | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | FAIL (spec_need_open) | 5 | $0.69 | — | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | FAIL (arith_need_compare) | 5 | $1.31 | — | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | FAIL (compile_or_parse_error) | 5 | $1.26 | — | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | FAIL (arith_need_entail) | 5 | $0.31 | — | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | FAIL (arith_need_entail) | 5 | $0.33 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | FAIL (arith_need_entail) | 5 | $1.80 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | FAIL (spec_fact_form) | 5 | $1.30 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | FAIL (arith_need_entail) | 5 | $0.62 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | FAIL (arith_need_compare) | 5 | $0.51 | — | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 28 |
| `arith_need_compare` | 10 |
| `compile_or_parse_error` | 7 |
| `place_error` | 4 |
| `reg_alloc_no_free_reg` | 3 |
| `unsupported_spec_or_hl` | 3 |
| `call_contract_args` | 1 |
| `concrete_counterexample` | 1 |
| `spec_fact_form` | 1 |
| `spec_need_open` | 1 |
| `trace_refusal` | 1 |
