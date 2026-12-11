# Results: Pre-Registered Cold-Room Suite `pilot-c335-ode2-x25519-unlock`

- **Pre-registration commit:** `f50dfddaee52e40536d7d62b2b71ead692970e3b`
- **Finished (UTC):** `2026-12-11T20:08:15Z`
- **Strict pass rate:** **2/12** finished cells
- **Independent second verifier (`ode-verify2`):** **2/2** passing cells dual-verified
- **Real-silicon native harness:** **2/2** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **2/12** finished cells
- **Total rounds / API spend:** 57 rounds, **$12.21** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Verdict | Rounds | Cost (USD) | Code | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | FAIL (arith_need_entail) | 5 | $1.67 | — | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | FAIL (arith_need_entail) | 5 | $2.04 | — | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | FAIL (arith_need_entail) | 5 | $0.56 | — | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | FAIL (arith_need_entail) | 5 | $0.75 | — | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | PASS (R4) | 4 | $1.04 | 16 fns / 1007 insns / 4124 B | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | PASS (R3) | 3 | $0.87 | 14 fns / 977 insns / 3237 B | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | FAIL (arith_need_entail) | 5 | $0.42 | — | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | FAIL (arith_need_entail) | 5 | $0.37 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | FAIL (arith_need_entail) | 5 | $1.63 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | FAIL (arith_need_entail) | 5 | $1.80 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | FAIL (arith_need_entail) | 5 | $0.48 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | FAIL (arith_need_compare) | 5 | $0.56 | — | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 23 |
| `compile_or_parse_error` | 10 |
| `arith_need_compare` | 8 |
| `reg_alloc_no_free_reg` | 5 |
| `place_error` | 4 |
| `trace_refusal` | 3 |
| `stack_budget_exceeded` | 1 |
| `unsupported_spec_or_hl` | 1 |
