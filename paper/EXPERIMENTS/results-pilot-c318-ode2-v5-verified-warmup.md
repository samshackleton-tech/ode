# Results: Pre-Registered Cold-Room Suite `pilot-c318-ode2-v5-verified-warmup`

- **Pre-registration commit:** `eb6f6ec7f15a4f4d8c9dc8460db67bd299669bd3`
- **Finished (UTC):** `2026-12-11T13:29:53Z`
- **Strict pass rate:** **1/12** finished cells
- **Independent second verifier (`ode-verify2`):** **1/1** passing cells dual-verified
- **Real-silicon native harness:** **1/1** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **1/12** finished cells
- **Total rounds / API spend:** 60 rounds, **$12.02** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Verdict | Rounds | Cost (USD) | Code | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | FAIL (other) | 5 | $1.55 | — | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | FAIL (reg_alloc_no_free_reg) | 5 | $1.57 | — | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | FAIL (arith_need_entail) | 5 | $0.54 | — | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | FAIL (arith_need_compare) | 5 | $0.68 | — | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | PASS (R5) | 5 | $1.24 | 28 fns / 1413 insns / 5848 B | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | FAIL (compile_or_parse_error) | 5 | $1.34 | — | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | FAIL (arith_need_compare) | 5 | $0.31 | — | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | FAIL (arith_need_compare) | 5 | $0.39 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | FAIL (arith_need_entail) | 5 | $1.62 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | FAIL (arith_need_compare) | 5 | $1.77 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | FAIL (arith_need_entail) | 5 | $0.47 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | FAIL (arith_need_compare) | 5 | $0.53 | — | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 27 |
| `arith_need_compare` | 11 |
| `compile_or_parse_error` | 10 |
| `reg_alloc_no_free_reg` | 5 |
| `other` | 3 |
| `concrete_counterexample` | 2 |
| `place_error` | 1 |
