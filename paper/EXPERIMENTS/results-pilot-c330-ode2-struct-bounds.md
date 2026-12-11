# Results: Pre-Registered Cold-Room Suite `pilot-c330-ode2-struct-bounds`

- **Pre-registration commit:** `c6a80d05cef7814b27d701c19aa73293f0ad80af`
- **Finished (UTC):** `2026-12-11T17:24:24Z`
- **Strict pass rate:** **2/12** finished cells
- **Independent second verifier (`ode-verify2`):** **2/2** passing cells dual-verified
- **Real-silicon native harness:** **2/2** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **2/12** finished cells
- **Total rounds / API spend:** 59 rounds, **$12.60** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Verdict | Rounds | Cost (USD) | Code | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | FAIL (arith_need_entail) | 5 | $1.87 | — | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | FAIL (arith_need_entail) | 5 | $2.08 | — | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | FAIL (spec_need_open) | 5 | $0.65 | — | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | FAIL (stack_budget_exceeded) | 5 | $0.69 | — | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | PASS (R4) | 4 | $1.13 | 20 fns / 1595 insns / 6504 B | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | PASS (R5) | 5 | $1.31 | 15 fns / 919 insns / 3206 B | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | FAIL (spec_need_open) | 5 | $0.36 | — | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | FAIL (arith_need_compare) | 5 | $0.39 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | FAIL (compile_or_parse_error) | 5 | $1.35 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | FAIL (place_error) | 5 | $1.62 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | FAIL (arith_need_entail) | 5 | $0.61 | — | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | FAIL (unsupported_spec_or_hl) | 5 | $0.54 | — | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 29 |
| `arith_need_compare` | 5 |
| `trace_refusal` | 5 |
| `compile_or_parse_error` | 4 |
| `spec_need_open` | 4 |
| `place_error` | 3 |
| `unsupported_spec_or_hl` | 3 |
| `reg_alloc_no_free_reg` | 2 |
| `stack_budget_exceeded` | 2 |
