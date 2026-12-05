# Results: Pre-Registered Cold-Room Suite `hl-hydrogen-warmup-v1`

- **Pre-registration commit:** `ab2be1a1757505cffbd07a0bfb0187da764f62c8`
- **Finished (UTC):** `2026-12-05T05:15:10Z`
- **Strict pass rate:** **6/8** finished cells
- **Independent second verifier (`ode-verify2`):** **6/6** passing cells dual-verified
- **Real-silicon native harness:** **6/6** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **6/8** finished cells
- **Total rounds / API spend:** 17 rounds, **$2.56** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `blake3_compress_4way` | `google/gemini-4-hydrogen` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.92 -> **1.92** | 256 B | $0.18 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `google/gemini-4-hydrogen` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.85 -> **1.85** | 256 B | $0.33 | shown | NATIVE_PASS 121/121 |
| `der_valid` | `google/gemini-4-hydrogen` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.13 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `google/gemini-4-hydrogen` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.14 | shown | NATIVE_PASS 257/257 |
| `sha512` | `google/gemini-4-hydrogen` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.65 | — | not_run |
| `sha512` | `google/gemini-4-hydrogen` | `x86_64` | `ode` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.98 | — | not_run |
| `utf8_valid` | `google/gemini-4-hydrogen` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 4.79 -> **4.79** | 7 B | $0.08 | shown | NATIVE_PASS 680/680 |
| `utf8_valid` | `google/gemini-4-hydrogen` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 3.19 -> **3.19** | 7 B | $0.07 | shown | NATIVE_PASS 680/680 |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 3 |
| `reg_alloc_no_free_reg` | 2 |
| `stack_budget_exceeded` | 2 |
| `compile_or_parse_error` | 1 |
| `concrete_counterexample` | 1 |
| `other` | 1 |
| `unsupported_spec_or_hl` | 1 |
