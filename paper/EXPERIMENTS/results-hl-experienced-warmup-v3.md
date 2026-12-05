# Results: Pre-Registered Cold-Room Suite `hl-experienced-warmup-v3`

- **Pre-registration commit:** `e0e6c109affbcb97e472f801998dfb0c44f70c59`
- **Finished (UTC):** `2026-12-05T08:22:28Z`
- **Strict pass rate:** **12/16** finished cells
- **Independent second verifier (`ode-verify2`):** **12/12** passing cells dual-verified
- **Real-silicon native harness:** **12/12** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **12/16** finished cells
- **Total rounds / API spend:** 40 rounds, **$3.75** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `blake3_compress_4way` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.92 -> **1.92** | 256 B | $0.11 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.64 -> **1.64** | 256 B | $0.18 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.95 -> **1.95** | 256 B | $0.14 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 1.74 -> **1.74** | 256 B | $0.55 | shown | NATIVE_PASS 121/121 |
| `der_valid` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.13 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.11 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.12 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.16 | shown | NATIVE_PASS 257/257 |
| `sha512` | `openai/gpt-6.2-sol` | `arm64` | `ode` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $0.51 | — | not_run |
| `sha512` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.47 | — | not_run |
| `sha512` | `qwen/qwen4-max` | `arm64` | `ode` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.54 | — | not_run |
| `sha512` | `qwen/qwen4-max` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.54 | — | not_run |
| `utf8_valid` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 4.71 -> **4.71** | 7 B | $0.05 | shown | NATIVE_PASS 680/680 |
| `utf8_valid` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 3.14 -> **3.14** | 7 B | $0.06 | shown | NATIVE_PASS 680/680 |
| `utf8_valid` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 4.79 -> **4.79** | 7 B | $0.04 | shown | NATIVE_PASS 680/680 |
| `utf8_valid` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 3.19 -> **3.19** | 7 B | $0.05 | shown | NATIVE_PASS 680/680 |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 13 |
| `compile_or_parse_error` | 3 |
| `concrete_counterexample` | 3 |
| `spec_need_open` | 3 |
| `other` | 1 |
| `prover_fact_cap` | 1 |
| `prover_fast_fail` | 1 |
| `reg_alloc_no_free_reg` | 1 |
| `stack_budget_exceeded` | 1 |
| `unsupported_spec_or_hl` | 1 |
