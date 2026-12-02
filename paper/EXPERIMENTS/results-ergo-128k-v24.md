# Results: Pre-Registered Cold-Room Suite `ergo-128k-v24`

- **Pre-registration commit:** `124fdb70bdc78b49b1529043298f735d580d39d2`
- **Finished (UTC):** `2026-12-02T02:06:40Z`
- **Strict pass rate:** **16/18** finished cells
- **Independent second verifier (`ode-verify2`):** **16/16** passing cells dual-verified
- **Real-silicon native harness:** **16/16** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **16/18** finished cells
- **Total rounds / API spend:** 42 rounds, **$8.53** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `blake3_compress_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.03 -> **0.03** | 256 B | $0.86 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.73 -> **1.73** | 256 B | $0.40 | shown | NATIVE_PASS 121/121 |
| `ct_base64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 2.33 -> **2.33** | 4 B | $0.20 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.75 -> **2.75** | 4 B | $0.31 | shown | NATIVE_PASS 333/333 |
| `der_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.63 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.33 | shown | NATIVE_PASS 257/257 |
| `dns_qname_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.25 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.50 -> **0.50** | 161 B | $0.28 | shown | NATIVE_PASS 1342/1342 |
| `ebpf` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.06 -> **0.06** | 443 B | $0.38 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.37 -> **0.37** | 462 B | $0.41 | shown | NATIVE_PASS 7/7 |
| `ipv4_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.34 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.75 -> **0.75** | 4 B | $0.33 | shown | NATIVE_PASS 607/607 |
| `sha256_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.18 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 4.32 -> **4.32** | 256 B | $0.26 | shown | NATIVE_PASS 264/264 |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $1.21 | — | not_run |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $1.06 | — | not_run |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.53 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.58 | shown | NATIVE_PASS (105 tests) |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 11 |
| `arith_need_compare` | 6 |
| `other` | 2 |
| `output_token_limit` | 2 |
| `prover_fast_fail` | 2 |
| `reg_alloc_no_free_reg` | 1 |
| `stack_budget_exceeded` | 1 |
| `unsupported_spec_or_hl` | 1 |
