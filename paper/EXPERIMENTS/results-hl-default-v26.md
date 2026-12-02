# Results: Pre-Registered Cold-Room Suite `hl-default-v26`

- **Pre-registration commit:** `11dc7434196371bafdf1f61db3e9f7bf26997d9b`
- **Finished (UTC):** `2026-12-02T05:03:48Z`
- **Strict pass rate:** **69/88** finished cells
- **Independent second verifier (`ode-verify2`):** **69/69** passing cells dual-verified
- **Real-silicon native harness:** **69/69** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **69/88** finished cells
- **Total rounds / API spend:** 316 rounds, **$18.51** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `blake3_compress_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.02 -> **0.02** | 256 B | $0.76 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.05 -> **0.05** | 256 B | $0.58 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.92 -> **1.92** | 256 B | $0.01 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 6.36 -> **6.36** | 256 B | $0.03 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.95 -> **1.95** | 256 B | $0.10 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.34 | — | not_run |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.81 | — | not_run |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R6, best R6) | 6 | 1.66 -> **1.66** | 256 B | $0.69 | shown | NATIVE_PASS 121/121 |
| `ct_base32_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.15 -> **1.15** | 8 B | $0.23 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 1.88 -> **1.88** | 8 B | $0.65 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.42 -> **1.42** | 8 B | $0.01 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 2.00 -> **2.00** | 1 B | $0.03 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.17 | — | not_run |
| `ct_base32_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.16 | — | not_run |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (trace_refusal) | 7 | — | — | $0.21 | — | not_run |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.25 | — | not_run |
| `ct_base64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.33 -> **2.33** | 4 B | $0.21 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.75 -> **2.75** | 4 B | $0.18 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.50 -> **1.50** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.00 -> **2.00** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 2.33 -> **2.33** | 4 B | $0.06 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.11 -> **0.11** | 132 B | $0.05 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.42 -> **1.42** | 8 B | $0.09 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.23 | — | not_run |
| `der_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R6, best R6) | 6 | — | — | $0.83 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (other) | 7 | — | — | $1.29 | — | not_run |
| `der_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.01 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.02 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.09 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R6, best R6) | 6 | — | — | $0.20 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.06 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.12 | shown | NATIVE_PASS 257/257 |
| `dns_qname_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.10 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.50 -> **0.50** | 129 B | $0.16 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.17 -> **0.17** | 41 B | $0.02 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.03 | — | not_run |
| `dns_qname_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.17 -> **0.17** | 41 B | $0.02 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.50 -> **0.50** | 161 B | $0.07 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.20 -> **0.20** | 33 B | $0.09 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.49 -> **0.49** | 97 B | $0.07 | shown | NATIVE_PASS 1342/1342 |
| `ebpf` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.05 -> **0.05** | 584 B | $0.18 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.41 -> **0.41** | 562 B | $0.31 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.05 | — | not_run |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.06 | — | not_run |
| `ebpf` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.20 | — | not_run |
| `ebpf` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R7, best R7) | 7 | 0.25 -> **0.25** | 546 B | $0.17 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.05 -> **0.05** | 522 B | $0.10 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.40 -> **0.40** | 537 B | $0.13 | shown | NATIVE_PASS 7/7 |
| `ipv4_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.75 -> **0.75** | 4 B | $0.20 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (stack_budget_exceeded) | 7 | — | — | $0.49 | — | not_run |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.00 -> **1.00** | 2 B | $0.01 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.01 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.83 -> **0.83** | 2 B | $0.03 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.00 -> **1.00** | 2 B | $0.07 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.75 -> **0.75** | 4 B | $0.13 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.25 | — | not_run |
| `sha256_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.02 -> **1.02** | 256 B | $0.72 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 1.11 -> **1.11** | 256 B | $0.73 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.05 -> **1.05** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 4.83 -> **4.83** | 256 B | $0.02 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.06 -> **1.06** | 256 B | $0.05 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 4.81 -> **4.81** | 256 B | $0.13 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.02 -> **1.02** | 256 B | $0.13 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 4.84 -> **4.84** | 256 B | $0.21 | shown | NATIVE_PASS 264/264 |
| `uleb128_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.72 -> **1.72** | 9 B | $0.05 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.33 -> **1.33** | 9 B | $0.05 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.72 -> **1.72** | 9 B | $0.01 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.50 -> **0.50** | 16 B | $0.01 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.80 -> **2.80** | 5 B | $0.03 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.20 -> **2.20** | 5 B | $0.04 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.14 | — | not_run |
| `uleb128_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 2.00 -> **2.00** | 5 B | $0.12 | shown | NATIVE_PASS 792/792 |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.82 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 0.50 -> **0.50** | 4 B | $0.79 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 2.04 -> **2.04** | 4 B | $0.04 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 2.25 -> **2.25** | 4 B | $0.02 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 4.21 -> **4.21** | 4 B | $0.13 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.21 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.36 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.39 | — | not_run |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.36 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.83 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.03 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.05 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.13 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.22 | — | not_run |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.16 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.14 | shown | NATIVE_PASS (105 tests) |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 89 |
| `reg_alloc_no_free_reg` | 38 |
| `compile_or_parse_error` | 32 |
| `concrete_counterexample` | 16 |
| `arith_need_compare` | 13 |
| `other` | 12 |
| `prover_fast_fail` | 10 |
| `stack_budget_exceeded` | 9 |
| `unsupported_spec_or_hl` | 9 |
| `trace_refusal` | 6 |
| `output_token_limit` | 4 |
| `spec_need_open` | 4 |
| `word_vector_rule` | 4 |
| `contract_id_mismatch` | 1 |
