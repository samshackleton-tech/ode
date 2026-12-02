# Results: Pre-Registered Cold-Room Suite `hl-default-v25`

- **Pre-registration commit:** `2b69a22e16b763c3ef829b39d1daa1b2e694860d`
- **Finished (UTC):** `2026-12-02T03:13:54Z`
- **Strict pass rate:** **63/88** finished cells
- **Independent second verifier (`ode-verify2`):** **62/63** passing cells dual-verified
- **Real-silicon native harness:** **63/63** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **62/88** finished cells
- **Total rounds / API spend:** 306 rounds, **$22.17** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `blake3_compress_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.92 -> **1.92** | 256 B | $0.35 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.79 -> **1.79** | 256 B | $0.73 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.96 -> **1.96** | 256 B | $0.01 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 4.41 -> **4.41** | 256 B | $0.02 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 2.02 -> **2.02** | 256 B | $0.12 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.36 | — | not_run |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.93 -> **1.93** | 256 B | $0.20 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.96 | — | not_run |
| `ct_base32_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.75 | — | not_run |
| `ct_base32_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $1.19 | — | not_run |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.42 -> **1.42** | 8 B | $0.01 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.67 -> **0.67** | 24 B | $0.02 | refused | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.14 | — | not_run |
| `ct_base32_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.18 | — | not_run |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.33 | — | not_run |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.31 | — | not_run |
| `ct_base64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.04 -> **2.04** | 4 B | $0.22 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.75 -> **2.75** | 4 B | $0.20 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.33 -> **2.33** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 2.00 -> **2.00** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 3.00 -> **3.00** | 4 B | $0.05 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.46 -> **0.46** | 28 B | $0.05 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.52 | — | not_run |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.34 | — | not_run |
| `der_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.33 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $1.56 | — | not_run |
| `der_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.01 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.02 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.06 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.12 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.08 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.36 | shown | NATIVE_PASS 257/257 |
| `dns_qname_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.10 -> **0.10** | 65 B | $0.16 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.50 -> **0.50** | 201 B | $0.39 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.03 | — | not_run |
| `dns_qname_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.50 -> **0.50** | 161 B | $0.01 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.15 -> **0.15** | 57 B | $0.04 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.50 -> **0.50** | 201 B | $0.07 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.20 -> **0.20** | 33 B | $0.17 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.49 -> **0.49** | 97 B | $0.21 | shown | NATIVE_PASS 1342/1342 |
| `ebpf` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.05 -> **0.05** | 586 B | $0.42 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.43 -> **0.43** | 467 B | $0.28 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.05 | — | not_run |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.40 -> **0.40** | 504 B | $0.04 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.19 | — | not_run |
| `ebpf` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.22 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.05 -> **0.05** | 586 B | $0.20 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.46 | — | not_run |
| `ipv4_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.54 -> **0.54** | 4 B | $0.16 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.22 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.01 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.01 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.83 -> **0.83** | 2 B | $0.03 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.06 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.83 -> **0.83** | 8 B | $0.13 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.07 | shown | NATIVE_PASS 607/607 |
| `sha256_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.02 -> **1.02** | 256 B | $0.45 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.80 | — | not_run |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.05 -> **1.05** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 4.32 -> **4.32** | 256 B | $0.02 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.05 -> **1.05** | 256 B | $0.09 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.21 | — | not_run |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.11 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $1.77 | — | not_run |
| `uleb128_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.80 -> **2.80** | 5 B | $0.05 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.20 -> **2.20** | 5 B | $0.08 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.72 -> **1.72** | 9 B | $0.02 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.33 -> **1.33** | 9 B | $0.01 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.80 -> **2.80** | 5 B | $0.03 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.20 -> **2.20** | 5 B | $0.03 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.70 -> **2.70** | 5 B | $0.08 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 2.20 -> **2.20** | 5 B | $0.16 | shown | NATIVE_PASS 792/792 |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.79 -> **1.79** | 4 B | $0.63 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.91 | — | not_run |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.89 -> **1.89** | 12 B | $0.02 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.18 -> **0.18** | 72 B | $0.03 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R6, best R6) | 6 | 1.83 -> **1.83** | 4 B | $0.17 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.24 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 2.00 -> **2.00** | 4 B | $0.40 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R7, best R7) | 7 | 2.50 -> **2.50** | 4 B | $0.58 | shown | NATIVE_PASS 1426/1426 |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.44 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.86 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.05 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.07 | — | not_run |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.25 | — | not_run |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.10 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.15 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.14 | shown | NATIVE_PASS (105 tests) |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 84 |
| `compile_or_parse_error` | 47 |
| `reg_alloc_no_free_reg` | 46 |
| `arith_need_compare` | 19 |
| `concrete_counterexample` | 18 |
| `output_token_limit` | 7 |
| `other` | 6 |
| `stack_budget_exceeded` | 6 |
| `trace_refusal` | 3 |
| `unsupported_spec_or_hl` | 3 |
| `word_vector_rule` | 2 |
| `prover_fast_fail` | 1 |
| `spec_need_open` | 1 |
