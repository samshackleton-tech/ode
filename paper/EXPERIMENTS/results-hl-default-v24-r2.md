# Results: Pre-Registered Cold-Room Suite `hl-default-v24-r2`

- **Pre-registration commit:** `306000d98c931b514748abe4fe65e66a8771ff7d`
- **Finished (UTC):** `2026-12-01T22:04:00Z`
- **Strict pass rate:** **49/72** finished cells
- **Independent second verifier (`ode-verify2`):** **49/49** passing cells dual-verified
- **Real-silicon native harness:** **49/49** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **49/72** finished cells
- **Total rounds / API spend:** 243 rounds, **$12.39** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `blake3_compress_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `blake3_compress_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.93 -> **1.93** | 256 B | $0.01 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 4.43 -> **4.43** | 256 B | $0.02 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R6, best R6) | 6 | 2.05 -> **2.05** | 256 B | $0.18 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (stack_budget_exceeded) | 7 | — | — | $0.58 | — | not_run |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.93 -> **1.93** | 256 B | $0.29 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.82 | — | not_run |
| `ct_base64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `ct_base64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 2.75 -> **2.75** | 4 B | $0.28 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 2.50 -> **2.50** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.00 -> **2.00** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 2.33 -> **2.33** | 4 B | $0.07 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R7, best R7) | 7 | 0.14 -> **0.14** | 140 B | $0.12 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 2.33 -> **2.33** | 4 B | $0.40 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 2.75 -> **2.75** | 4 B | $0.26 | shown | NATIVE_PASS 333/333 |
| `der_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `der_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `der_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.01 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.04 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.09 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R6, best R6) | 6 | — | — | $0.13 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.09 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.13 | shown | NATIVE_PASS 257/257 |
| `dns_qname_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.17 -> **0.17** | 41 B | $0.21 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.22 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.17 -> **0.17** | 41 B | $0.01 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R6, best R6) | 6 | 0.50 -> **0.50** | 161 B | $0.03 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.17 -> **0.17** | 41 B | $0.03 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.50 -> **0.50** | 201 B | $0.05 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.17 -> **0.17** | 41 B | $0.20 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 0.50 -> **0.50** | 161 B | $0.26 | shown | NATIVE_PASS 1342/1342 |
| `ebpf` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `ebpf` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.23 | — | not_run |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.05 | — | not_run |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.06 | — | not_run |
| `ebpf` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.17 | — | not_run |
| `ebpf` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.36 -> **0.36** | 188 B | $0.12 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.05 -> **0.05** | 458 B | $0.15 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.40 -> **0.40** | 600 B | $0.15 | shown | NATIVE_PASS 7/7 |
| `ipv4_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.21 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.00 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.01 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.00 -> **1.00** | 2 B | $0.05 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.00 -> **1.00** | 2 B | $0.03 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.16 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.36 | shown | NATIVE_PASS 607/607 |
| `sha256_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `sha256_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.06 -> **1.06** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 4.61 -> **4.61** | 256 B | $0.02 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.06 -> **1.06** | 256 B | $0.22 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 5.20 -> **5.20** | 256 B | $0.22 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.02 -> **1.02** | 256 B | $0.19 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.00 -> **1.00** | 256 B | $0.41 | shown | NATIVE_PASS 264/264 |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.23 | — | not_run |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 2.04 -> **2.04** | 4 B | $0.03 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 2.75 -> **2.75** | 4 B | $0.02 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.79 -> **1.79** | 4 B | $0.11 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (other) | 7 | — | — | $0.21 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.52 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.47 | — | not_run |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.23 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.02 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.03 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R6, best R6) | 6 | — | — | $0.15 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (stack_budget_exceeded) | 7 | — | — | $0.26 | — | not_run |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.12 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.20 | shown | NATIVE_PASS (105 tests) |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 40 |
| `compile_or_parse_error` | 39 |
| `output_token_limit` | 33 |
| `reg_alloc_no_free_reg` | 24 |
| `arith_need_compare` | 21 |
| `concrete_counterexample` | 12 |
| `stack_budget_exceeded` | 7 |
| `other` | 5 |
| `unsupported_spec_or_hl` | 5 |
| `trace_refusal` | 4 |
| `spec_need_open` | 2 |
| `prover_fast_fail` | 1 |
| `word_vector_rule` | 1 |
