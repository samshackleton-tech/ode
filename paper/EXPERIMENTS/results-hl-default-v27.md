# Results: Pre-Registered Cold-Room Suite `hl-default-v27`

- **Pre-registration commit:** `24b53f180f68fd606ab8e07c8e8cd4bd2089d615`
- **Finished (UTC):** `2026-12-02T08:28:13Z`
- **Strict pass rate:** **67/88** finished cells
- **Independent second verifier (`ode-verify2`):** **67/67** passing cells dual-verified
- **Real-silicon native harness:** **67/67** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **67/88** finished cells
- **Total rounds / API spend:** 319 rounds, **$19.23** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `blake3_compress_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 2.09 -> **2.09** | 256 B | $0.75 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 1.66 -> **1.66** | 256 B | $0.82 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 2.04 -> **2.04** | 256 B | $0.02 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 4.41 -> **4.41** | 256 B | $0.05 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 2.01 -> **2.01** | 256 B | $0.12 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R7, best R7) | 7 | 2.45 -> **2.45** | 256 B | $0.64 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.93 -> **1.93** | 256 B | $0.23 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.86 | — | not_run |
| `ct_base32_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.15 -> **1.15** | 8 B | $0.24 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.81 -> **0.81** | 16 B | $0.65 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.42 -> **1.42** | 8 B | $0.01 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 1.31 -> **1.31** | 16 B | $0.02 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 2.02 -> **2.02** | 8 B | $0.09 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (unsupported_spec_or_hl) | 7 | — | — | $0.23 | — | not_run |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R6, best R6) | 6 | 1.12 -> **1.12** | 16 B | $0.31 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R7, best R7) | 7 | — | — | $0.37 | shown | NATIVE_PASS 370/370 |
| `ct_base64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.96 -> **1.96** | 4 B | $0.26 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 2.75 -> **2.75** | 4 B | $0.18 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.50 -> **1.50** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.75 -> **1.75** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.88 -> **1.88** | 4 B | $0.06 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.11 -> **0.11** | 116 B | $0.09 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.35 | — | not_run |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 0.88 -> **0.88** | 16 B | $0.27 | shown | NATIVE_PASS 333/333 |
| `der_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.31 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.15 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (stack_budget_exceeded) | 7 | — | — | $0.05 | — | not_run |
| `der_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.05 | — | not_run |
| `der_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.07 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R6, best R6) | 6 | — | — | $0.17 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.15 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.15 | shown | NATIVE_PASS 257/257 |
| `dns_qname_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.20 -> **0.20** | 33 B | $0.11 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.49 -> **0.49** | 41 B | $0.17 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.20 -> **0.20** | 33 B | $0.01 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (other) | 7 | — | — | $0.04 | — | not_run |
| `dns_qname_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.15 -> **0.15** | 49 B | $0.08 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.49 -> **0.49** | 41 B | $0.04 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 0.10 -> **0.10** | 65 B | $0.22 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.49 -> **0.49** | 41 B | $0.21 | shown | NATIVE_PASS 1342/1342 |
| `ebpf` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.05 -> **0.05** | 584 B | $0.17 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (api_error) | 3 | — | — | $0.71 | — | not_run |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.05 | — | not_run |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.40 -> **0.40** | 500 B | $0.04 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.19 | — | not_run |
| `ebpf` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.17 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (stack_budget_exceeded) | 7 | — | — | $0.46 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.41 -> **0.41** | 584 B | $0.22 | shown | NATIVE_PASS 7/7 |
| `ipv4_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.18 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 1.00 -> **1.00** | 4 B | $0.23 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.00 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.01 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.83 -> **0.83** | 2 B | $0.03 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.04 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.83 -> **0.83** | 2 B | $0.13 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.22 | shown | NATIVE_PASS 607/607 |
| `sha256_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.02 -> **1.02** | 256 B | $0.38 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (api_error) | 3 | — | — | $0.81 | — | not_run |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.08 -> **1.08** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 1.16 -> **1.16** | 256 B | $0.05 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 4.53 -> **4.53** | 256 B | $0.14 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.23 | — | not_run |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.02 -> **1.02** | 256 B | $0.20 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 1.11 -> **1.11** | 256 B | $0.91 | shown | NATIVE_PASS 264/264 |
| `uleb128_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.06 -> **2.06** | 8 B | $0.09 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.00 -> **2.00** | 5 B | $0.17 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 1.39 -> **1.39** | 9 B | $0.02 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.33 -> **1.33** | 9 B | $0.01 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.80 -> **2.80** | 5 B | $0.03 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.00 -> **2.00** | 1 B | $0.04 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 2.70 -> **2.70** | 5 B | $0.16 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.00 -> **2.00** | 5 B | $0.09 | shown | NATIVE_PASS 792/792 |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.54 -> **1.54** | 4 B | $0.50 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.83 | — | not_run |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 7.08 -> **7.08** | 4 B | $0.03 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 3.25 -> **3.25** | 4 B | $0.02 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (other) | 7 | — | — | $0.19 | — | not_run |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.22 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R7, best R7) | 7 | 1.79 -> **1.79** | 4 B | $0.52 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (other) | 7 | — | — | $0.63 | — | not_run |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.33 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.29 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.05 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.06 | — | not_run |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.18 | — | not_run |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.20 | — | not_run |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.19 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.20 | shown | NATIVE_PASS (105 tests) |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 82 |
| `compile_or_parse_error` | 40 |
| `reg_alloc_no_free_reg` | 35 |
| `concrete_counterexample` | 21 |
| `other` | 17 |
| `stack_budget_exceeded` | 17 |
| `arith_need_compare` | 15 |
| `prover_fast_fail` | 5 |
| `spec_need_open` | 5 |
| `output_token_limit` | 4 |
| `trace_refusal` | 4 |
| `unsupported_spec_or_hl` | 4 |
| `api_error` | 2 |
| `word_vector_rule` | 1 |

## Before vs. After Comparison (`hl-default-v26` -> `hl-default-v27`)

The first table compares totals over the 88 cells that both runs have (the same task, model, target, and arm); each cell was run once in each run, so a difference in one cell may be chance. The second table sets each such cell of the two runs side by side.

| Metric (over the 88 shared cells) | `hl-default-v26` | `hl-default-v27` | Delta |
| --- | --- | --- | --- |
| Strict passes | 69/88 | 67/88 | -2 |
| Total rounds | 316 | 319 | +3 |
| Total API spend (USD) | $18.51 | $19.23 | $+0.72 |
| Failing rounds: `api_error` | 0 | 2 | +2 |
| Failing rounds: `arith_need_compare` | 13 | 15 | +2 |
| Failing rounds: `arith_need_entail` | 89 | 82 | -7 |
| Failing rounds: `compile_or_parse_error` | 32 | 40 | +8 |
| Failing rounds: `concrete_counterexample` | 16 | 21 | +5 |
| Failing rounds: `contract_id_mismatch` | 1 | 0 | -1 |
| Failing rounds: `other` | 12 | 17 | +5 |
| Failing rounds: `output_token_limit` | 4 | 4 | +0 |
| Failing rounds: `prover_fast_fail` | 10 | 5 | -5 |
| Failing rounds: `reg_alloc_no_free_reg` | 38 | 35 | -3 |
| Failing rounds: `spec_need_open` | 4 | 5 | +1 |
| Failing rounds: `stack_budget_exceeded` | 9 | 17 | +8 |
| Failing rounds: `trace_refusal` | 6 | 4 | -2 |
| Failing rounds: `unsupported_spec_or_hl` | 9 | 4 | -5 |
| Failing rounds: `word_vector_rule` | 4 | 1 | -3 |

| Task | Model | Target | Arm | `hl-default-v26` | `hl-default-v27` |
| --- | --- | --- | --- | --- | --- |
| `blake3_compress_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R3, $0.76) | PASS (R5, $0.75) |
| `blake3_compress_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, $0.58) | PASS (R3, $0.82) |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R2, $0.02) |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, $0.03) | PASS (R5, $0.05) |
| `blake3_compress_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, $0.10) | PASS (R3, $0.12) |
| `blake3_compress_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.34) | PASS (R7, $0.64) |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.81) | PASS (R2, $0.23) |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R6, $0.69) | FAIL ($0.86) |
| `ct_base32_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, $0.23) | PASS (R2, $0.24) |
| `ct_base32_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R3, $0.65) | PASS (R3, $0.65) |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R5, $0.03) | PASS (R3, $0.02) |
| `ct_base32_decode` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.17) | PASS (R4, $0.09) |
| `ct_base32_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.16) | FAIL ($0.23) |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.21) | PASS (R6, $0.31) |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.25) | PASS (R7, $0.37) |
| `ct_base64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, $0.21) | PASS (R1, $0.26) |
| `ct_base64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, $0.18) | PASS (R2, $0.18) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R2, $0.01) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `ct_base64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, $0.06) | PASS (R3, $0.06) |
| `ct_base64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R3, $0.05) | PASS (R2, $0.09) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, $0.09) | FAIL ($0.35) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.23) | PASS (R5, $0.27) |
| `der_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R6, $0.83) | PASS (R2, $0.31) |
| `der_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL ($1.29) | PASS (R1, $0.15) |
| `der_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, $0.01) | FAIL ($0.05) |
| `der_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.02) | FAIL ($0.05) |
| `der_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, $0.09) | PASS (R2, $0.07) |
| `der_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R6, $0.20) | PASS (R6, $0.17) |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, $0.06) | PASS (R1, $0.15) |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, $0.12) | PASS (R1, $0.15) |
| `dns_qname_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, $0.10) | PASS (R1, $0.11) |
| `dns_qname_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, $0.16) | PASS (R2, $0.17) |
| `dns_qname_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, $0.02) | PASS (R3, $0.01) |
| `dns_qname_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.03) | FAIL ($0.04) |
| `dns_qname_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, $0.02) | PASS (R3, $0.08) |
| `dns_qname_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R3, $0.07) | PASS (R1, $0.04) |
| `dns_qname_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, $0.09) | PASS (R5, $0.22) |
| `dns_qname_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, $0.07) | PASS (R4, $0.21) |
| `ebpf` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, $0.18) | PASS (R1, $0.17) |
| `ebpf` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, $0.31) | FAIL ($0.71) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.05) | FAIL ($0.05) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.06) | PASS (R4, $0.04) |
| `ebpf` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.20) | FAIL ($0.19) |
| `ebpf` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R7, $0.17) | FAIL ($0.17) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, $0.10) | FAIL ($0.46) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, $0.13) | PASS (R2, $0.22) |
| `ipv4_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, $0.20) | PASS (R1, $0.18) |
| `ipv4_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL ($0.49) | PASS (R3, $0.23) |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, $0.01) | PASS (R1, $0.00) |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `ipv4_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, $0.03) | PASS (R1, $0.03) |
| `ipv4_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R2, $0.07) | PASS (R1, $0.04) |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, $0.13) | PASS (R2, $0.13) |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.25) | PASS (R4, $0.22) |
| `sha256_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R4, $0.72) | PASS (R2, $0.38) |
| `sha256_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R4, $0.73) | FAIL ($0.81) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.02) | PASS (R5, $0.05) |
| `sha256_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, $0.05) | PASS (R4, $0.14) |
| `sha256_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R3, $0.13) | FAIL ($0.23) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, $0.13) | PASS (R2, $0.20) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, $0.21) | PASS (R3, $0.91) |
| `uleb128_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, $0.05) | PASS (R1, $0.09) |
| `uleb128_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, $0.05) | PASS (R1, $0.17) |
| `uleb128_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, $0.01) | PASS (R5, $0.02) |
| `uleb128_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.01) | PASS (R2, $0.01) |
| `uleb128_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, $0.03) | PASS (R1, $0.03) |
| `uleb128_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R1, $0.04) | PASS (R1, $0.04) |
| `uleb128_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.14) | PASS (R4, $0.16) |
| `uleb128_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, $0.12) | PASS (R1, $0.09) |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R5, $0.82) | PASS (R4, $0.50) |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R5, $0.79) | FAIL ($0.83) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R5, $0.04) | PASS (R4, $0.03) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.02) | PASS (R3, $0.02) |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R4, $0.13) | FAIL ($0.19) |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.21) | FAIL ($0.22) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.36) | PASS (R7, $0.52) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.39) | FAIL ($0.63) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, $0.36) | PASS (R1, $0.33) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R5, $0.83) | PASS (R2, $0.29) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, $0.03) | FAIL ($0.05) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R5, $0.05) | FAIL ($0.06) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R5, $0.13) | FAIL ($0.18) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.22) | FAIL ($0.20) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, $0.16) | PASS (R2, $0.19) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, $0.14) | PASS (R2, $0.20) |
