# Results: Pre-Registered Cold-Room Suite `hl-default-v27-r2`

- **Pre-registration commit:** `4f0327b6fdbd3768441312271d9a3d8d6a32f4b3`
- **Finished (UTC):** `2026-12-02T08:22:51Z`
- **Strict pass rate:** **67/88** finished cells
- **Independent second verifier (`ode-verify2`):** **67/67** passing cells dual-verified
- **Real-silicon native harness:** **67/67** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **67/88** finished cells
- **Total rounds / API spend:** 331 rounds, **$20.91** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `blake3_compress_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.93 -> **1.93** | 256 B | $0.35 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 1.73 -> **1.73** | 256 B | $0.87 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R6, best R6) | 6 | 1.92 -> **1.92** | 256 B | $0.06 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (word_vector_rule) | 7 | — | — | $0.08 | — | not_run |
| `blake3_compress_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.98 -> **1.98** | 256 B | $0.11 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 4.97 -> **4.97** | 256 B | $0.08 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $1.04 | — | not_run |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $1.05 | — | not_run |
| `ct_base32_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 1.85 -> **1.85** | 8 B | $0.68 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 1.62 -> **1.62** | 8 B | $0.43 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.87 -> **0.87** | 20 B | $0.02 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 0.16 -> **0.16** | 104 B | $0.03 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.77 -> **1.77** | 8 B | $0.10 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.17 | — | not_run |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R7, best R7) | 7 | 1.21 -> **1.21** | 16 B | $0.29 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R7, best R7) | 7 | 1.31 -> **1.31** | 16 B | $0.37 | shown | NATIVE_PASS 370/370 |
| `ct_base64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.33 -> **2.33** | 4 B | $0.12 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 3.00 -> **3.00** | 4 B | $0.64 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.58 -> **2.58** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.00 -> **2.00** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.67 -> **2.67** | 4 B | $0.04 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 0.13 -> **0.13** | 108 B | $0.10 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R6, best R6) | 6 | 2.21 -> **2.21** | 4 B | $0.27 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 3.00 -> **3.00** | 4 B | $0.18 | shown | NATIVE_PASS 333/333 |
| `der_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.15 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.76 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.06 | — | not_run |
| `der_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.03 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.08 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.12 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.17 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.66 | — | not_run |
| `dns_qname_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.20 -> **0.20** | 33 B | $0.12 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.26 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.17 -> **0.17** | 41 B | $0.02 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.48 -> **0.48** | 33 B | $0.02 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.13 | — | not_run |
| `dns_qname_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.49 -> **0.49** | 41 B | $0.05 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.21 -> **0.21** | 33 B | $0.09 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.48 -> **0.48** | 33 B | $0.12 | shown | NATIVE_PASS 1342/1342 |
| `ebpf` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.05 -> **0.05** | 586 B | $0.23 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R6, best R6) | 6 | 0.38 -> **0.38** | 602 B | $0.68 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.05 -> **0.05** | 520 B | $0.02 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.39 -> **0.39** | 507 B | $0.03 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.21 | — | not_run |
| `ebpf` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.17 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.05 -> **0.05** | 584 B | $0.15 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R6, best R6) | 6 | 0.35 -> **0.35** | 793 B | $0.45 | shown | NATIVE_PASS 7/7 |
| `ipv4_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.38 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.16 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.92 -> **0.92** | 2 B | $0.00 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.00 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.83 -> **0.83** | 2 B | $0.03 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.04 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.73 -> **0.73** | 8 B | $0.33 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.19 | shown | NATIVE_PASS 607/607 |
| `sha256_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.02 -> **1.02** | 256 B | $0.38 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (api_error) | 6 | — | — | $0.78 | — | not_run |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.05 -> **1.05** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 4.31 -> **4.31** | 256 B | $0.03 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (other) | 7 | — | — | $0.27 | — | not_run |
| `sha256_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (word_vector_rule) | 7 | — | — | $0.27 | — | not_run |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.15 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.68 | — | not_run |
| `uleb128_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 3.10 -> **3.10** | 5 B | $0.06 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.60 -> **1.60** | 5 B | $0.14 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.22 -> **0.22** | 16 B | $0.01 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.22 -> **1.22** | 9 B | $0.01 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.80 -> **2.80** | 5 B | $0.02 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.20 -> **2.20** | 5 B | $0.03 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 3.10 -> **3.10** | 5 B | $0.10 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.33 -> **1.33** | 9 B | $0.12 | shown | NATIVE_PASS 792/792 |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (api_error) | 4 | — | — | $0.72 | — | not_run |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (api_error) | 4 | — | — | $0.77 | — | not_run |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 6.08 -> **6.08** | 4 B | $0.03 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.05 | — | not_run |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R6, best R6) | 6 | 1.79 -> **1.79** | 4 B | $0.18 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.22 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.54 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.60 | — | not_run |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.26 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.66 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (other) | 7 | — | — | $0.04 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.04 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.14 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.22 | — | not_run |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.19 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.17 | shown | NATIVE_PASS (105 tests) |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 85 |
| `reg_alloc_no_free_reg` | 44 |
| `compile_or_parse_error` | 42 |
| `arith_need_compare` | 24 |
| `concrete_counterexample` | 21 |
| `other` | 20 |
| `stack_budget_exceeded` | 7 |
| `output_token_limit` | 5 |
| `api_error` | 3 |
| `prover_fast_fail` | 3 |
| `word_vector_rule` | 3 |
| `contract_id_mismatch` | 2 |
| `trace_refusal` | 2 |
| `unsupported_spec_or_hl` | 2 |
| `spec_need_open` | 1 |

## Before vs. After Comparison (`hl-default-v26-r2` -> `hl-default-v27-r2`)

The first table compares totals over the 88 cells that both runs have (the same task, model, target, and arm); each cell was run once in each run, so a difference in one cell may be chance. The second table sets each such cell of the two runs side by side.

| Metric (over the 88 shared cells) | `hl-default-v26-r2` | `hl-default-v27-r2` | Delta |
| --- | --- | --- | --- |
| Strict passes | 63/88 | 67/88 | +4 |
| Total rounds | 318 | 331 | +13 |
| Total API spend (USD) | $17.09 | $20.91 | $+3.82 |
| Failing rounds: `api_error` | 0 | 3 | +3 |
| Failing rounds: `arith_need_compare` | 16 | 24 | +8 |
| Failing rounds: `arith_need_entail` | 96 | 85 | -11 |
| Failing rounds: `compile_or_parse_error` | 56 | 42 | -14 |
| Failing rounds: `concrete_counterexample` | 11 | 21 | +10 |
| Failing rounds: `contract_id_mismatch` | 0 | 2 | +2 |
| Failing rounds: `other` | 8 | 20 | +12 |
| Failing rounds: `output_token_limit` | 4 | 5 | +1 |
| Failing rounds: `prover_fast_fail` | 2 | 3 | +1 |
| Failing rounds: `reg_alloc_no_free_reg` | 39 | 44 | +5 |
| Failing rounds: `spec_need_open` | 1 | 1 | +0 |
| Failing rounds: `stack_budget_exceeded` | 11 | 7 | -4 |
| Failing rounds: `trace_refusal` | 8 | 2 | -6 |
| Failing rounds: `unsupported_spec_or_hl` | 3 | 2 | -1 |
| Failing rounds: `word_vector_rule` | 0 | 3 | +3 |

| Task | Model | Target | Arm | `hl-default-v26-r2` | `hl-default-v27-r2` |
| --- | --- | --- | --- | --- | --- |
| `blake3_compress_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, $0.39) | PASS (R1, $0.35) |
| `blake3_compress_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, $0.72) | PASS (R3, $0.87) |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, $0.02) | PASS (R6, $0.06) |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.03) | FAIL ($0.08) |
| `blake3_compress_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, $0.07) | PASS (R3, $0.11) |
| `blake3_compress_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.20) | PASS (R1, $0.08) |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, $0.09) | FAIL ($1.04) |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.76) | FAIL ($1.05) |
| `ct_base32_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R4, $0.38) | PASS (R5, $0.68) |
| `ct_base32_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R5, $0.54) | PASS (R3, $0.43) |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R3, $0.02) |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.01) | PASS (R5, $0.03) |
| `ct_base32_decode` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.14) | PASS (R4, $0.10) |
| `ct_base32_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.16) | FAIL ($0.17) |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.18) | PASS (R7, $0.29) |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.14) | PASS (R7, $0.37) |
| `ct_base64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, $0.28) | PASS (R1, $0.12) |
| `ct_base64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, $0.39) | PASS (R3, $0.64) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `ct_base64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.12) | PASS (R1, $0.04) |
| `ct_base64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.15) | PASS (R5, $0.10) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.31) | PASS (R6, $0.27) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.33) | PASS (R3, $0.18) |
| `der_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, $0.48) | PASS (R1, $0.15) |
| `der_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R4, $0.46) | PASS (R4, $0.76) |
| `der_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, $0.03) | FAIL ($0.06) |
| `der_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.06) | PASS (R4, $0.03) |
| `der_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, $0.05) | PASS (R3, $0.08) |
| `der_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R3, $0.08) | PASS (R4, $0.12) |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, $0.08) | PASS (R2, $0.17) |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, $0.11) | FAIL ($0.66) |
| `dns_qname_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, $0.10) | PASS (R3, $0.12) |
| `dns_qname_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, $0.24) | PASS (R4, $0.26) |
| `dns_qname_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R6, $0.03) | PASS (R4, $0.02) |
| `dns_qname_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, $0.02) | PASS (R4, $0.02) |
| `dns_qname_valid` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.14) | FAIL ($0.13) |
| `dns_qname_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R2, $0.05) | PASS (R2, $0.05) |
| `dns_qname_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.16) | PASS (R2, $0.09) |
| `dns_qname_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, $0.08) | PASS (R4, $0.12) |
| `ebpf` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R3, $0.51) | PASS (R1, $0.23) |
| `ebpf` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, $0.39) | PASS (R6, $0.68) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, $0.02) | PASS (R2, $0.02) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.06) | PASS (R3, $0.03) |
| `ebpf` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R4, $0.10) | FAIL ($0.21) |
| `ebpf` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.17) | FAIL ($0.17) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.34) | PASS (R1, $0.15) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, $0.14) | PASS (R6, $0.45) |
| `ipv4_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, $0.17) | PASS (R2, $0.38) |
| `ipv4_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R4, $0.34) | PASS (R1, $0.16) |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.00) | PASS (R1, $0.00) |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.00) | PASS (R1, $0.00) |
| `ipv4_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, $0.03) | PASS (R1, $0.03) |
| `ipv4_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R3, $0.07) | PASS (R1, $0.04) |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, $0.09) | PASS (R4, $0.33) |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, $0.10) | PASS (R2, $0.19) |
| `sha256_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, $0.33) | PASS (R3, $0.38) |
| `sha256_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R6, $1.12) | FAIL ($0.78) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.02) | PASS (R2, $0.03) |
| `sha256_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, $0.05) | FAIL ($0.27) |
| `sha256_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.22) | FAIL ($0.27) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, $0.08) | PASS (R1, $0.15) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, $0.15) | FAIL ($0.68) |
| `uleb128_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, $0.18) | PASS (R1, $0.06) |
| `uleb128_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, $0.24) | PASS (R1, $0.14) |
| `uleb128_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | PASS (R2, $0.01) |
| `uleb128_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.04) | PASS (R2, $0.01) |
| `uleb128_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, $0.03) | PASS (R1, $0.02) |
| `uleb128_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R1, $0.04) | PASS (R1, $0.03) |
| `uleb128_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, $0.07) | PASS (R2, $0.10) |
| `uleb128_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, $0.12) | PASS (R2, $0.12) |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R4, $0.60) | FAIL ($0.72) |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL ($1.17) | FAIL ($0.77) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, $0.02) | PASS (R4, $0.03) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.02) | FAIL ($0.05) |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.26) | PASS (R6, $0.18) |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.23) | FAIL ($0.22) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, $0.34) | FAIL ($0.54) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, $0.26) | FAIL ($0.60) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, $0.16) | PASS (R3, $0.26) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R3, $0.36) | PASS (R4, $0.66) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R7, $0.04) | FAIL ($0.04) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.06) | PASS (R4, $0.04) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.18) | PASS (R4, $0.14) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.23) | FAIL ($0.22) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, $0.12) | PASS (R2, $0.19) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, $0.13) | PASS (R3, $0.17) |
