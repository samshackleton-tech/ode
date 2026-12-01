# Results: Pre-Registered Cold-Room Suite `hl-default-v22`

- **Pre-registration commit:** `ca2c6954bec3bc4876aea5809166d01a0ff10181`
- **Finished (UTC):** `2026-12-01T11:08:48Z`
- **Strict pass rate:** **34/48** finished cells
- **Independent second verifier (`ode-verify2`):** **34/34** passing cells dual-verified
- **Real-silicon native harness:** **34/34** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **34/48** finished cells
- **Total rounds / API spend:** 188 rounds, **$5.28** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.93 -> **1.93** | 256 B | $0.01 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.04 | — | not_run |
| `blake3_compress_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.94 -> **1.94** | 256 B | $0.14 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 3.33 -> **3.33** | 256 B | $0.17 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.94 -> **1.94** | 256 B | $0.19 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 1.61 -> **1.61** | 256 B | $0.31 | shown | NATIVE_PASS 121/121 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.33 -> **2.33** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.00 -> **2.00** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 3.00 -> **3.00** | 4 B | $0.04 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 3.00 -> **3.00** | 4 B | $0.08 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R6, best R6) | 6 | 2.33 -> **2.33** | 4 B | $0.14 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 2.75 -> **2.75** | 4 B | $0.10 | shown | NATIVE_PASS 333/333 |
| `der_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R7, best R7) | 7 | — | — | $0.06 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.02 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R7, best R7) | 7 | — | — | $0.13 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.20 | — | not_run |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.10 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.12 | shown | NATIVE_PASS 257/257 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.05 | — | not_run |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.05 | — | not_run |
| `ebpf` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.17 | — | not_run |
| `ebpf` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.17 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.05 -> **0.05** | 490 B | $0.08 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.40 -> **0.40** | 560 B | $0.11 | shown | NATIVE_PASS 7/7 |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.01 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.01 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.83 -> **0.83** | 2 B | $0.03 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.03 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R7, best R7) | 7 | — | — | $0.20 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 1.00 -> **1.00** | 4 B | $0.08 | shown | NATIVE_PASS 607/607 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.06 -> **1.06** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.04 | — | not_run |
| `sha256_4way` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.20 | — | not_run |
| `sha256_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 5.30 -> **5.30** | 256 B | $0.17 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.05 -> **1.05** | 256 B | $0.06 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 6.96 -> **6.96** | 256 B | $0.15 | shown | NATIVE_PASS 264/264 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 4.50 -> **4.50** | 4 B | $0.03 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.06 | — | not_run |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 4.62 -> **4.62** | 4 B | $0.10 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R7, best R7) | 7 | 0.45 -> **0.45** | 60 B | $0.20 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.29 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.31 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (other) | 7 | — | — | $0.04 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.06 | — | not_run |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.24 | — | not_run |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.15 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.16 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.14 | shown | NATIVE_PASS (105 tests) |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 51 |
| `reg_alloc_no_free_reg` | 25 |
| `compile_or_parse_error` | 24 |
| `arith_need_compare` | 16 |
| `stack_budget_exceeded` | 10 |
| `concrete_counterexample` | 8 |
| `other` | 5 |
| `output_token_limit` | 4 |
| `unsupported_spec_or_hl` | 4 |
| `spec_need_open` | 3 |
| `trace_refusal` | 3 |
| `word_vector_rule` | 1 |

## Before vs. After Comparison (`hl-default-v21` -> `hl-default-v22`)

The first table compares totals over the 48 cells that both runs have (the same task, model, target, and arm); each cell was run once in each run, so a difference in one cell may be chance. The second table sets each such cell of the two runs side by side.

| Metric (over the 48 shared cells) | `hl-default-v21` | `hl-default-v22` | Delta |
| --- | --- | --- | --- |
| Strict passes | 27/48 | 34/48 | +7 |
| Total rounds | 226 | 188 | -38 |
| Total API spend (USD) | $9.30 | $5.28 | $-4.02 |
| Failing rounds: `arith_need_compare` | 18 | 16 | -2 |
| Failing rounds: `arith_need_entail` | 50 | 51 | +1 |
| Failing rounds: `compile_or_parse_error` | 39 | 24 | -15 |
| Failing rounds: `concrete_counterexample` | 16 | 8 | -8 |
| Failing rounds: `other` | 25 | 5 | -20 |
| Failing rounds: `output_token_limit` | 0 | 4 | +4 |
| Failing rounds: `prover_fast_fail` | 3 | 0 | -3 |
| Failing rounds: `reg_alloc_no_free_reg` | 31 | 25 | -6 |
| Failing rounds: `spec_need_open` | 5 | 3 | -2 |
| Failing rounds: `stack_budget_exceeded` | 5 | 10 | +5 |
| Failing rounds: `trace_refusal` | 7 | 3 | -4 |
| Failing rounds: `unsupported_spec_or_hl` | 0 | 4 | +4 |
| Failing rounds: `word_vector_rule` | 0 | 1 | +1 |

| Task | Model | Target | Arm | `hl-default-v21` | `hl-default-v22` |
| --- | --- | --- | --- | --- | --- |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, $0.04) | FAIL ($0.04) |
| `blake3_compress_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, $0.09) | PASS (R4, $0.14) |
| `blake3_compress_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R3, $0.18) | PASS (R4, $0.17) |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, $0.47) | PASS (R1, $0.19) |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.92) | PASS (R3, $0.31) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | PASS (R1, $0.01) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, $0.01) | PASS (R1, $0.01) |
| `ct_base64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, $0.06) | PASS (R1, $0.04) |
| `ct_base64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R7, $0.13) | PASS (R3, $0.08) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.47) | PASS (R6, $0.14) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.43) | PASS (R4, $0.10) |
| `der_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R5, $0.03) | PASS (R7, $0.06) |
| `der_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.02) | PASS (R3, $0.02) |
| `der_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R5, $0.11) | PASS (R7, $0.13) |
| `der_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.14) | FAIL ($0.20) |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, $0.15) | PASS (R2, $0.10) |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, $0.17) | PASS (R2, $0.12) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.05) | FAIL ($0.05) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.05) | FAIL ($0.05) |
| `ebpf` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.15) | FAIL ($0.17) |
| `ebpf` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.16) | FAIL ($0.17) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.46) | PASS (R1, $0.08) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, $0.26) | PASS (R2, $0.11) |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.00) | PASS (R1, $0.01) |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `ipv4_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, $0.03) | PASS (R1, $0.03) |
| `ipv4_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R3, $0.06) | PASS (R1, $0.03) |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, $0.31) | PASS (R7, $0.20) |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, $0.20) | PASS (R3, $0.08) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, $0.03) | FAIL ($0.04) |
| `sha256_4way` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.19) | FAIL ($0.20) |
| `sha256_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.17) | PASS (R4, $0.17) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, $0.15) | PASS (R1, $0.06) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.70) | PASS (R1, $0.15) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.05) | PASS (R5, $0.03) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, $0.03) | FAIL ($0.06) |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R6, $0.15) | PASS (R3, $0.10) |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R6, $0.16) | PASS (R7, $0.20) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.48) | FAIL ($0.29) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.63) | FAIL ($0.31) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | FAIL ($0.04) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.06) | FAIL ($0.06) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.35) | FAIL ($0.24) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.14) | PASS (R5, $0.15) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, $0.22) | PASS (R3, $0.16) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.54) | PASS (R3, $0.14) |
