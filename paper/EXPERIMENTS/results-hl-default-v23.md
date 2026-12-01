# Results: Pre-Registered Cold-Room Suite `hl-default-v23`

- **Pre-registration commit:** `6e6699676249f45594f3cbe2f12234f8b3991106`
- **Finished (UTC):** `2026-12-01T13:31:15Z`
- **Strict pass rate:** **31/48** finished cells
- **Independent second verifier (`ode-verify2`):** **31/31** passing cells dual-verified
- **Real-silicon native harness:** **31/31** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **31/48** finished cells
- **Total rounds / API spend:** 208 rounds, **$6.32** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.93 -> **1.93** | 256 B | $0.02 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 0.04 -> **0.04** | 256 B | $0.06 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.99 -> **1.99** | 256 B | $0.10 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 2.53 -> **2.53** | 256 B | $0.32 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.93 -> **1.93** | 256 B | $0.13 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.68 | — | not_run |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 2.33 -> **2.33** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 3.00 -> **3.00** | 4 B | $0.02 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 2.75 -> **2.75** | 4 B | $0.09 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (stack_budget_exceeded) | 7 | — | — | $0.16 | — | not_run |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 2.38 -> **2.38** | 4 B | $0.11 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.19 | — | not_run |
| `der_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.01 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.03 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.13 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.09 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.09 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.28 | — | not_run |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.05 | — | not_run |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.05 | — | not_run |
| `ebpf` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.17 | — | not_run |
| `ebpf` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.20 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.04 -> **0.04** | 656 B | $0.08 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.42 -> **0.42** | 483 B | $0.13 | shown | NATIVE_PASS 7/7 |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.00 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.00 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.83 -> **0.83** | 2 B | $0.03 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.00 -> **1.00** | 2 B | $0.08 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.16 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 4 B | $0.06 | shown | NATIVE_PASS 607/607 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.05 -> **1.05** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 4.34 -> **4.34** | 256 B | $0.05 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.31 | — | not_run |
| `sha256_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 6.14 -> **6.14** | 256 B | $0.17 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.07 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 4.86 -> **4.86** | 256 B | $0.10 | shown | NATIVE_PASS 264/264 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.06 | — | not_run |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.06 | — | not_run |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.22 | — | not_run |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.26 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 5.12 -> **5.12** | 4 B | $0.22 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.29 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.04 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.07 | — | not_run |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R7, best R7) | 7 | — | — | $0.22 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R6, best R6) | 6 | — | — | $0.18 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.12 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.34 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 49 |
| `reg_alloc_no_free_reg` | 33 |
| `compile_or_parse_error` | 31 |
| `arith_need_compare` | 24 |
| `concrete_counterexample` | 17 |
| `stack_budget_exceeded` | 7 |
| `spec_need_open` | 6 |
| `other` | 4 |
| `trace_refusal` | 2 |
| `unsupported_spec_or_hl` | 2 |
| `output_token_limit` | 1 |
| `output_token_limit_partial` | 1 |

## Before vs. After Comparison (`hl-default-v22` -> `hl-default-v23`)

The first table compares totals over the 48 cells that both runs have (the same task, model, target, and arm); each cell was run once in each run, so a difference in one cell may be chance. The second table sets each such cell of the two runs side by side.

| Metric (over the 48 shared cells) | `hl-default-v22` | `hl-default-v23` | Delta |
| --- | --- | --- | --- |
| Strict passes | 34/48 | 31/48 | -3 |
| Total rounds | 188 | 208 | +20 |
| Total API spend (USD) | $5.28 | $6.32 | $+1.04 |
| Failing rounds: `arith_need_compare` | 16 | 24 | +8 |
| Failing rounds: `arith_need_entail` | 51 | 49 | -2 |
| Failing rounds: `compile_or_parse_error` | 24 | 31 | +7 |
| Failing rounds: `concrete_counterexample` | 8 | 17 | +9 |
| Failing rounds: `other` | 5 | 4 | -1 |
| Failing rounds: `output_token_limit` | 4 | 1 | -3 |
| Failing rounds: `output_token_limit_partial` | 0 | 1 | +1 |
| Failing rounds: `reg_alloc_no_free_reg` | 25 | 33 | +8 |
| Failing rounds: `spec_need_open` | 3 | 6 | +3 |
| Failing rounds: `stack_budget_exceeded` | 10 | 7 | -3 |
| Failing rounds: `trace_refusal` | 3 | 2 | -1 |
| Failing rounds: `unsupported_spec_or_hl` | 4 | 2 | -2 |
| Failing rounds: `word_vector_rule` | 1 | 0 | -1 |

| Task | Model | Target | Arm | `hl-default-v22` | `hl-default-v23` |
| --- | --- | --- | --- | --- | --- |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R2, $0.02) |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.04) | PASS (R5, $0.06) |
| `blake3_compress_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R4, $0.14) | PASS (R3, $0.10) |
| `blake3_compress_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R4, $0.17) | PASS (R4, $0.32) |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, $0.19) | PASS (R2, $0.13) |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, $0.31) | FAIL ($0.68) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R2, $0.01) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.01) | PASS (R3, $0.02) |
| `ct_base64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, $0.04) | PASS (R3, $0.09) |
| `ct_base64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R3, $0.08) | FAIL ($0.16) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R6, $0.14) | PASS (R5, $0.11) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, $0.10) | FAIL ($0.19) |
| `der_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R7, $0.06) | PASS (R2, $0.01) |
| `der_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, $0.02) | PASS (R4, $0.03) |
| `der_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R7, $0.13) | PASS (R5, $0.13) |
| `der_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.20) | PASS (R3, $0.09) |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, $0.10) | PASS (R2, $0.09) |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, $0.12) | FAIL ($0.28) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.05) | FAIL ($0.05) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.05) | FAIL ($0.05) |
| `ebpf` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.17) | FAIL ($0.17) |
| `ebpf` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.17) | FAIL ($0.20) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, $0.08) | PASS (R1, $0.08) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, $0.11) | PASS (R2, $0.13) |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.00) |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.00) |
| `ipv4_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, $0.03) | PASS (R1, $0.03) |
| `ipv4_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R1, $0.03) | PASS (R2, $0.08) |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R7, $0.20) | PASS (R3, $0.16) |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, $0.08) | PASS (R1, $0.06) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.04) | PASS (R5, $0.05) |
| `sha256_4way` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.20) | FAIL ($0.31) |
| `sha256_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R4, $0.17) | PASS (R3, $0.17) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, $0.06) | PASS (R1, $0.07) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, $0.15) | PASS (R2, $0.10) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R5, $0.03) | FAIL ($0.06) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.06) | FAIL ($0.06) |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, $0.10) | FAIL ($0.22) |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R7, $0.20) | FAIL ($0.26) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.29) | PASS (R4, $0.22) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.31) | FAIL ($0.29) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.04) | FAIL ($0.04) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.06) | FAIL ($0.07) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.24) | PASS (R7, $0.22) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R5, $0.15) | PASS (R6, $0.18) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R3, $0.16) | PASS (R3, $0.12) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, $0.14) | FAIL ($0.34) |
