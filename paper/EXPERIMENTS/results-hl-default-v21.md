# Results: Pre-Registered Cold-Room Suite `hl-default-v21`

- **Pre-registration commit:** `d2099e1299c3d36adae4dc99f22cec6af218736c`
- **Finished (UTC):** `2026-11-30T09:42:33Z`
- **Strict pass rate:** **27/48** finished cells
- **Independent second verifier (`ode-verify2`):** **27/27** passing cells dual-verified
- **Real-silicon native harness:** **27/27** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **27/48** finished cells
- **Total rounds / API spend:** 226 rounds, **$9.30** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.94 -> **1.94** | 256 B | $0.01 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 4.43 -> **4.43** | 256 B | $0.04 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.99 -> **1.99** | 256 B | $0.09 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 4.79 -> **4.79** | 256 B | $0.18 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 1.93 -> **1.93** | 256 B | $0.47 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.92 | — | not_run |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.03 | — | not_run |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.56 -> **0.56** | 36 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 2.25 -> **2.25** | 4 B | $0.06 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R7, best R7) | 7 | 3.00 -> **3.00** | 4 B | $0.13 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.47 | — | not_run |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.43 | — | not_run |
| `der_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.03 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.02 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.11 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.14 | — | not_run |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.15 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.17 | shown | NATIVE_PASS 257/257 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (other) | 7 | — | — | $0.05 | — | not_run |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.05 | — | not_run |
| `ebpf` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.15 | — | not_run |
| `ebpf` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.16 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.46 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.40 -> **0.40** | 536 B | $0.26 | shown | NATIVE_PASS 7/7 |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.92 -> **0.92** | 2 B | $0.00 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.01 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.83 -> **0.83** | 2 B | $0.03 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 1.00 -> **1.00** | 2 B | $0.06 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.92 -> **0.92** | 2 B | $0.31 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.50 -> **1.50** | 2 B | $0.20 | shown | NATIVE_PASS 607/607 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.05 -> **1.05** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 3.85 -> **3.85** | 256 B | $0.03 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (stack_budget_exceeded) | 7 | — | — | $0.19 | — | not_run |
| `sha256_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.17 | — | not_run |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.15 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.70 | — | not_run |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.05 | — | not_run |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 8.25 -> **8.25** | 4 B | $0.03 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R6, best R6) | 6 | 4.17 -> **4.17** | 4 B | $0.15 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R6, best R6) | 6 | 0.17 -> **0.17** | 148 B | $0.16 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (other) | 7 | — | — | $0.48 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.63 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.03 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.06 | — | not_run |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.35 | — | not_run |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.14 | — | not_run |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.22 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.54 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 50 |
| `compile_or_parse_error` | 39 |
| `reg_alloc_no_free_reg` | 31 |
| `other` | 25 |
| `arith_need_compare` | 18 |
| `concrete_counterexample` | 16 |
| `trace_refusal` | 7 |
| `spec_need_open` | 5 |
| `stack_budget_exceeded` | 5 |
| `prover_fast_fail` | 3 |

## Before vs. After Comparison (`hl-default-v20` -> `hl-default-v21`)

The first table compares totals over the 48 cells that both runs have (the same task, model, target, and arm); each cell was run once in each run, so a difference in one cell may be chance. The second table sets each such cell of the two runs side by side.

| Metric (over the 48 shared cells) | `hl-default-v20` | `hl-default-v21` | Delta |
| --- | --- | --- | --- |
| Strict passes | 33/48 | 27/48 | -6 |
| Total rounds | 214 | 226 | +12 |
| Total API spend (USD) | $5.82 | $9.30 | $+3.48 |
| Failing rounds: `arith_need_compare` | 3 | 18 | +15 |
| Failing rounds: `arith_need_entail` | 18 | 50 | +32 |
| Failing rounds: `compile_or_parse_error` | 42 | 39 | -3 |
| Failing rounds: `concrete_counterexample` | 8 | 16 | +8 |
| Failing rounds: `other` | 19 | 25 | +6 |
| Failing rounds: `prover_fast_fail` | 42 | 3 | -39 |
| Failing rounds: `reg_alloc_no_free_reg` | 33 | 31 | -2 |
| Failing rounds: `spec_need_open` | 5 | 5 | +0 |
| Failing rounds: `stack_budget_exceeded` | 5 | 5 | +0 |
| Failing rounds: `trace_refusal` | 4 | 7 | +3 |
| Failing rounds: `unsupported_spec_or_hl` | 2 | 0 | -2 |

| Task | Model | Target | Arm | `hl-default-v20` | `hl-default-v21` |
| --- | --- | --- | --- | --- | --- |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.02) | PASS (R3, $0.04) |
| `blake3_compress_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, $0.07) | PASS (R3, $0.09) |
| `blake3_compress_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R5, $0.35) | PASS (R3, $0.18) |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, $0.11) | PASS (R5, $0.47) |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R7, $0.68) | FAIL ($0.92) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, $0.02) | FAIL ($0.03) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.03) | PASS (R3, $0.01) |
| `ct_base64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, $0.07) | PASS (R2, $0.06) |
| `ct_base64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.14) | PASS (R7, $0.13) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.14) | FAIL ($0.47) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.16) | FAIL ($0.43) |
| `der_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.04) | PASS (R5, $0.03) |
| `der_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, $0.02) | PASS (R2, $0.02) |
| `der_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, $0.07) | PASS (R5, $0.11) |
| `der_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R6, $0.13) | FAIL ($0.14) |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, $0.10) | PASS (R1, $0.15) |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, $0.08) | PASS (R1, $0.17) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, $0.02) | FAIL ($0.05) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.04) | FAIL ($0.05) |
| `ebpf` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.17) | FAIL ($0.15) |
| `ebpf` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.14) | FAIL ($0.16) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, $0.14) | FAIL ($0.46) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, $0.11) | PASS (R3, $0.26) |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.00) | PASS (R1, $0.00) |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `ipv4_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, $0.04) | PASS (R1, $0.03) |
| `ipv4_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R2, $0.05) | PASS (R3, $0.06) |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, $0.16) | PASS (R4, $0.31) |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, $0.07) | PASS (R2, $0.20) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.02) | PASS (R3, $0.03) |
| `sha256_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, $0.09) | FAIL ($0.19) |
| `sha256_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R6, $0.15) | FAIL ($0.17) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, $0.09) | PASS (R1, $0.15) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R6, $0.39) | FAIL ($0.70) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.05) | FAIL ($0.05) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.05) | PASS (R4, $0.03) |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R7, $0.18) | PASS (R6, $0.15) |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R7, $0.18) | PASS (R6, $0.16) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.23) | FAIL ($0.48) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.27) | FAIL ($0.63) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, $0.03) | FAIL ($0.03) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.05) | FAIL ($0.06) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.15) | FAIL ($0.35) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.16) | FAIL ($0.14) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R7, $0.33) | PASS (R2, $0.22) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R6, $0.23) | FAIL ($0.54) |
