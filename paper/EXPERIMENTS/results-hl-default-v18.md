# Results: Pre-Registered Cold-Room Suite `hl-default-v18`

- **Pre-registration commit:** `17f063c252defa552191e4edc234465775229532`
- **Finished (UTC):** `2026-11-29T09:30:48Z`
- **Strict pass rate:** **36/72** finished cells
- **Independent second verifier (`ode-verify2`):** **36/36** passing cells dual-verified
- **Real-silicon native harness:** **36/36** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **36/72** finished cells
- **Total rounds / API spend:** 331 rounds, **$11.20** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `blake3_compress1` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 6.19 -> **6.19** | 64 B | $0.02 | shown | NATIVE_PASS 201/201 |
| `blake3_compress1` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 5.20 -> **5.20** | 64 B | $0.02 | shown | NATIVE_PASS 201/201 |
| `blake3_compress1` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 6.12 -> **6.12** | 64 B | $0.05 | shown | NATIVE_PASS 201/201 |
| `blake3_compress1` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 5.43 -> **5.43** | 64 B | $0.06 | shown | NATIVE_PASS 201/201 |
| `blake3_compress1` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.13 | shown | NATIVE_PASS 201/201 |
| `blake3_compress1` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.34 | — | not_run |
| `blake3_compress1` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.37 | — | not_run |
| `blake3_compress1` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 4.96 -> **4.96** | 64 B | $0.47 | shown | NATIVE_PASS 201/201 |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.93 -> **1.93** | 256 B | $0.01 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R6, best R6) | 6 | 4.61 -> **4.61** | 256 B | $0.04 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.96 -> **1.96** | 256 B | $0.13 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.24 | — | not_run |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.93 -> **1.93** | 256 B | $0.13 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.49 | — | not_run |
| `blake3_compress_4way` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.94 -> **1.94** | 256 B | $0.14 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.38 | — | not_run |
| `chacha20_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.41 -> **2.41** | 256 B | $0.01 | shown | NATIVE_PASS 98/98 |
| `chacha20_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 5.89 -> **5.89** | 256 B | $0.01 | shown | NATIVE_PASS 98/98 |
| `chacha20_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 2.42 -> **2.42** | 256 B | $0.05 | shown | NATIVE_PASS 98/98 |
| `chacha20_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 3.21 -> **3.21** | 256 B | $0.13 | shown | NATIVE_PASS 98/98 |
| `chacha20_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 2.41 -> **2.41** | 256 B | $0.12 | shown | NATIVE_PASS 98/98 |
| `chacha20_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 5.89 -> **5.89** | 256 B | $0.19 | shown | NATIVE_PASS 98/98 |
| `chacha20_4way` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 2.57 -> **2.57** | 256 B | $0.24 | shown | NATIVE_PASS 98/98 |
| `chacha20_4way` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.38 | — | not_run |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.03 | — | not_run |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.03 | — | not_run |
| `ct_base64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.10 | — | not_run |
| `ct_base64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.11 | — | not_run |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.19 | — | not_run |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.34 | — | not_run |
| `ct_base64_decode` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 2.38 -> **2.38** | 4 B | $0.12 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.16 | — | not_run |
| `der_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.03 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.03 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R6, best R6) | 6 | — | — | $0.11 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (unsupported_spec_or_hl) | 7 | — | — | $0.14 | — | not_run |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.22 | — | not_run |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.08 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.22 | — | not_run |
| `der_valid` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.27 | — | not_run |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.04 | — | not_run |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (other) | 7 | — | — | $0.05 | — | not_run |
| `ebpf` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.16 | — | not_run |
| `ebpf` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.14 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.26 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.19 | — | not_run |
| `ebpf` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 0.07 -> **0.07** | 649 B | $0.36 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.30 | — | not_run |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.00 -> **1.00** | 2 B | $0.01 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.00 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.92 -> **0.92** | 2 B | $0.03 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.04 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.83 -> **0.83** | 4 B | $0.08 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.75 -> **0.75** | 4 B | $0.11 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.92 -> **0.92** | 2 B | $0.07 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.00 -> **1.00** | 2 B | $0.08 | shown | NATIVE_PASS 607/607 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 4.53 -> **4.53** | 256 B | $0.02 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 5.02 -> **5.02** | 256 B | $0.03 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.14 | — | not_run |
| `sha256_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 5.55 -> **5.55** | 256 B | $0.11 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.27 | — | not_run |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.35 | — | not_run |
| `sha256_4way` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.37 | — | not_run |
| `sha256_4way` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.40 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.04 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.05 | — | not_run |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.14 | — | not_run |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.16 | — | not_run |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.18 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.29 | — | not_run |
| `verifier_farkas_arena` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.22 | — | not_run |
| `verifier_farkas_arena` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.21 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `compile_or_parse_error` | 84 |
| `prover_fast_fail` | 55 |
| `reg_alloc_no_free_reg` | 45 |
| `concrete_counterexample` | 42 |
| `arith_need_entail` | 20 |
| `other` | 14 |
| `output_token_limit` | 8 |
| `stack_budget_exceeded` | 7 |
| `unsupported_spec_or_hl` | 6 |
| `arith_need_compare` | 5 |
| `trace_refusal` | 5 |
| `spec_need_open` | 2 |
| `word_vector_rule` | 2 |

## Before vs. After Comparison (`hl-default-v17` -> `hl-default-v18`)

The first table compares totals over the 72 cells that both runs have (the same task, model, target, and arm); each cell was run once in each run, so a difference in one cell may be chance. The second table sets each such cell of the two runs side by side.

| Metric (over the 72 shared cells) | `hl-default-v17` | `hl-default-v18` | Delta |
| --- | --- | --- | --- |
| Strict passes | 32/72 | 36/72 | +4 |
| Total rounds | 365 | 331 | -34 |
| Total API spend (USD) | $12.08 | $11.20 | $-0.88 |
| Failing rounds: `arith_need_compare` | 3 | 5 | +2 |
| Failing rounds: `arith_need_entail` | 13 | 20 | +7 |
| Failing rounds: `compile_or_parse_error` | 107 | 84 | -23 |
| Failing rounds: `concrete_counterexample` | 43 | 42 | -1 |
| Failing rounds: `contract_id_mismatch` | 2 | 0 | -2 |
| Failing rounds: `other` | 21 | 14 | -7 |
| Failing rounds: `output_token_limit` | 9 | 8 | -1 |
| Failing rounds: `prover_fast_fail` | 44 | 55 | +11 |
| Failing rounds: `reg_alloc_no_free_reg` | 57 | 45 | -12 |
| Failing rounds: `spec_need_open` | 3 | 2 | -1 |
| Failing rounds: `stack_budget_exceeded` | 19 | 7 | -12 |
| Failing rounds: `trace_refusal` | 3 | 5 | +2 |
| Failing rounds: `unsupported_spec_or_hl` | 2 | 6 | +4 |
| Failing rounds: `word_vector_rule` | 7 | 2 | -5 |

| Task | Model | Target | Arm | `hl-default-v17` | `hl-default-v18` |
| --- | --- | --- | --- | --- | --- |
| `blake3_compress1` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, $0.02) | PASS (R2, $0.02) |
| `blake3_compress1` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.02) | PASS (R1, $0.02) |
| `blake3_compress1` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, $0.05) | PASS (R1, $0.05) |
| `blake3_compress1` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R4, $0.10) | PASS (R1, $0.06) |
| `blake3_compress1` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.36) | PASS (R2, $0.13) |
| `blake3_compress1` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.49) | FAIL ($0.34) |
| `blake3_compress1` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | FAIL ($0.37) | FAIL ($0.37) |
| `blake3_compress1` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | PASS (R5, $0.30) | PASS (R5, $0.47) |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R7, $0.06) | PASS (R1, $0.01) |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.02) | PASS (R6, $0.04) |
| `blake3_compress_4way` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.33) | PASS (R4, $0.13) |
| `blake3_compress_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.25) | FAIL ($0.24) |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.36) | PASS (R2, $0.13) |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.49) | FAIL ($0.49) |
| `blake3_compress_4way` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | PASS (R2, $0.19) | PASS (R1, $0.14) |
| `blake3_compress_4way` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | PASS (R5, $0.53) | FAIL ($0.38) |
| `chacha20_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.05) | PASS (R1, $0.01) |
| `chacha20_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, $0.02) | PASS (R2, $0.01) |
| `chacha20_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R4, $0.08) | PASS (R2, $0.05) |
| `chacha20_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R7, $0.22) | PASS (R3, $0.13) |
| `chacha20_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, $0.17) | PASS (R2, $0.12) |
| `chacha20_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.28) | PASS (R4, $0.19) |
| `chacha20_4way` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | PASS (R2, $0.08) | PASS (R4, $0.24) |
| `chacha20_4way` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | PASS (R3, $0.36) | FAIL ($0.38) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | FAIL ($0.03) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.03) | FAIL ($0.03) |
| `ct_base64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.15) | FAIL ($0.10) |
| `ct_base64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.12) | FAIL ($0.11) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.20) | FAIL ($0.19) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.30) | FAIL ($0.34) |
| `ct_base64_decode` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | PASS (R2, $0.07) | PASS (R4, $0.12) |
| `ct_base64_decode` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | PASS (R4, $0.11) | FAIL ($0.16) |
| `der_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, $0.01) | PASS (R4, $0.03) |
| `der_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, $0.03) | PASS (R4, $0.03) |
| `der_valid` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.14) | PASS (R6, $0.11) |
| `der_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.12) | FAIL ($0.14) |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, $0.13) | FAIL ($0.22) |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.20) | PASS (R1, $0.08) |
| `der_valid` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | PASS (R5, $0.27) | FAIL ($0.22) |
| `der_valid` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | PASS (R2, $0.12) | FAIL ($0.27) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.05) | FAIL ($0.04) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.05) | FAIL ($0.05) |
| `ebpf` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.14) | FAIL ($0.16) |
| `ebpf` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.14) | FAIL ($0.14) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.18) | FAIL ($0.26) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.24) | FAIL ($0.19) |
| `ebpf` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | FAIL ($0.18) | PASS (R5, $0.36) |
| `ebpf` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | FAIL ($0.52) | FAIL ($0.30) |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.00) | PASS (R2, $0.01) |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.00) | PASS (R1, $0.00) |
| `ipv4_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, $0.03) | PASS (R1, $0.03) |
| `ipv4_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R2, $0.05) | PASS (R1, $0.04) |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, $0.13) | PASS (R1, $0.08) |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.18) | PASS (R4, $0.11) |
| `ipv4_valid` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | PASS (R2, $0.04) | PASS (R4, $0.07) |
| `ipv4_valid` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | PASS (R3, $0.06) | PASS (R2, $0.08) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.04) | PASS (R2, $0.02) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R6, $0.04) | PASS (R4, $0.03) |
| `sha256_4way` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.35) | FAIL ($0.14) |
| `sha256_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.13) | PASS (R4, $0.11) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, $0.18) | FAIL ($0.27) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, $0.15) | FAIL ($0.35) |
| `sha256_4way` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | FAIL ($0.38) | FAIL ($0.37) |
| `sha256_4way` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | FAIL ($0.38) | FAIL ($0.40) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.04) | FAIL ($0.04) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.05) | FAIL ($0.05) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.13) | FAIL ($0.14) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.18) | FAIL ($0.16) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.21) | PASS (R5, $0.18) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.21) | FAIL ($0.29) |
| `verifier_farkas_arena` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | FAIL ($0.20) | FAIL ($0.22) |
| `verifier_farkas_arena` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | FAIL ($0.21) | FAIL ($0.21) |
