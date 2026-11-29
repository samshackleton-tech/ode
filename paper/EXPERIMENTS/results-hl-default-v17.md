# Results: Pre-Registered Cold-Room Suite `hl-default-v17`

- **Pre-registration commit:** `49eb62243ab82b3b367ad11bdaba89b7a70a71ca`
- **Finished (UTC):** `2026-11-29T08:11:00Z`
- **Strict pass rate:** **32/72** finished cells
- **Independent second verifier (`ode-verify2`):** **32/32** passing cells dual-verified
- **Real-silicon native harness:** **32/32** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **32/72** finished cells
- **Total rounds / API spend:** 365 rounds, **$12.08** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `blake3_compress1` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 6.12 -> **6.12** | 64 B | $0.02 | shown | NATIVE_PASS 201/201 |
| `blake3_compress1` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 5.06 -> **5.06** | 64 B | $0.02 | shown | NATIVE_PASS 201/201 |
| `blake3_compress1` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 6.25 -> **6.25** | 64 B | $0.05 | shown | NATIVE_PASS 201/201 |
| `blake3_compress1` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 5.21 -> **5.21** | 64 B | $0.10 | shown | NATIVE_PASS 201/201 |
| `blake3_compress1` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (word_vector_rule) | 7 | — | — | $0.36 | — | not_run |
| `blake3_compress1` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.49 | — | not_run |
| `blake3_compress1` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.37 | — | not_run |
| `blake3_compress1` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 5.03 -> **5.03** | 64 B | $0.30 | shown | NATIVE_PASS 201/201 |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R7, best R7) | 7 | 2.16 -> **2.16** | 256 B | $0.06 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 4.43 -> **4.43** | 256 B | $0.02 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.33 | — | not_run |
| `blake3_compress_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.25 | — | not_run |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.36 | — | not_run |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.49 | — | not_run |
| `blake3_compress_4way` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 5.43 -> **5.43** | 256 B | $0.19 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 4.47 -> **4.47** | 256 B | $0.53 | shown | NATIVE_PASS 121/121 |
| `chacha20_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (word_vector_rule) | 7 | — | — | $0.05 | — | not_run |
| `chacha20_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 6.64 -> **6.64** | 256 B | $0.02 | shown | NATIVE_PASS 98/98 |
| `chacha20_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 2.42 -> **2.42** | 256 B | $0.08 | shown | NATIVE_PASS 98/98 |
| `chacha20_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R7, best R7) | 7 | 3.32 -> **3.32** | 256 B | $0.22 | shown | NATIVE_PASS 98/98 |
| `chacha20_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 2.41 -> **2.41** | 256 B | $0.17 | shown | NATIVE_PASS 98/98 |
| `chacha20_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (other) | 7 | — | — | $0.28 | — | not_run |
| `chacha20_4way` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 2.42 -> **2.42** | 256 B | $0.08 | shown | NATIVE_PASS 98/98 |
| `chacha20_4way` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 4.51 -> **4.51** | 256 B | $0.36 | shown | NATIVE_PASS 98/98 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (unsupported_spec_or_hl) | 7 | — | — | $0.03 | — | not_run |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.03 | — | not_run |
| `ct_base64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.15 | — | not_run |
| `ct_base64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (stack_budget_exceeded) | 7 | — | — | $0.12 | — | not_run |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.20 | — | not_run |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.30 | — | not_run |
| `ct_base64_decode` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 2.54 -> **2.54** | 4 B | $0.07 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 2.25 -> **2.25** | 4 B | $0.11 | shown | NATIVE_PASS 333/333 |
| `der_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.01 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.03 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.14 | — | not_run |
| `der_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (stack_budget_exceeded) | 7 | — | — | $0.12 | — | not_run |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.13 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.20 | — | not_run |
| `der_valid` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.27 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.12 | shown | NATIVE_PASS 257/257 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.05 | — | not_run |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.05 | — | not_run |
| `ebpf` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.14 | — | not_run |
| `ebpf` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.14 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.18 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.24 | — | not_run |
| `ebpf` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.18 | — | not_run |
| `ebpf` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.52 | — | not_run |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.92 -> **0.92** | 2 B | $0.00 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.00 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.83 -> **0.83** | 2 B | $0.03 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.00 -> **1.00** | 2 B | $0.05 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.83 -> **0.83** | 4 B | $0.13 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (stack_budget_exceeded) | 7 | — | — | $0.18 | — | not_run |
| `ipv4_valid` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.83 -> **0.83** | 2 B | $0.04 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 1.00 -> **1.00** | 2 B | $0.06 | shown | NATIVE_PASS 607/607 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.04 | — | not_run |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R6, best R6) | 6 | 8.22 -> **8.22** | 256 B | $0.04 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.35 | — | not_run |
| `sha256_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.13 | — | not_run |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 4.51 -> **4.51** | 256 B | $0.18 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 4.81 -> **4.81** | 256 B | $0.15 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.38 | — | not_run |
| `sha256_4way` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.38 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (other) | 7 | — | — | $0.04 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.05 | — | not_run |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.13 | — | not_run |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.18 | — | not_run |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.21 | — | not_run |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.21 | — | not_run |
| `verifier_farkas_arena` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.20 | — | not_run |
| `verifier_farkas_arena` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.21 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `compile_or_parse_error` | 107 |
| `reg_alloc_no_free_reg` | 57 |
| `prover_fast_fail` | 44 |
| `concrete_counterexample` | 43 |
| `other` | 21 |
| `stack_budget_exceeded` | 19 |
| `arith_need_entail` | 13 |
| `output_token_limit` | 9 |
| `word_vector_rule` | 7 |
| `arith_need_compare` | 3 |
| `spec_need_open` | 3 |
| `trace_refusal` | 3 |
| `contract_id_mismatch` | 2 |
| `unsupported_spec_or_hl` | 2 |

## Before vs. After Comparison (`hl-default-v16` -> `hl-default-v17`)

The first table compares totals over the 72 cells that both runs have (the same task, model, target, and arm); each cell was run once in each run, so a difference in one cell may be chance. The second table sets each such cell of the two runs side by side.

| Metric (over the 72 shared cells) | `hl-default-v16` | `hl-default-v17` | Delta |
| --- | --- | --- | --- |
| Strict passes | 33/72 | 32/72 | -1 |
| Total rounds | 348 | 365 | +17 |
| Total API spend (USD) | $13.76 | $12.08 | $-1.68 |
| Failing rounds: `arith_need_compare` | 12 | 3 | -9 |
| Failing rounds: `arith_need_entail` | 35 | 13 | -22 |
| Failing rounds: `compile_or_parse_error` | 126 | 107 | -19 |
| Failing rounds: `concrete_counterexample` | 0 | 43 | +43 |
| Failing rounds: `contract_id_mismatch` | 0 | 2 | +2 |
| Failing rounds: `isa_table_error` | 1 | 0 | -1 |
| Failing rounds: `other` | 74 | 21 | -53 |
| Failing rounds: `output_token_limit` | 11 | 9 | -2 |
| Failing rounds: `prover_fast_fail` | 44 | 44 | +0 |
| Failing rounds: `reg_alloc_no_free_reg` | 0 | 57 | +57 |
| Failing rounds: `spec_need_open` | 9 | 3 | -6 |
| Failing rounds: `stack_budget_exceeded` | 0 | 19 | +19 |
| Failing rounds: `trace_refusal` | 3 | 3 | +0 |
| Failing rounds: `unsupported_spec_or_hl` | 0 | 2 | +2 |
| Failing rounds: `word_vector_rule` | 0 | 7 | +7 |

| Task | Model | Target | Arm | `hl-default-v16` | `hl-default-v17` |
| --- | --- | --- | --- | --- | --- |
| `blake3_compress1` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.02) | PASS (R2, $0.02) |
| `blake3_compress1` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.02) |
| `blake3_compress1` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, $0.09) | PASS (R1, $0.05) |
| `blake3_compress1` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R1, $0.05) | PASS (R4, $0.10) |
| `blake3_compress1` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.35) | FAIL ($0.36) |
| `blake3_compress1` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, $0.10) | FAIL ($0.49) |
| `blake3_compress1` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | FAIL ($0.37) | FAIL ($0.37) |
| `blake3_compress1` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | PASS (R4, $0.36) | PASS (R5, $0.30) |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R5, $0.03) | PASS (R7, $0.06) |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.07) | PASS (R1, $0.02) |
| `blake3_compress_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, $0.15) | FAIL ($0.33) |
| `blake3_compress_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.17) | FAIL ($0.25) |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.66) | FAIL ($0.36) |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.61) | FAIL ($0.49) |
| `blake3_compress_4way` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | PASS (R1, $0.10) | PASS (R2, $0.19) |
| `blake3_compress_4way` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | FAIL ($0.38) | PASS (R5, $0.53) |
| `chacha20_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | FAIL ($0.05) |
| `chacha20_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.01) | PASS (R3, $0.02) |
| `chacha20_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, $0.04) | PASS (R4, $0.08) |
| `chacha20_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R6, $0.15) | PASS (R7, $0.22) |
| `chacha20_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, $0.08) | PASS (R5, $0.17) |
| `chacha20_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.32) | FAIL ($0.28) |
| `chacha20_4way` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | PASS (R7, $0.40) | PASS (R2, $0.08) |
| `chacha20_4way` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | FAIL ($0.38) | PASS (R3, $0.36) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | FAIL ($0.03) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, $0.02) | FAIL ($0.03) |
| `ct_base64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.13) | FAIL ($0.15) |
| `ct_base64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.11) | FAIL ($0.12) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.18) | FAIL ($0.20) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.15) | FAIL ($0.30) |
| `ct_base64_decode` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | PASS (R6, $0.17) | PASS (R2, $0.07) |
| `ct_base64_decode` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | PASS (R2, $0.16) | PASS (R4, $0.11) |
| `der_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.05) | PASS (R2, $0.01) |
| `der_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.04) | PASS (R4, $0.03) |
| `der_valid` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.19) | FAIL ($0.14) |
| `der_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.17) | FAIL ($0.12) |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, $0.09) | PASS (R2, $0.13) |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, $0.13) | FAIL ($0.20) |
| `der_valid` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | PASS (R1, $0.07) | PASS (R5, $0.27) |
| `der_valid` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | PASS (R4, $0.35) | PASS (R2, $0.12) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.04) | FAIL ($0.05) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.05) | FAIL ($0.05) |
| `ebpf` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.18) | FAIL ($0.14) |
| `ebpf` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.18) | FAIL ($0.14) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R6, $0.19) | FAIL ($0.18) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.22) | FAIL ($0.24) |
| `ebpf` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | FAIL ($0.37) | FAIL ($0.18) |
| `ebpf` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | FAIL ($0.36) | FAIL ($0.52) |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, $0.01) | PASS (R1, $0.00) |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.01) | PASS (R1, $0.00) |
| `ipv4_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, $0.03) | PASS (R1, $0.03) |
| `ipv4_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R2, $0.05) | PASS (R2, $0.05) |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.19) | PASS (R4, $0.13) |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, $0.08) | FAIL ($0.18) |
| `ipv4_valid` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | PASS (R2, $0.04) | PASS (R2, $0.04) |
| `ipv4_valid` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | PASS (R2, $0.05) | PASS (R3, $0.06) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R6, $0.04) | FAIL ($0.04) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.01) | PASS (R6, $0.04) |
| `sha256_4way` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.17) | FAIL ($0.35) |
| `sha256_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R5, $0.17) | FAIL ($0.13) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.94) | PASS (R4, $0.18) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.29) | PASS (R3, $0.15) |
| `sha256_4way` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | FAIL ($0.94) | FAIL ($0.38) |
| `sha256_4way` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | FAIL ($0.65) | FAIL ($0.38) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | FAIL ($0.04) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.04) | FAIL ($0.05) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.14) | FAIL ($0.13) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.20) | FAIL ($0.18) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.23) | FAIL ($0.21) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.23) | FAIL ($0.21) |
| `verifier_farkas_arena` | `z-ai/glm-5.3-prime` | `arm64` | `ode` | FAIL ($0.48) | FAIL ($0.20) |
| `verifier_farkas_arena` | `z-ai/glm-5.3-prime` | `x86_64` | `ode` | FAIL ($0.23) | FAIL ($0.21) |
