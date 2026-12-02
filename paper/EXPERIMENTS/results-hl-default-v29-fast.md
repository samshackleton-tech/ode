# Results: Pre-Registered Cold-Room Suite `hl-default-v29-fast`

- **Pre-registration commit:** `0894d59c6749e7c29cb0a63a698bdc1f387bc1c4`
- **Finished (UTC):** `2026-12-02T17:32:06Z`
- **Strict pass rate:** **52/80** finished cells
- **Independent second verifier (`ode-verify2`):** **52/52** passing cells dual-verified
- **Real-silicon native harness:** **52/52** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **52/80** finished cells
- **Total rounds / API spend:** 247 rounds, **$26.52** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `aes128_encrypt` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.07 -> **0.07** | 128 B | $1.50 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $2.58 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (trace_refusal) | 5 | — | — | $0.03 | — | not_run |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.03 | — | not_run |
| `aes128_encrypt` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.15 | — | not_run |
| `aes128_encrypt` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.22 | — | not_run |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.38 | — | not_run |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.30 | — | not_run |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.07 -> **0.07** | 152 B | $0.55 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.06 -> **0.06** | 152 B | $0.46 | shown | NATIVE_PASS 68/68 |
| `aes_sbox16` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.17 -> **1.17** | 1 B | $0.88 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 2.00 -> **2.00** | 1 B | $0.97 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.03 | — | not_run |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.02 | — | not_run |
| `aes_sbox16` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.11 | — | not_run |
| `aes_sbox16` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.15 | — | not_run |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (other) | 5 | — | — | $0.28 | — | not_run |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (prover_fast_fail) | 5 | — | — | $0.22 | — | not_run |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.17 -> **1.17** | 1 B | $0.25 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 2.00 -> **2.00** | 1 B | $0.32 | shown | NATIVE_PASS 320/320 |
| `ct_base32_decode` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.15 -> **1.15** | 8 B | $0.54 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.62 -> **1.62** | 8 B | $0.34 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.96 -> **0.96** | 16 B | $0.01 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.17 -> **0.17** | 104 B | $0.01 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.53 -> **0.53** | 32 B | $0.09 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.12 | — | not_run |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.12 | — | not_run |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.18 | — | not_run |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.15 -> **1.15** | 8 B | $0.45 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 2.38 -> **2.38** | 8 B | $0.39 | shown | NATIVE_PASS 370/370 |
| `ct_base64_decode` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.96 -> **1.96** | 4 B | $0.37 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.50 -> **2.50** | 4 B | $0.44 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.08 -> **2.08** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.00 -> **2.00** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 2.04 -> **2.04** | 4 B | $0.07 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.13 -> **0.13** | 100 B | $0.08 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 2.08 -> **2.08** | 4 B | $0.11 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 1.62 -> **1.62** | 8 B | $0.09 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.04 -> **2.04** | 4 B | $0.17 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.75 -> **2.75** | 4 B | $0.21 | shown | NATIVE_PASS 333/333 |
| `ebpf` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.25 -> **0.25** | 112 B | $0.77 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.34 -> **0.34** | 308 B | $1.34 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.05 -> **0.05** | 658 B | $0.02 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.03 | — | not_run |
| `ebpf` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.14 | — | not_run |
| `ebpf` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.16 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.17 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.41 -> **0.41** | 498 B | $0.11 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.07 -> **0.07** | 306 B | $0.23 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.30 -> **0.30** | 466 B | $0.27 | shown | NATIVE_PASS 7/7 |
| `sha256_4way` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.39 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 6.11 -> **6.11** | 256 B | $1.14 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.05 -> **1.05** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `sha256_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.06 -> **1.06** | 256 B | $0.05 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.18 | — | not_run |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.07 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 4.33 -> **4.33** | 256 B | $0.12 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.20 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 4.41 -> **4.41** | 256 B | $0.27 | shown | NATIVE_PASS 264/264 |
| `verifier_arm64_decode` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.83 -> **1.83** | 4 B | $1.18 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 2.50 -> **2.50** | 4 B | $1.73 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.02 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 2.50 -> **2.50** | 4 B | $0.02 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.20 | — | not_run |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.16 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.27 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.25 | — | not_run |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.26 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.70 | shown | NATIVE_PASS 1426/1426 |
| `verifier_farkas_arena` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.66 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.88 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.02 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.03 | — | not_run |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.15 | — | not_run |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.16 | — | not_run |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.11 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.13 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.32 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.37 | shown | NATIVE_PASS (105 tests) |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 60 |
| `compile_or_parse_error` | 45 |
| `reg_alloc_no_free_reg` | 28 |
| `arith_need_compare` | 19 |
| `other` | 10 |
| `concrete_counterexample` | 7 |
| `prover_fast_fail` | 7 |
| `trace_refusal` | 6 |
| `spec_need_open` | 5 |
| `unsupported_spec_or_hl` | 4 |
| `stack_budget_exceeded` | 3 |
| `word_vector_rule` | 1 |

## Before vs. After Comparison (`hl-default-v28` -> `hl-default-v29-fast`)

The first table compares totals over the 70 cells that both runs have (the same task, model, target, and arm); each cell was run once in each run, so a difference in one cell may be chance. The second table sets each such cell of the two runs side by side.

| Metric (over the 70 shared cells) | `hl-default-v28` | `hl-default-v29-fast` | Delta |
| --- | --- | --- | --- |
| Strict passes | 51/70 | 48/70 | -3 |
| Total rounds | 272 | 205 | -67 |
| Total API spend (USD) | $29.77 | $20.32 | $-9.45 |
| Failing rounds: `arith_need_compare` | 18 | 14 | -4 |
| Failing rounds: `arith_need_entail` | 69 | 54 | -15 |
| Failing rounds: `compile_or_parse_error` | 59 | 34 | -25 |
| Failing rounds: `concrete_counterexample` | 18 | 4 | -14 |
| Failing rounds: `other` | 9 | 10 | +1 |
| Failing rounds: `prover_fast_fail` | 3 | 4 | +1 |
| Failing rounds: `reg_alloc_no_free_reg` | 28 | 23 | -5 |
| Failing rounds: `spec_need_open` | 5 | 4 | -1 |
| Failing rounds: `stack_budget_exceeded` | 4 | 2 | -2 |
| Failing rounds: `trace_refusal` | 5 | 3 | -2 |
| Failing rounds: `unsupported_spec_or_hl` | 3 | 4 | +1 |
| Failing rounds: `word_vector_rule` | 0 | 1 | +1 |

| Task | Model | Target | Arm | `hl-default-v28` | `hl-default-v29-fast` |
| --- | --- | --- | --- | --- | --- |
| `aes128_encrypt` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | — | PASS (R3, $1.50) |
| `aes128_encrypt` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | — | PASS (R4, $2.58) |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | — | FAIL ($0.03) |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | — | FAIL ($0.03) |
| `aes128_encrypt` | `meta/muse-spark-open` | `arm64` | `ode` | — | FAIL ($0.15) |
| `aes128_encrypt` | `meta/muse-spark-open` | `x86_64` | `ode` | — | FAIL ($0.22) |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | — | FAIL ($0.38) |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | — | FAIL ($0.30) |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `arm64` | `ode` | — | PASS (R3, $0.55) |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | — | PASS (R2, $0.46) |
| `aes_sbox16` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R3, $1.18) | PASS (R3, $0.88) |
| `aes_sbox16` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R4, $1.79) | PASS (R2, $0.97) |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | FAIL ($0.03) |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.04) | FAIL ($0.02) |
| `aes_sbox16` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.16) | FAIL ($0.11) |
| `aes_sbox16` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.18) | FAIL ($0.15) |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.55) | FAIL ($0.28) |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.44) | FAIL ($0.22) |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.24) | PASS (R2, $0.25) |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.30) | PASS (R2, $0.32) |
| `ct_base32_decode` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R2, $0.70) | PASS (R2, $0.54) |
| `ct_base32_decode` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R1, $0.51) | PASS (R2, $0.34) |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R5, $0.03) | PASS (R1, $0.01) |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.01) | PASS (R2, $0.01) |
| `ct_base32_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, $0.05) | PASS (R3, $0.09) |
| `ct_base32_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.23) | FAIL ($0.12) |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.29) | FAIL ($0.12) |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R6, $0.29) | FAIL ($0.18) |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R4, $0.32) | PASS (R3, $0.45) |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, $0.33) | PASS (R4, $0.39) |
| `ct_base64_decode` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R1, $0.30) | PASS (R1, $0.37) |
| `ct_base64_decode` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R1, $0.48) | PASS (R1, $0.44) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `ct_base64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, $0.07) | PASS (R3, $0.07) |
| `ct_base64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R7, $0.17) | PASS (R2, $0.08) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.40) | PASS (R4, $0.11) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.46) | PASS (R3, $0.09) |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.17) | PASS (R1, $0.17) |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, $0.21) | PASS (R1, $0.21) |
| `ebpf` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R1, $0.76) | PASS (R1, $0.77) |
| `ebpf` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R1, $0.72) | PASS (R2, $1.34) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R2, $0.02) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.05) | FAIL ($0.03) |
| `ebpf` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.20) | FAIL ($0.14) |
| `ebpf` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.24) | FAIL ($0.16) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, $0.20) | FAIL ($0.17) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, $0.22) | PASS (R2, $0.11) |
| `ebpf` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.23) | PASS (R1, $0.23) |
| `ebpf` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, $0.27) | PASS (R1, $0.27) |
| `sha256_4way` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R1, $0.32) | PASS (R1, $0.39) |
| `sha256_4way` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R2, $1.62) | PASS (R1, $1.14) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.03) | FAIL ($0.02) |
| `sha256_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, $0.08) | PASS (R1, $0.05) |
| `sha256_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R4, $0.35) | FAIL ($0.18) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R7, $0.53) | PASS (R1, $0.07) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($1.21) | PASS (R2, $0.12) |
| `sha256_4way` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.20) | PASS (R1, $0.20) |
| `sha256_4way` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.34) | PASS (R1, $0.27) |
| `verifier_arm64_decode` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R2, $1.50) | PASS (R2, $1.18) |
| `verifier_arm64_decode` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R3, $3.06) | PASS (R3, $1.73) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, $0.02) | PASS (R3, $0.02) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.02) | PASS (R3, $0.02) |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R5, $0.13) | FAIL ($0.20) |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R5, $0.16) | FAIL ($0.16) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.72) | FAIL ($0.27) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.55) | FAIL ($0.25) |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R6, $0.87) | PASS (R1, $0.26) |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R5, $0.84) | PASS (R4, $0.70) |
| `verifier_farkas_arena` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R2, $0.85) | PASS (R2, $0.66) |
| `verifier_farkas_arena` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R2, $1.47) | PASS (R2, $0.88) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R7, $0.05) | PASS (R3, $0.02) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.07) | FAIL ($0.03) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL ($0.22) | FAIL ($0.15) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL ($0.21) | FAIL ($0.16) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, $0.35) | PASS (R3, $0.11) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R6, $0.44) | PASS (R3, $0.13) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.33) | PASS (R2, $0.32) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.37) | PASS (R2, $0.37) |
