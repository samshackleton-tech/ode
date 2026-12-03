# Results: Pre-Registered Cold-Room Suite `hl-default-v34-fast`

- **Pre-registration commit:** `a2d4d5e2875eeaa404760b38e40f02cbe41ff235`
- **Finished (UTC):** `2026-12-03T10:20:20Z`
- **Strict pass rate:** **54/88** finished cells
- **Independent second verifier (`ode-verify2`):** **54/54** passing cells dual-verified
- **Real-silicon native harness:** **54/54** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **54/88** finished cells
- **Total rounds / API spend:** 315 rounds, **$25.99** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `aes128_ctr64` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.81 | — | not_run |
| `aes128_ctr64` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 1.30 -> **1.30** | 64 B | $0.68 | shown | NATIVE_PASS 36/36 |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.44 | — | not_run |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.39 | — | not_run |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 0.96 -> **0.96** | 64 B | $0.87 | shown | NATIVE_PASS 36/36 |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 1.08 -> **1.08** | 64 B | $0.86 | shown | NATIVE_PASS 36/36 |
| `aes128_encrypt` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.60 | — | not_run |
| `aes128_encrypt` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.05 -> **0.05** | 192 B | $0.49 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.03 | — | not_run |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (other) | 5 | — | — | $0.25 | — | not_run |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.30 | — | not_run |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.88 -> **0.88** | 16 B | $0.52 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.06 -> **0.06** | 152 B | $0.74 | shown | NATIVE_PASS 68/68 |
| `aes128_gcm` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (prover_fast_fail) | 5 | — | — | $1.08 | — | not_run |
| `aes128_gcm` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 2.74 -> **2.74** | 48 B | $0.36 | shown | NATIVE_PASS 39/39 |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (word_vector_rule) | 5 | — | — | $0.04 | — | not_run |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.03 | — | not_run |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $0.45 | — | not_run |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.50 | — | not_run |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.71 -> **1.71** | 48 B | $0.93 | shown | NATIVE_PASS 39/39 |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.96 | shown | NATIVE_PASS 39/39 |
| `aes_sbox16` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.79 -> **0.79** | 16 B | $0.21 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.86 -> **0.86** | 16 B | $0.17 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.71 -> **0.71** | 16 B | $0.01 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.86 -> **0.86** | 16 B | $0.01 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.67 -> **0.67** | 16 B | $0.12 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.17 | — | not_run |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.67 -> **0.67** | 16 B | $0.32 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.86 -> **0.86** | 16 B | $0.28 | shown | NATIVE_PASS 320/320 |
| `ct_base32_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 0.89 -> **0.89** | 16 B | $0.34 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 2.88 -> **2.88** | 8 B | $0.34 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 2.02 -> **2.02** | 8 B | $0.01 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.23 -> **0.23** | 176 B | $0.01 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.14 | — | not_run |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.14 | — | not_run |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.54 -> **1.54** | 8 B | $0.27 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 2.00 -> **2.00** | 8 B | $0.28 | shown | NATIVE_PASS 370/370 |
| `ct_base64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 2.33 -> **2.33** | 4 B | $0.28 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.75 -> **2.75** | 4 B | $0.11 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 2.29 -> **2.29** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 1.62 -> **1.62** | 8 B | $0.02 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.25 | — | not_run |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.22 | — | not_run |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.33 -> **2.33** | 4 B | $0.18 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 3.00 -> **3.00** | 4 B | $0.22 | shown | NATIVE_PASS 333/333 |
| `ebpf` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.05 -> **0.05** | 585 B | $0.32 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.38 -> **0.38** | 555 B | $0.25 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.03 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.05 -> **0.05** | 520 B | $0.10 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.35 -> **0.35** | 582 B | $0.11 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.05 -> **0.05** | 458 B | $0.23 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.33 -> **0.33** | 514 B | $0.28 | shown | NATIVE_PASS 7/7 |
| `sha256_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.26 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.05 -> **1.05** | 256 B | $0.32 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.05 -> **1.05** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.07 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.74 | — | not_run |
| `sha256_4way` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.20 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.05 -> **1.05** | 256 B | $0.43 | shown | NATIVE_PASS 264/264 |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.47 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 2.75 -> **2.75** | 4 B | $0.63 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.04 | — | not_run |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.24 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.26 | — | not_run |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL (other) | 5 | — | — | $0.76 | — | not_run |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.21 -> **0.21** | 56 B | $0.77 | shown | NATIVE_PASS 1426/1426 |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.22 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.56 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (prover_fast_fail) | 5 | — | — | $0.02 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.02 | — | not_run |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.18 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.21 | — | not_run |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.33 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.39 | shown | NATIVE_PASS (105 tests) |
| `verifier_x86_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.06 -> **0.06** | 160 B | $0.27 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.46 -> **0.46** | 216 B | $0.23 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.04 | — | not_run |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.04 | — | not_run |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.09 -> **0.09** | 128 B | $0.27 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.52 -> **0.52** | 96 B | $0.18 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.06 -> **0.06** | 256 B | $0.31 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.57 -> **0.57** | 152 B | $0.53 | shown | NATIVE_PASS 127/127 |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 83 |
| `compile_or_parse_error` | 51 |
| `reg_alloc_no_free_reg` | 44 |
| `arith_need_compare` | 17 |
| `spec_need_open` | 14 |
| `concrete_counterexample` | 12 |
| `other` | 11 |
| `prover_fast_fail` | 9 |
| `stack_budget_exceeded` | 9 |
| `unsupported_spec_or_hl` | 7 |
| `word_vector_rule` | 3 |
| `output_token_limit` | 1 |

## Before vs. After Comparison (`hl-default-v33-fast` -> `hl-default-v34-fast`)

The first table compares totals over the 88 cells that both runs have (the same task, model, target, and arm); each cell was run once in each run, so a difference in one cell may be chance. The second table sets each such cell of the two runs side by side.

| Metric (over the 88 shared cells) | `hl-default-v33-fast` | `hl-default-v34-fast` | Delta |
| --- | --- | --- | --- |
| Strict passes | 46/88 | 54/88 | +8 |
| Total rounds | 342 | 315 | -27 |
| Total API spend (USD) | $31.85 | $25.99 | $-5.86 |
| Failing rounds: `arith_need_compare` | 22 | 17 | -5 |
| Failing rounds: `arith_need_entail` | 104 | 83 | -21 |
| Failing rounds: `compile_or_parse_error` | 50 | 51 | +1 |
| Failing rounds: `concrete_counterexample` | 13 | 12 | -1 |
| Failing rounds: `other` | 18 | 11 | -7 |
| Failing rounds: `output_token_limit` | 2 | 1 | -1 |
| Failing rounds: `prover_fast_fail` | 9 | 9 | +0 |
| Failing rounds: `reg_alloc_no_free_reg` | 45 | 44 | -1 |
| Failing rounds: `spec_need_open` | 15 | 14 | -1 |
| Failing rounds: `stack_budget_exceeded` | 3 | 9 | +6 |
| Failing rounds: `unsupported_spec_or_hl` | 14 | 7 | -7 |
| Failing rounds: `word_vector_rule` | 1 | 3 | +2 |

| Task | Model | Target | Arm | `hl-default-v33-fast` | `hl-default-v34-fast` |
| --- | --- | --- | --- | --- | --- |
| `aes128_ctr64` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL ($0.88) | FAIL ($0.81) |
| `aes128_ctr64` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL ($0.82) | PASS (R4, $0.68) |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.04) | FAIL ($0.03) |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.05) | FAIL ($0.04) |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.39) | FAIL ($0.44) |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.43) | FAIL ($0.39) |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R5, $0.80) | PASS (R5, $0.87) |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | FAIL ($0.67) | PASS (R5, $0.86) |
| `aes128_encrypt` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL ($0.79) | FAIL ($0.60) |
| `aes128_encrypt` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL ($0.70) | PASS (R4, $0.49) |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | FAIL ($0.03) |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.03) | FAIL ($0.03) |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.35) | FAIL ($0.25) |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.36) | FAIL ($0.30) |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, $0.54) | PASS (R3, $0.52) |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, $0.61) | PASS (R4, $0.74) |
| `aes128_gcm` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL ($1.13) | FAIL ($1.08) |
| `aes128_gcm` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL ($0.85) | PASS (R2, $0.36) |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.05) | FAIL ($0.04) |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.07) | FAIL ($0.03) |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.45) | FAIL ($0.45) |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.61) | FAIL ($0.50) |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL ($1.20) | PASS (R4, $0.93) |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | FAIL ($1.11) | PASS (R4, $0.96) |
| `aes_sbox16` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R3, $0.18) | PASS (R2, $0.21) |
| `aes_sbox16` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, $0.19) | PASS (R2, $0.17) |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.02) | PASS (R4, $0.01) |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.02) | PASS (R3, $0.01) |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.25) | PASS (R4, $0.12) |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R5, $0.23) | FAIL ($0.17) |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.23) | PASS (R3, $0.32) |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.27) | PASS (R2, $0.28) |
| `ct_base32_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, $0.29) | PASS (R5, $0.34) |
| `ct_base32_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R4, $0.41) | PASS (R4, $0.34) |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, $0.01) | PASS (R4, $0.01) |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, $0.01) | PASS (R2, $0.01) |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.26) | FAIL ($0.14) |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.22) | FAIL ($0.14) |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R4, $0.32) | PASS (R3, $0.27) |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, $0.33) | PASS (R2, $0.28) |
| `ct_base64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, $0.26) | PASS (R2, $0.28) |
| `ct_base64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R3, $0.51) | PASS (R1, $0.11) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R5, $0.02) | PASS (R4, $0.01) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.02) | PASS (R5, $0.02) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.21) | FAIL ($0.25) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, $0.21) | FAIL ($0.22) |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.19) | PASS (R1, $0.18) |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, $0.22) | PASS (R1, $0.22) |
| `ebpf` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, $0.30) | PASS (R2, $0.32) |
| `ebpf` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R4, $0.46) | PASS (R1, $0.25) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | FAIL ($0.03) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, $0.02) | FAIL ($0.03) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R3, $0.18) | PASS (R2, $0.10) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, $0.26) | PASS (R2, $0.11) |
| `ebpf` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.24) | PASS (R1, $0.23) |
| `ebpf` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, $0.46) | PASS (R1, $0.28) |
| `sha256_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R3, $0.60) | PASS (R1, $0.26) |
| `sha256_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R5, $0.81) | PASS (R2, $0.32) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R2, $0.01) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.02) | FAIL ($0.02) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.31) | PASS (R1, $0.07) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.44) | FAIL ($0.74) |
| `sha256_4way` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.20) | PASS (R1, $0.20) |
| `sha256_4way` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.43) | PASS (R2, $0.43) |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL ($1.02) | PASS (R3, $0.47) |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL ($0.52) | PASS (R5, $0.63) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, $0.03) | FAIL ($0.04) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.02) | FAIL ($0.03) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.26) | FAIL ($0.24) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.42) | FAIL ($0.26) |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R4, $0.66) | FAIL ($0.76) |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R5, $0.75) | PASS (R4, $0.77) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R3, $0.21) | PASS (R2, $0.22) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, $0.51) | PASS (R3, $0.56) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | FAIL ($0.02) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.02) | FAIL ($0.02) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, $0.14) | PASS (R4, $0.18) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, $0.25) | FAIL ($0.21) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.34) | PASS (R2, $0.33) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.38) | PASS (R2, $0.39) |
| `verifier_x86_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, $0.46) | PASS (R2, $0.27) |
| `verifier_x86_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, $0.46) | PASS (R2, $0.23) |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.05) | FAIL ($0.04) |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, $0.03) | FAIL ($0.04) |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.42) | PASS (R4, $0.27) |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.40) | PASS (R2, $0.18) |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, $0.67) | PASS (R1, $0.31) |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | FAIL ($1.21) | PASS (R2, $0.53) |
