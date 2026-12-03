# Results: Pre-Registered Cold-Room Suite `hl-default-v33-fast`

- **Pre-registration commit:** `5b82174461b81e24d6e4bc47334bbd27208f2641`
- **Finished (UTC):** `2026-12-03T08:30:59Z`
- **Strict pass rate:** **46/88** finished cells
- **Independent second verifier (`ode-verify2`):** **46/46** passing cells dual-verified
- **Real-silicon native harness:** **44/46** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **44/88** finished cells
- **Total rounds / API spend:** 342 rounds, **$31.85** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `aes128_ctr64` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.88 | — | not_run |
| `aes128_ctr64` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.82 | — | not_run |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.05 | — | not_run |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.39 | — | not_run |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $0.43 | — | not_run |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 1.17 -> **1.17** | 4 B | $0.80 | shown | NATIVE_PASS 36/36 |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.67 | — | not_run |
| `aes128_encrypt` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.79 | — | not_run |
| `aes128_encrypt` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.70 | — | not_run |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.35 | — | not_run |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $0.36 | — | not_run |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.08 -> **1.08** | 16 B | $0.54 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 1.64 -> **1.64** | 16 B | $0.61 | shown | NATIVE_PASS 68/68 |
| `aes128_gcm` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $1.13 | — | not_run |
| `aes128_gcm` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.85 | — | not_run |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.05 | — | not_run |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.07 | — | not_run |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.45 | — | not_run |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.61 | — | not_run |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $1.20 | — | not_run |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $1.11 | — | not_run |
| `aes_sbox16` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.67 -> **0.67** | 16 B | $0.18 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.86 -> **0.86** | 16 B | $0.19 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.02 | — | not_run |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.25 | — | not_run |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 0.86 -> **0.86** | 16 B | $0.23 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.64 -> **0.64** | 16 B | $0.23 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.86 -> **0.86** | 16 B | $0.27 | shown | NATIVE_PASS 320/320 |
| `ct_base32_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.62 -> **1.62** | 8 B | $0.29 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 2.88 -> **2.88** | 8 B | $0.41 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.96 -> **1.96** | 8 B | $0.01 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.26 -> **0.26** | 112 B | $0.01 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.26 | — | not_run |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.22 | — | not_run |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.54 -> **1.54** | 8 B | $0.32 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 2.38 -> **2.38** | 8 B | $0.33 | shown | NATIVE_PASS 370/370 |
| `ct_base64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 2.33 -> **2.33** | 4 B | $0.26 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 3.00 -> **3.00** | 4 B | $0.51 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 1.88 -> **1.88** | 4 B | $0.02 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.02 | — | not_run |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.21 | — | not_run |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.13 -> **0.13** | 384 B | $0.21 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 3.00 -> **3.00** | 4 B | $0.19 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.75 -> **2.75** | 4 B | $0.22 | shown | NATIVE_PASS 333/333 |
| `ebpf` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.06 -> **0.06** | 520 B | $0.30 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.42 -> **0.42** | 571 B | $0.46 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (prover_fast_fail) | 5 | — | — | $0.03 | — | not_run |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.34 -> **0.34** | 536 B | $0.02 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.05 -> **0.05** | 457 B | $0.18 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.28 -> **0.28** | 827 B | $0.26 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.08 -> **0.08** | 280 B | $0.24 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.27 -> **0.27** | 403 B | $0.46 | shown | NATIVE_PASS 7/7 |
| `sha256_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.05 -> **1.05** | 256 B | $0.60 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 4.83 -> **4.83** | 256 B | $0.81 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.05 -> **1.05** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 4.34 -> **4.34** | 256 B | $0.02 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.31 | — | not_run |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.44 | — | not_run |
| `sha256_4way` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.20 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.05 -> **1.05** | 256 B | $0.43 | shown | NATIVE_PASS 264/264 |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $1.02 | — | not_run |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.52 | — | not_run |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.79 -> **1.79** | 4 B | $0.03 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.26 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.42 | — | not_run |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 2.12 -> **2.12** | 4 B | $0.66 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 3.25 -> **3.25** | 4 B | $0.75 | shown | NATIVE_PASS 1426/1426 |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.21 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.51 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.03 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.02 | — | not_run |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.14 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.25 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.34 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.38 | shown | NATIVE_PASS (105 tests) |
| `verifier_x86_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.06 -> **0.06** | 160 B | $0.46 | shown | fail |
| `verifier_x86_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.52 -> **0.52** | 144 B | $0.46 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.05 | — | not_run |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.52 -> **0.52** | 144 B | $0.03 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.42 | — | not_run |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.40 | — | not_run |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.06 -> **0.06** | 256 B | $0.67 | shown | fail |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $1.21 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 104 |
| `compile_or_parse_error` | 50 |
| `reg_alloc_no_free_reg` | 45 |
| `arith_need_compare` | 22 |
| `other` | 18 |
| `spec_need_open` | 15 |
| `unsupported_spec_or_hl` | 14 |
| `concrete_counterexample` | 13 |
| `prover_fast_fail` | 9 |
| `stack_budget_exceeded` | 3 |
| `output_token_limit` | 2 |
| `word_vector_rule` | 1 |

## Before vs. After Comparison (`hl-default-v32-fast` -> `hl-default-v33-fast`)

The first table compares totals over the 88 cells that both runs have (the same task, model, target, and arm); each cell was run once in each run, so a difference in one cell may be chance. The second table sets each such cell of the two runs side by side.

| Metric (over the 88 shared cells) | `hl-default-v32-fast` | `hl-default-v33-fast` | Delta |
| --- | --- | --- | --- |
| Strict passes | 38/88 | 46/88 | +8 |
| Total rounds | 297 | 342 | +45 |
| Total API spend (USD) | $23.25 | $31.85 | $+8.60 |
| Failing rounds: `api_error` | 19 | 0 | -19 |
| Failing rounds: `arith_need_compare` | 17 | 22 | +5 |
| Failing rounds: `arith_need_entail` | 95 | 104 | +9 |
| Failing rounds: `compile_or_parse_error` | 36 | 50 | +14 |
| Failing rounds: `concrete_counterexample` | 6 | 13 | +7 |
| Failing rounds: `other` | 15 | 18 | +3 |
| Failing rounds: `output_token_limit` | 0 | 2 | +2 |
| Failing rounds: `prover_fast_fail` | 5 | 9 | +4 |
| Failing rounds: `reg_alloc_no_free_reg` | 37 | 45 | +8 |
| Failing rounds: `spec_need_open` | 10 | 15 | +5 |
| Failing rounds: `stack_budget_exceeded` | 9 | 3 | -6 |
| Failing rounds: `trace_refusal` | 2 | 0 | -2 |
| Failing rounds: `unsupported_spec_or_hl` | 7 | 14 | +7 |
| Failing rounds: `word_vector_rule` | 1 | 1 | +0 |

| Task | Model | Target | Arm | `hl-default-v32-fast` | `hl-default-v33-fast` |
| --- | --- | --- | --- | --- | --- |
| `aes128_ctr64` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL ($0.00) | FAIL ($0.88) |
| `aes128_ctr64` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL ($0.00) | FAIL ($0.82) |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.04) | FAIL ($0.04) |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.05) | FAIL ($0.05) |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.54) | FAIL ($0.39) |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.46) | FAIL ($0.43) |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R5, $0.84) | PASS (R5, $0.80) |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | FAIL ($0.90) | FAIL ($0.67) |
| `aes128_encrypt` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL ($0.44) | FAIL ($0.79) |
| `aes128_encrypt` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL ($0.00) | FAIL ($0.70) |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | FAIL ($0.03) |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.04) | FAIL ($0.03) |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.26) | FAIL ($0.35) |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.50) | FAIL ($0.36) |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.40) | PASS (R3, $0.54) |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, $0.56) | PASS (R3, $0.61) |
| `aes128_gcm` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL ($0.50) | FAIL ($1.13) |
| `aes128_gcm` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL ($0.00) | FAIL ($0.85) |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.04) | FAIL ($0.05) |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.04) | FAIL ($0.07) |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.63) | FAIL ($0.45) |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.62) | FAIL ($0.61) |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL ($1.27) | FAIL ($1.20) |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | FAIL ($1.00) | FAIL ($1.11) |
| `aes_sbox16` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL ($0.46) | PASS (R3, $0.18) |
| `aes_sbox16` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL ($0.42) | PASS (R2, $0.19) |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.02) | FAIL ($0.02) |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.02) | FAIL ($0.02) |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.13) | FAIL ($0.25) |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, $0.24) | PASS (R5, $0.23) |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.23) | PASS (R2, $0.23) |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, $0.34) | PASS (R2, $0.27) |
| `ct_base32_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL ($0.29) | PASS (R1, $0.29) |
| `ct_base32_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL ($0.27) | PASS (R4, $0.41) |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, $0.01) | PASS (R4, $0.01) |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, $0.01) | PASS (R4, $0.01) |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.19) | FAIL ($0.26) |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.28) | FAIL ($0.22) |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R4, $0.32) | PASS (R4, $0.32) |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, $0.33) | PASS (R3, $0.33) |
| `ct_base64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, $0.14) | PASS (R2, $0.26) |
| `ct_base64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, $0.31) | PASS (R3, $0.51) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, $0.01) | PASS (R5, $0.02) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.01) | FAIL ($0.02) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.16) | FAIL ($0.21) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R5, $0.20) | PASS (R4, $0.21) |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.17) | PASS (R1, $0.19) |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, $0.22) | PASS (R1, $0.22) |
| `ebpf` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL ($0.28) | PASS (R1, $0.30) |
| `ebpf` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL ($0.00) | PASS (R4, $0.46) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | FAIL ($0.03) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, $0.02) | PASS (R4, $0.02) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, $0.33) | PASS (R3, $0.18) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.24) | PASS (R4, $0.26) |
| `ebpf` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.24) | PASS (R1, $0.24) |
| `ebpf` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, $0.28) | PASS (R3, $0.46) |
| `sha256_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, $0.20) | PASS (R3, $0.60) |
| `sha256_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL ($0.32) | PASS (R5, $0.81) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.02) | PASS (R2, $0.02) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.31) | FAIL ($0.31) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, $0.15) | FAIL ($0.44) |
| `sha256_4way` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.20) | PASS (R1, $0.20) |
| `sha256_4way` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.35) | PASS (R2, $0.43) |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL ($0.00) | FAIL ($1.02) |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL ($0.00) | FAIL ($0.52) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, $0.02) | PASS (R4, $0.03) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.02) | FAIL ($0.02) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.38) | FAIL ($0.26) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.29) | FAIL ($0.42) |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL ($0.81) | PASS (R4, $0.66) |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, $0.74) | PASS (R5, $0.75) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL ($0.34) | PASS (R3, $0.21) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, $0.38) | PASS (R2, $0.51) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.02) | FAIL ($0.03) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.03) | FAIL ($0.02) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, $0.13) | PASS (R2, $0.14) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, $0.31) | PASS (R4, $0.25) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.35) | PASS (R2, $0.34) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.39) | PASS (R2, $0.38) |
| `verifier_x86_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL ($0.00) | PASS (R2, $0.46) |
| `verifier_x86_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, $0.24) | PASS (R1, $0.46) |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.04) | FAIL ($0.05) |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.03) | PASS (R3, $0.03) |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.55) | FAIL ($0.42) |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, $0.26) | FAIL ($0.40) |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.31) | PASS (R3, $0.67) |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, $0.70) | FAIL ($1.21) |
