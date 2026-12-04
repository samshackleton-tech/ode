# Results: Pre-Registered Cold-Room Suite `hl-default-v37-fast`

- **Pre-registration commit:** `91e91d4c0699e15f0f13b0f19526189f162dde28`
- **Finished (UTC):** `2026-12-04T09:46:50Z`
- **Strict pass rate:** **41/78** finished cells
- **Independent second verifier (`ode-verify2`):** **41/41** passing cells dual-verified
- **Real-silicon native harness:** **41/41** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **41/78** finished cells
- **Total rounds / API spend:** 309 rounds, **$24.55** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (other) | 5 | — | — | $0.04 | — | not_run |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.48 | — | not_run |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.35 | — | not_run |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 0.96 -> **0.96** | 64 B | $0.81 | shown | NATIVE_PASS 36/36 |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.88 | shown | NATIVE_PASS 36/36 |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (prover_fast_fail) | 5 | — | — | $0.03 | — | not_run |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.03 | — | not_run |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.27 | — | not_run |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.30 | — | not_run |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.39 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.57 | shown | NATIVE_PASS 68/68 |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.05 | — | not_run |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.04 | — | not_run |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.46 | — | not_run |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.44 | — | not_run |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $1.20 | — | not_run |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 2.41 -> **2.41** | 48 B | $0.89 | shown | NATIVE_PASS 39/39 |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.02 | — | not_run |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.67 -> **0.67** | 16 B | $0.11 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.16 | — | not_run |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.67 -> **0.67** | 16 B | $0.25 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.86 -> **0.86** | 16 B | $0.30 | shown | NATIVE_PASS 320/320 |
| `chacha20_poly1305` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.06 | — | not_run |
| `chacha20_poly1305` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (prover_fact_cap) | 5 | — | — | $0.05 | — | not_run |
| `chacha20_poly1305` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.48 | — | not_run |
| `chacha20_poly1305` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.45 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R4, best R4) | 4 | — | — | $1.25 | shown | NATIVE_PASS 54/54 |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | FAIL (other) | 5 | — | — | $1.56 | — | not_run |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.01 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.01 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.12 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $0.18 | — | not_run |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.31 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.34 | shown | NATIVE_PASS 370/370 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.08 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (other) | 5 | — | — | $0.20 | — | not_run |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.20 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.22 | shown | NATIVE_PASS 333/333 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.02 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.03 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.11 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.13 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.24 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.27 | shown | NATIVE_PASS 7/7 |
| `poly1305_mac` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (other) | 5 | — | — | $0.03 | — | not_run |
| `poly1305_mac` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `poly1305_mac` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (other) | 5 | — | — | $0.43 | — | not_run |
| `poly1305_mac` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.43 | — | not_run |
| `poly1305_mac` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $1.00 | — | not_run |
| `poly1305_mac` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.97 | — | not_run |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.05 -> **1.05** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.06 -> **1.06** | 256 B | $0.17 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 0.99 -> **0.99** | 256 B | $0.81 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.20 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.05 -> **1.05** | 256 B | $0.36 | shown | NATIVE_PASS 264/264 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.03 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.20 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.23 | — | not_run |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.72 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.88 | shown | NATIVE_PASS 1426/1426 |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.02 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.02 | — | not_run |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.15 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.14 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.33 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.39 | shown | NATIVE_PASS (105 tests) |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.03 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.04 | — | not_run |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.14 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.32 | — | not_run |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.50 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | — | — | $1.44 | shown | NATIVE_PASS 127/127 |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 73 |
| `compile_or_parse_error` | 68 |
| `reg_alloc_no_free_reg` | 39 |
| `spec_need_open` | 25 |
| `other` | 16 |
| `stack_budget_exceeded` | 12 |
| `concrete_counterexample` | 10 |
| `arith_need_compare` | 9 |
| `prover_fact_cap` | 8 |
| `unsupported_spec_or_hl` | 6 |
| `prover_fast_fail` | 2 |

## Before vs. After Comparison (`hl-default-v36-fast` -> `hl-default-v37-fast`)

The first table compares totals over the 78 cells that both runs have (the same task, model, target, and arm); each cell was run once in each run, so a difference in one cell may be chance. The second table sets each such cell of the two runs side by side.

| Metric (over the 78 shared cells) | `hl-default-v36-fast` | `hl-default-v37-fast` | Delta |
| --- | --- | --- | --- |
| Strict passes | 41/78 | 41/78 | +0 |
| Total rounds | 303 | 309 | +6 |
| Total API spend (USD) | $22.17 | $24.55 | $+2.38 |
| Failing rounds: `arith_need_compare` | 12 | 9 | -3 |
| Failing rounds: `arith_need_entail` | 87 | 73 | -14 |
| Failing rounds: `calling_syntax_error` | 1 | 0 | -1 |
| Failing rounds: `compile_or_parse_error` | 45 | 68 | +23 |
| Failing rounds: `concrete_counterexample` | 18 | 10 | -8 |
| Failing rounds: `other` | 18 | 16 | -2 |
| Failing rounds: `prover_fact_cap` | 0 | 8 | +8 |
| Failing rounds: `prover_fast_fail` | 4 | 2 | -2 |
| Failing rounds: `reg_alloc_no_free_reg` | 51 | 39 | -12 |
| Failing rounds: `spec_need_open` | 7 | 25 | +18 |
| Failing rounds: `stack_budget_exceeded` | 10 | 12 | +2 |
| Failing rounds: `unsupported_spec_or_hl` | 5 | 6 | +1 |
| Failing rounds: `word_vector_rule` | 4 | 0 | -4 |

| Task | Model | Target | Arm | `hl-default-v36-fast` | `hl-default-v37-fast` |
| --- | --- | --- | --- | --- | --- |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | FAIL ($0.04) |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.03) | FAIL ($0.04) |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.33) | FAIL ($0.48) |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.42) | FAIL ($0.35) |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, $0.58) | PASS (R5, $0.81) |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, $0.71) | PASS (R5, $0.88) |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.04) | FAIL ($0.03) |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.04) | FAIL ($0.03) |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.27) | FAIL ($0.27) |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.24) | FAIL ($0.30) |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.40) | PASS (R2, $0.39) |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.43) | PASS (R3, $0.57) |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.05) | FAIL ($0.05) |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.07) | FAIL ($0.04) |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.44) | FAIL ($0.46) |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.45) | FAIL ($0.44) |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL ($1.10) | FAIL ($1.20) |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R5, $1.17) | PASS (R4, $0.89) |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.02) | FAIL ($0.02) |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R5, $0.02) | FAIL ($0.02) |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, $0.08) | PASS (R4, $0.11) |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, $0.11) | FAIL ($0.16) |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.24) | PASS (R2, $0.25) |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.30) | PASS (R2, $0.30) |
| `chacha20_poly1305` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.04) | FAIL ($0.06) |
| `chacha20_poly1305` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.05) | FAIL ($0.05) |
| `chacha20_poly1305` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.52) | FAIL ($0.48) |
| `chacha20_poly1305` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.40) | FAIL ($0.45) |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL ($1.14) | PASS (R4, $1.25) |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | FAIL ($1.41) | FAIL ($1.56) |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.02) | PASS (R4, $0.01) |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R5, $0.02) | PASS (R2, $0.01) |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.15) | PASS (R4, $0.12) |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.19) | FAIL ($0.18) |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, $0.28) | PASS (R3, $0.31) |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, $0.34) | PASS (R3, $0.34) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, $0.01) | PASS (R5, $0.01) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.01) | PASS (R2, $0.01) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.19) | PASS (R5, $0.08) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.28) | FAIL ($0.20) |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.19) | PASS (R1, $0.20) |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, $0.23) | PASS (R1, $0.22) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, $0.02) | PASS (R3, $0.02) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.03) | PASS (R4, $0.03) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, $0.15) | PASS (R2, $0.11) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, $0.18) | PASS (R2, $0.13) |
| `ebpf` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.25) | PASS (R1, $0.24) |
| `ebpf` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, $0.28) | PASS (R1, $0.27) |
| `poly1305_mac` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.04) | FAIL ($0.03) |
| `poly1305_mac` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.03) | FAIL ($0.04) |
| `poly1305_mac` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.38) | FAIL ($0.43) |
| `poly1305_mac` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.35) | FAIL ($0.43) |
| `poly1305_mac` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, $0.69) | FAIL ($1.00) |
| `poly1305_mac` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | FAIL ($0.99) | FAIL ($0.97) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, $0.01) | PASS (R1, $0.01) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.03) | FAIL ($0.03) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R3, $0.17) | PASS (R3, $0.17) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R5, $0.31) | PASS (R5, $0.81) |
| `sha256_4way` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.20) | PASS (R1, $0.20) |
| `sha256_4way` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.43) | PASS (R2, $0.36) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R5, $0.03) | PASS (R5, $0.03) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.03) | FAIL ($0.03) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.26) | FAIL ($0.20) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.23) | FAIL ($0.23) |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R4, $0.65) | PASS (R5, $0.72) |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, $0.80) | PASS (R5, $0.88) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | FAIL ($0.02) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.03) | FAIL ($0.02) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, $0.10) | PASS (R4, $0.15) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, $0.11) | PASS (R3, $0.14) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.34) | PASS (R2, $0.33) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.39) | PASS (R2, $0.39) |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, $0.03) | PASS (R3, $0.03) |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R5, $0.04) | FAIL ($0.04) |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, $0.31) | PASS (R2, $0.14) |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, $0.16) | FAIL ($0.32) |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.51) | PASS (R2, $0.50) |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.55) | PASS (R5, $1.44) |
