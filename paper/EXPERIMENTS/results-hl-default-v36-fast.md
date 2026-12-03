# Results: Pre-Registered Cold-Room Suite `hl-default-v36-fast`

- **Pre-registration commit:** `a3cd86ffcf8d460d98944cc420ee340e641a7da5`
- **Finished (UTC):** `2026-12-03T16:41:23Z`
- **Strict pass rate:** **56/104** finished cells
- **Independent second verifier (`ode-verify2`):** **56/56** passing cells dual-verified
- **Real-silicon native harness:** **56/56** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **56/104** finished cells
- **Total rounds / API spend:** 401 rounds, **$37.23** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `aes128_ctr64` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 0.99 -> **0.99** | 64 B | $0.65 | shown | NATIVE_PASS 36/36 |
| `aes128_ctr64` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (other) | 5 | — | — | $0.77 | — | not_run |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (prover_fast_fail) | 5 | — | — | $0.03 | — | not_run |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.03 | — | not_run |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.33 | — | not_run |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (word_vector_rule) | 5 | — | — | $0.42 | — | not_run |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.87 -> **0.87** | 64 B | $0.58 | shown | NATIVE_PASS 36/36 |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 1.08 -> **1.08** | 64 B | $0.71 | shown | NATIVE_PASS 36/36 |
| `aes128_encrypt` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.73 -> **0.73** | 8 B | $0.73 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 0.06 -> **0.06** | 152 B | $0.57 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.04 | — | not_run |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.27 | — | not_run |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.24 | — | not_run |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.86 -> **0.86** | 16 B | $0.40 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.54 -> **1.54** | 16 B | $0.43 | shown | NATIVE_PASS 68/68 |
| `aes128_gcm` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $1.11 | — | not_run |
| `aes128_gcm` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.61 | — | not_run |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.05 | — | not_run |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.07 | — | not_run |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.44 | — | not_run |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.45 | — | not_run |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $1.10 | — | not_run |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 2.42 -> **2.42** | 48 B | $1.17 | shown | NATIVE_PASS 39/39 |
| `aes_sbox16` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.67 -> **0.67** | 16 B | $0.43 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.60 | — | not_run |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (other) | 5 | — | — | $0.02 | — | not_run |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 0.88 -> **0.88** | 16 B | $0.02 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.67 -> **0.67** | 16 B | $0.08 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.92 -> **0.92** | 16 B | $0.11 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.64 -> **0.64** | 16 B | $0.24 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.86 -> **0.86** | 16 B | $0.30 | shown | NATIVE_PASS 320/320 |
| `chacha20_poly1305` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $1.36 | — | not_run |
| `chacha20_poly1305` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $1.04 | — | not_run |
| `chacha20_poly1305` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.04 | — | not_run |
| `chacha20_poly1305` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (word_vector_rule) | 5 | — | — | $0.05 | — | not_run |
| `chacha20_poly1305` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (other) | 5 | — | — | $0.52 | — | not_run |
| `chacha20_poly1305` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.40 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $1.14 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | FAIL (prover_fast_fail) | 5 | — | — | $1.41 | — | not_run |
| `ct_base32_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.07 -> **1.07** | 16 B | $0.30 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.39 | — | not_run |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.02 | — | not_run |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 0.28 -> **0.28** | 72 B | $0.02 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.15 | — | not_run |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (other) | 5 | — | — | $0.19 | — | not_run |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.60 -> **1.60** | 8 B | $0.28 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 2.12 -> **2.12** | 8 B | $0.34 | shown | NATIVE_PASS 370/370 |
| `ct_base64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 3.17 -> **3.17** | 4 B | $0.20 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 3.75 -> **3.75** | 4 B | $0.38 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.12 -> **1.12** | 8 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 2.00 -> **2.00** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.19 | — | not_run |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (other) | 5 | — | — | $0.28 | — | not_run |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.38 -> **2.38** | 4 B | $0.19 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 3.00 -> **3.00** | 4 B | $0.23 | shown | NATIVE_PASS 333/333 |
| `ebpf` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.06 -> **0.06** | 513 B | $0.60 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.37 -> **0.37** | 555 B | $0.21 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.05 -> **0.05** | 520 B | $0.02 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.05 -> **0.05** | 520 B | $0.15 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.32 -> **0.32** | 547 B | $0.18 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.06 -> **0.06** | 378 B | $0.25 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.25 -> **0.25** | 416 B | $0.28 | shown | NATIVE_PASS 7/7 |
| `poly1305_mac` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (prover_fast_fail) | 5 | — | — | $0.70 | — | not_run |
| `poly1305_mac` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (prover_fast_fail) | 5 | — | — | $1.00 | — | not_run |
| `poly1305_mac` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.04 | — | not_run |
| `poly1305_mac` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `poly1305_mac` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.38 | — | not_run |
| `poly1305_mac` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.35 | — | not_run |
| `poly1305_mac` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.69 | shown | NATIVE_PASS 69/69 |
| `poly1305_mac` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.99 | — | not_run |
| `sha256_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.05 -> **1.05** | 256 B | $0.44 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.60 | — | not_run |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.06 -> **1.06** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.03 | — | not_run |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.03 -> **1.03** | 256 B | $0.17 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 1.17 -> **1.17** | 256 B | $0.31 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.20 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.05 -> **1.05** | 256 B | $0.43 | shown | NATIVE_PASS 264/264 |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.52 | — | not_run |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 2.75 -> **2.75** | 4 B | $0.51 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 1.79 -> **1.79** | 4 B | $0.03 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.26 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.23 | — | not_run |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 2.12 -> **2.12** | 4 B | $0.65 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.25 -> **0.25** | 56 B | $0.80 | shown | NATIVE_PASS 1426/1426 |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.49 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.45 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.03 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.03 | — | not_run |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.10 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.11 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.34 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.39 | shown | NATIVE_PASS (105 tests) |
| `verifier_x86_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.04 -> **0.04** | 320 B | $0.22 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.57 -> **0.57** | 152 B | $0.22 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.05 -> **0.05** | 320 B | $0.03 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 0.56 -> **0.56** | 200 B | $0.04 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 0.07 -> **0.07** | 160 B | $0.31 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.58 -> **0.58** | 128 B | $0.16 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.06 -> **0.06** | 256 B | $0.51 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.41 -> **0.41** | 152 B | $0.55 | shown | NATIVE_PASS 127/127 |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 108 |
| `compile_or_parse_error` | 68 |
| `reg_alloc_no_free_reg` | 66 |
| `other` | 23 |
| `concrete_counterexample` | 19 |
| `arith_need_compare` | 15 |
| `stack_budget_exceeded` | 12 |
| `spec_need_open` | 10 |
| `unsupported_spec_or_hl` | 8 |
| `prover_fast_fail` | 6 |
| `word_vector_rule` | 4 |
| `output_token_limit` | 3 |
| `calling_syntax_error` | 2 |
| `output_token_limit_partial` | 1 |
