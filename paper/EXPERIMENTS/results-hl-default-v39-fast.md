# Results: Pre-Registered Cold-Room Suite `hl-default-v39-fast`

- **Pre-registration commit:** `a21f0ad21412472dceb3d9e86671ce54fbab3a93`
- **Finished (UTC):** `2026-12-05T07:35:59Z`
- **Strict pass rate:** **47/140** finished cells
- **Independent second verifier (`ode-verify2`):** **47/47** passing cells dual-verified
- **Real-silicon native harness:** **47/47** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **47/140** finished cells
- **Total rounds / API spend:** 535 rounds, **$23.72** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.04 | — | not_run |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.41 | — | not_run |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.35 | — | not_run |
| `aes128_ctr64` | `openai/gpt-6.2-sol` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.28 | — | not_run |
| `aes128_ctr64` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.29 | shown | NATIVE_PASS 36/36 |
| `aes128_ctr64` | `qwen/qwen4-max` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.34 | — | not_run |
| `aes128_ctr64` | `qwen/qwen4-max` | `x86_64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `aes128_ctr64` | `x-ai/grok-4.7` | `arm64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `aes128_ctr64` | `x-ai/grok-4.7` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.15 | — | not_run |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (trace_refusal) | 5 | — | — | $0.03 | — | not_run |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.39 | — | not_run |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (place_error) | 5 | — | — | $0.30 | — | not_run |
| `aes128_encrypt` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.25 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.18 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.23 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `qwen/qwen4-max` | `x86_64` | `ode` | FAIL (other) | 5 | — | — | $0.32 | — | not_run |
| `aes128_encrypt` | `x-ai/grok-4.7` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.18 | — | not_run |
| `aes128_encrypt` | `x-ai/grok-4.7` | `x86_64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (other) | 5 | — | — | $0.04 | — | not_run |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.50 | — | not_run |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.48 | — | not_run |
| `aes128_gcm` | `openai/gpt-6.2-sol` | `arm64` | `ode` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $0.42 | — | not_run |
| `aes128_gcm` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.42 | — | not_run |
| `aes128_gcm` | `qwen/qwen4-max` | `arm64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `aes128_gcm` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.57 | shown | NATIVE_PASS 39/39 |
| `aes128_gcm` | `x-ai/grok-4.7` | `arm64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `aes128_gcm` | `x-ai/grok-4.7` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.13 | — | not_run |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.02 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.14 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.25 | — | not_run |
| `aes_sbox16` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.09 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.09 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.14 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.11 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `x-ai/grok-4.7` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.21 | — | not_run |
| `aes_sbox16` | `x-ai/grok-4.7` | `x86_64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `chacha20_poly1305` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.05 | — | not_run |
| `chacha20_poly1305` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.06 | — | not_run |
| `chacha20_poly1305` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $0.39 | — | not_run |
| `chacha20_poly1305` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (prover_fact_cap) | 5 | — | — | $0.50 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.61 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.62 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `arm64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `x86_64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `chacha20_poly1305` | `x-ai/grok-4.7` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.14 | — | not_run |
| `chacha20_poly1305` | `x-ai/grok-4.7` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.13 | — | not_run |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.01 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.15 | — | not_run |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.16 | — | not_run |
| `ct_base32_decode` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.13 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.16 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.15 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.23 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `x-ai/grok-4.7` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.14 | — | not_run |
| `ct_base32_decode` | `x-ai/grok-4.7` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.16 | — | not_run |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.01 | — | not_run |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.23 | — | not_run |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.15 | — | not_run |
| `ct_base64_decode` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.06 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.08 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.18 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.09 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `x-ai/grok-4.7` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.18 | — | not_run |
| `ct_base64_decode` | `x-ai/grok-4.7` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.18 | — | not_run |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.03 | — | not_run |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (prover_fast_fail) | 5 | — | — | $0.03 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.18 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.17 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.13 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.15 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.13 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.21 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `x-ai/grok-4.7` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.16 | — | not_run |
| `ebpf` | `x-ai/grok-4.7` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.15 | — | not_run |
| `poly1305_mac` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `poly1305_mac` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.05 | — | not_run |
| `poly1305_mac` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.39 | — | not_run |
| `poly1305_mac` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.37 | — | not_run |
| `poly1305_mac` | `openai/gpt-6.2-sol` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.46 | — | not_run |
| `poly1305_mac` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.43 | — | not_run |
| `poly1305_mac` | `qwen/qwen4-max` | `arm64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `poly1305_mac` | `qwen/qwen4-max` | `x86_64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `poly1305_mac` | `x-ai/grok-4.7` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.19 | — | not_run |
| `poly1305_mac` | `x-ai/grok-4.7` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.16 | — | not_run |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.06 -> **1.06** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.02 | — | not_run |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.06 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.27 | — | not_run |
| `sha256_4way` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.07 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.05 -> **1.05** | 256 B | $0.13 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.16 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 4.82 -> **4.82** | 256 B | $0.19 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `x-ai/grok-4.7` | `arm64` | `ode` | FAIL (api_error) | 2 | — | — | $0.09 | — | not_run |
| `sha256_4way` | `x-ai/grok-4.7` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.16 | — | not_run |
| `siphash24` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (other) | 5 | — | — | $0.03 | — | not_run |
| `siphash24` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `siphash24` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.16 | — | not_run |
| `siphash24` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.18 | — | not_run |
| `siphash24` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.62 -> **1.62** | 8 B | $0.11 | shown | NATIVE_PASS 147/147 |
| `siphash24` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 1.62 -> **1.62** | 8 B | $0.15 | shown | NATIVE_PASS 147/147 |
| `siphash24` | `qwen/qwen4-max` | `arm64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.30 | — | not_run |
| `siphash24` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 1.62 -> **1.62** | 8 B | $0.22 | shown | NATIVE_PASS 147/147 |
| `siphash24` | `x-ai/grok-4.7` | `arm64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `siphash24` | `x-ai/grok-4.7` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.15 | — | not_run |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (place_error) | 5 | — | — | $0.03 | — | not_run |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.02 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.29 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.29 | — | not_run |
| `verifier_arm64_decode` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.30 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | FAIL (place_error) | 5 | — | — | $0.27 | — | not_run |
| `verifier_arm64_decode` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.20 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.31 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `x-ai/grok-4.7` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.22 | — | not_run |
| `verifier_arm64_decode` | `x-ai/grok-4.7` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.31 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.03 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.02 | — | not_run |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.22 | — | not_run |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.18 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.07 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.09 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.12 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.20 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `x-ai/grok-4.7` | `arm64` | `ode` | FAIL (api_error) | 4 | — | — | $0.08 | — | not_run |
| `verifier_farkas_arena` | `x-ai/grok-4.7` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.09 | — | not_run |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.04 | — | not_run |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.43 | — | not_run |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.39 | — | not_run |
| `verifier_x86_decode` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.10 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.33 | — | not_run |
| `verifier_x86_decode` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.16 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.54 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `x-ai/grok-4.7` | `arm64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `verifier_x86_decode` | `x-ai/grok-4.7` | `x86_64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `compile_or_parse_error` | 172 |
| `arith_need_entail` | 109 |
| `reg_alloc_no_free_reg` | 53 |
| `spec_need_open` | 36 |
| `arith_need_compare` | 21 |
| `stack_budget_exceeded` | 18 |
| `concrete_counterexample` | 16 |
| `api_error` | 15 |
| `other` | 15 |
| `unsupported_spec_or_hl` | 10 |
| `prover_fact_cap` | 8 |
| `place_error` | 6 |
| `prover_fast_fail` | 4 |
| `trace_refusal` | 2 |
| `word_vector_rule` | 2 |
| `spec_depth_limit` | 1 |
