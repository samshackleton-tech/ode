# Results: Pre-Registered Cold-Room Suite `hl-experienced-v3-fast`

- **Pre-registration commit:** `2a50592f49d97618e81a3961e65826f8520cca9e`
- **Finished (UTC):** `2026-12-05T09:14:16Z`
- **Strict pass rate:** **47/84** finished cells
- **Independent second verifier (`ode-verify2`):** **47/47** passing cells dual-verified
- **Real-silicon native harness:** **47/47** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **47/84** finished cells
- **Total rounds / API spend:** 304 rounds, **$17.33** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.05 | — | not_run |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.04 | — | not_run |
| `aes128_ctr64` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.23 | shown | NATIVE_PASS 36/36 |
| `aes128_ctr64` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | FAIL (other) | 5 | — | — | $0.28 | — | not_run |
| `aes128_ctr64` | `qwen/qwen4-max` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.48 | — | not_run |
| `aes128_ctr64` | `qwen/qwen4-max` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.43 | — | not_run |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `aes128_encrypt` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.16 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.26 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `qwen/qwen4-max` | `arm64` | `ode` | FAIL (other) | 5 | — | — | $0.42 | — | not_run |
| `aes128_encrypt` | `qwen/qwen4-max` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.54 | — | not_run |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.08 | — | not_run |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.05 | — | not_run |
| `aes128_gcm` | `openai/gpt-6.2-sol` | `arm64` | `ode` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.39 | — | not_run |
| `aes128_gcm` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.35 | shown | NATIVE_PASS 39/39 |
| `aes128_gcm` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.62 | shown | NATIVE_PASS 39/39 |
| `aes128_gcm` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.65 | shown | NATIVE_PASS 39/39 |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $0.02 | — | not_run |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.01 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.14 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.13 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.10 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.12 | shown | NATIVE_PASS 320/320 |
| `chacha20_poly1305` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.05 | — | not_run |
| `chacha20_poly1305` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (prover_fact_cap) | 5 | — | — | $0.05 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `arm64` | `ode` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $0.70 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.71 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `arm64` | `ode` | FAIL (place_error) | 5 | — | — | $0.47 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `x86_64` | `ode` | FAIL (spec_depth_limit) | 5 | — | — | $0.61 | — | not_run |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.01 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `ct_base32_decode` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.17 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 4.00 -> **4.00** | 1 B | $0.19 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.14 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.20 | shown | NATIVE_PASS 370/370 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.10 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.11 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.15 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.14 | shown | NATIVE_PASS 333/333 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.02 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.03 | — | not_run |
| `ebpf` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.11 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.11 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.26 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.31 | shown | NATIVE_PASS 7/7 |
| `poly1305_mac` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.04 | — | not_run |
| `poly1305_mac` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `poly1305_mac` | `openai/gpt-6.2-sol` | `arm64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.48 | — | not_run |
| `poly1305_mac` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.43 | — | not_run |
| `poly1305_mac` | `qwen/qwen4-max` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.45 | — | not_run |
| `poly1305_mac` | `qwen/qwen4-max` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.73 | — | not_run |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.06 -> **1.06** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 4.33 -> **4.33** | 256 B | $0.03 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.08 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.05 -> **1.05** | 256 B | $0.15 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.22 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 3.85 -> **3.85** | 256 B | $0.34 | shown | NATIVE_PASS 264/264 |
| `siphash24` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 2.38 -> **2.38** | 8 B | $0.03 | shown | NATIVE_PASS 147/147 |
| `siphash24` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.04 | — | not_run |
| `siphash24` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.62 -> **1.62** | 8 B | $0.15 | shown | NATIVE_PASS 147/147 |
| `siphash24` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 1.00 -> **1.00** | 8 B | $0.16 | shown | NATIVE_PASS 147/147 |
| `siphash24` | `qwen/qwen4-max` | `arm64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.21 | — | not_run |
| `siphash24` | `qwen/qwen4-max` | `x86_64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.35 | — | not_run |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.03 | — | not_run |
| `verifier_arm64_decode` | `openai/gpt-6.2-sol` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.27 | — | not_run |
| `verifier_arm64_decode` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.33 | — | not_run |
| `verifier_arm64_decode` | `qwen/qwen4-max` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.34 | — | not_run |
| `verifier_arm64_decode` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.46 | shown | NATIVE_PASS 1426/1426 |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (other) | 5 | — | — | $0.02 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.03 | — | not_run |
| `verifier_farkas_arena` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.10 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.12 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.10 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.48 | shown | NATIVE_PASS (105 tests) |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.02 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.04 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.00 -> **0.00** | 256 B | $0.18 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.20 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.10 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `qwen/qwen4-max` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.25 | shown | NATIVE_PASS 127/127 |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 88 |
| `compile_or_parse_error` | 42 |
| `reg_alloc_no_free_reg` | 37 |
| `spec_need_open` | 35 |
| `arith_need_compare` | 16 |
| `other` | 11 |
| `unsupported_spec_or_hl` | 7 |
| `stack_budget_exceeded` | 4 |
| `concrete_counterexample` | 3 |
| `place_error` | 3 |
| `prover_fact_cap` | 3 |
| `spec_depth_limit` | 3 |
| `trace_refusal` | 3 |
| `prover_fast_fail` | 1 |
| `word_vector_rule` | 1 |
