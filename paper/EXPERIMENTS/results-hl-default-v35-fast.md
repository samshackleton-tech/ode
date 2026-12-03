# Results: Pre-Registered Cold-Room Suite `hl-default-v35-fast`

- **Pre-registration commit:** `14b3fc9257d743915a8a38994c8f5d935e8ac058`
- **Finished (UTC):** `2026-12-03T11:33:29Z`
- **Strict pass rate:** **49/96** finished cells
- **Independent second verifier (`ode-verify2`):** **49/49** passing cells dual-verified
- **Real-silicon native harness:** **49/49** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **49/96** finished cells
- **Total rounds / API spend:** 374 rounds, **$34.98** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `aes128_ctr64` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.78 | — | not_run |
| `aes128_ctr64` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.84 | — | not_run |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.04 | — | not_run |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.40 | — | not_run |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.45 | — | not_run |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL (other) | 5 | — | — | $0.94 | — | not_run |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 1.05 -> **1.05** | 64 B | $0.93 | shown | NATIVE_PASS 36/36 |
| `aes128_encrypt` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.94 -> **0.94** | 16 B | $0.37 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 0.06 -> **0.06** | 160 B | $0.46 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (trace_refusal) | 5 | — | — | $0.04 | — | not_run |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.20 | — | not_run |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 1.92 -> **1.92** | 16 B | $0.32 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.88 -> **0.88** | 16 B | $0.49 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.06 -> **0.06** | 152 B | $0.58 | shown | NATIVE_PASS 68/68 |
| `aes128_gcm` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 2.35 -> **2.35** | 48 B | $1.08 | shown | NATIVE_PASS 39/39 |
| `aes128_gcm` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $1.21 | — | not_run |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.07 | — | not_run |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.07 | — | not_run |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.44 | — | not_run |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.39 | — | not_run |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL (other) | 5 | — | — | $1.17 | — | not_run |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $1.08 | — | not_run |
| `aes_sbox16` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.17 -> **1.17** | 1 B | $0.23 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.86 -> **0.86** | 16 B | $0.37 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.64 -> **0.64** | 16 B | $0.01 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 0.64 -> **0.64** | 16 B | $0.15 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 1.00 -> **1.00** | 16 B | $0.13 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.67 -> **0.67** | 16 B | $0.25 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.86 -> **0.86** | 16 B | $0.27 | shown | NATIVE_PASS 320/320 |
| `ct_base32_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $0.50 | — | not_run |
| `ct_base32_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.23 -> **0.23** | 104 B | $0.25 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.02 | — | not_run |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.02 | — | not_run |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.13 | — | not_run |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.17 | — | not_run |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.15 -> **1.15** | 8 B | $0.22 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 2.38 -> **2.38** | 8 B | $0.34 | shown | NATIVE_PASS 370/370 |
| `ct_base64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 2.67 -> **2.67** | 4 B | $0.46 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 2.50 -> **2.50** | 4 B | $0.31 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (other) | 5 | — | — | $0.02 | — | not_run |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 0.15 -> **0.15** | 84 B | $0.02 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.23 | — | not_run |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 1.08 -> **1.08** | 12 B | $0.17 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.33 -> **2.33** | 4 B | $0.17 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.75 -> **2.75** | 4 B | $0.22 | shown | NATIVE_PASS 333/333 |
| `ebpf` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.05 -> **0.05** | 586 B | $0.59 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.21 -> **0.21** | 519 B | $0.42 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 0.06 -> **0.06** | 403 B | $0.03 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.05 -> **0.05** | 648 B | $0.12 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.42 -> **0.42** | 490 B | $0.15 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.06 -> **0.06** | 352 B | $0.25 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.32 -> **0.32** | 450 B | $0.29 | shown | NATIVE_PASS 7/7 |
| `poly1305_mac` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.99 | — | not_run |
| `poly1305_mac` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.64 | — | not_run |
| `poly1305_mac` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.03 | — | not_run |
| `poly1305_mac` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.05 | — | not_run |
| `poly1305_mac` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.37 | — | not_run |
| `poly1305_mac` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.42 | — | not_run |
| `poly1305_mac` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.38 -> **0.38** | 64 B | $0.92 | shown | NATIVE_PASS 69/69 |
| `poly1305_mac` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $1.03 | — | not_run |
| `sha256_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (calling_syntax_error) | 5 | — | — | $1.07 | — | not_run |
| `sha256_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 4.82 -> **4.82** | 256 B | $0.25 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.05 -> **1.05** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.02 | — | not_run |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.02 -> **1.02** | 256 B | $0.11 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.29 | — | not_run |
| `sha256_4way` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.20 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.05 -> **1.05** | 256 B | $0.44 | shown | NATIVE_PASS 264/264 |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $1.21 | — | not_run |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.78 | — | not_run |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 4.12 -> **4.12** | 4 B | $0.02 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.02 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.21 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.32 | — | not_run |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL (other) | 5 | — | — | $0.83 | — | not_run |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 3.25 -> **3.25** | 4 B | $0.84 | shown | NATIVE_PASS 1426/1426 |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.18 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.26 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.03 | — | not_run |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.15 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.18 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.37 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.40 | shown | NATIVE_PASS (105 tests) |
| `verifier_x86_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.06 -> **0.06** | 240 B | $0.76 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 0.45 -> **0.45** | 224 B | $0.78 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.05 | — | not_run |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $0.31 | — | not_run |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.52 -> **0.52** | 96 B | $0.16 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.06 -> **0.06** | 256 B | $0.66 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.41 -> **0.41** | 152 B | $0.54 | shown | NATIVE_PASS 127/127 |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 106 |
| `compile_or_parse_error` | 59 |
| `reg_alloc_no_free_reg` | 55 |
| `arith_need_compare` | 22 |
| `concrete_counterexample` | 21 |
| `other` | 14 |
| `output_token_limit` | 10 |
| `spec_need_open` | 10 |
| `unsupported_spec_or_hl` | 9 |
| `prover_fast_fail` | 8 |
| `stack_budget_exceeded` | 8 |
| `trace_refusal` | 2 |
| `calling_syntax_error` | 1 |

## Before vs. After Comparison (`hl-default-v34-fast` -> `hl-default-v35-fast`)

The first table compares totals over the 88 cells that both runs have (the same task, model, target, and arm); each cell was run once in each run, so a difference in one cell may be chance. The second table sets each such cell of the two runs side by side.

| Metric (over the 88 shared cells) | `hl-default-v34-fast` | `hl-default-v35-fast` | Delta |
| --- | --- | --- | --- |
| Strict passes | 54/88 | 48/88 | -6 |
| Total rounds | 315 | 335 | +20 |
| Total API spend (USD) | $25.99 | $30.53 | $+4.54 |
| Failing rounds: `arith_need_compare` | 17 | 18 | +1 |
| Failing rounds: `arith_need_entail` | 83 | 99 | +16 |
| Failing rounds: `calling_syntax_error` | 0 | 1 | +1 |
| Failing rounds: `compile_or_parse_error` | 51 | 56 | +5 |
| Failing rounds: `concrete_counterexample` | 12 | 14 | +2 |
| Failing rounds: `other` | 11 | 14 | +3 |
| Failing rounds: `output_token_limit` | 1 | 9 | +8 |
| Failing rounds: `prover_fast_fail` | 9 | 5 | -4 |
| Failing rounds: `reg_alloc_no_free_reg` | 44 | 43 | -1 |
| Failing rounds: `spec_need_open` | 14 | 10 | -4 |
| Failing rounds: `stack_budget_exceeded` | 9 | 8 | -1 |
| Failing rounds: `trace_refusal` | 0 | 2 | +2 |
| Failing rounds: `unsupported_spec_or_hl` | 7 | 8 | +1 |
| Failing rounds: `word_vector_rule` | 3 | 0 | -3 |

| Task | Model | Target | Arm | `hl-default-v34-fast` | `hl-default-v35-fast` |
| --- | --- | --- | --- | --- | --- |
| `aes128_ctr64` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL ($0.81) | FAIL ($0.78) |
| `aes128_ctr64` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R4, $0.68) | FAIL ($0.84) |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | FAIL ($0.04) |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.04) | FAIL ($0.04) |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.44) | FAIL ($0.40) |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.39) | FAIL ($0.45) |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R5, $0.87) | FAIL ($0.94) |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R5, $0.86) | PASS (R4, $0.93) |
| `aes128_encrypt` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL ($0.60) | PASS (R4, $0.37) |
| `aes128_encrypt` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R4, $0.49) | PASS (R5, $0.46) |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | FAIL ($0.04) |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.03) | FAIL ($0.04) |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.25) | FAIL ($0.20) |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.30) | PASS (R5, $0.32) |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, $0.52) | PASS (R3, $0.49) |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, $0.74) | PASS (R3, $0.58) |
| `aes128_gcm` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL ($1.08) | PASS (R4, $1.08) |
| `aes128_gcm` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, $0.36) | FAIL ($1.21) |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.04) | FAIL ($0.07) |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.03) | FAIL ($0.07) |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.45) | FAIL ($0.44) |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.50) | FAIL ($0.39) |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R4, $0.93) | FAIL ($1.17) |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, $0.96) | FAIL ($1.08) |
| `aes_sbox16` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, $0.21) | PASS (R2, $0.23) |
| `aes_sbox16` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, $0.17) | PASS (R2, $0.37) |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, $0.01) | PASS (R2, $0.01) |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, $0.01) | FAIL ($0.02) |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, $0.12) | PASS (R5, $0.15) |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.17) | PASS (R4, $0.13) |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, $0.32) | PASS (R2, $0.25) |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.28) | PASS (R2, $0.27) |
| `ct_base32_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R5, $0.34) | FAIL ($0.50) |
| `ct_base32_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R4, $0.34) | PASS (R2, $0.25) |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, $0.01) | FAIL ($0.02) |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.01) | FAIL ($0.02) |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.14) | FAIL ($0.13) |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.14) | FAIL ($0.17) |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, $0.27) | PASS (R2, $0.22) |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.28) | PASS (R3, $0.34) |
| `ct_base64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, $0.28) | PASS (R3, $0.46) |
| `ct_base64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, $0.11) | PASS (R2, $0.31) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, $0.01) | FAIL ($0.02) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R5, $0.02) | PASS (R5, $0.02) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.25) | FAIL ($0.23) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.22) | PASS (R4, $0.17) |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.18) | PASS (R1, $0.17) |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, $0.22) | PASS (R1, $0.22) |
| `ebpf` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, $0.32) | PASS (R2, $0.59) |
| `ebpf` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, $0.25) | PASS (R2, $0.42) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | PASS (R5, $0.03) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.03) | FAIL ($0.03) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, $0.10) | PASS (R2, $0.12) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, $0.11) | PASS (R4, $0.15) |
| `ebpf` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.23) | PASS (R1, $0.25) |
| `ebpf` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, $0.28) | PASS (R1, $0.29) |
| `poly1305_mac` | `amazon/ergo-1.0` | `arm64` | `ode` | — | FAIL ($0.99) |
| `poly1305_mac` | `amazon/ergo-1.0` | `x86_64` | `ode` | — | FAIL ($0.64) |
| `poly1305_mac` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | — | FAIL ($0.03) |
| `poly1305_mac` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | — | FAIL ($0.05) |
| `poly1305_mac` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | — | FAIL ($0.37) |
| `poly1305_mac` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | — | FAIL ($0.42) |
| `poly1305_mac` | `openai/gpt-6.2-astra` | `arm64` | `ode` | — | PASS (R4, $0.92) |
| `poly1305_mac` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | — | FAIL ($1.03) |
| `sha256_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, $0.26) | FAIL ($1.07) |
| `sha256_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, $0.32) | PASS (R2, $0.25) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, $0.01) | PASS (R1, $0.01) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.02) | FAIL ($0.02) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, $0.07) | PASS (R2, $0.11) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.74) | FAIL ($0.29) |
| `sha256_4way` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.20) | PASS (R1, $0.20) |
| `sha256_4way` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.43) | PASS (R2, $0.44) |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R3, $0.47) | FAIL ($1.21) |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R5, $0.63) | FAIL ($0.78) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.04) | PASS (R3, $0.02) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.03) | FAIL ($0.02) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.24) | FAIL ($0.21) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.26) | FAIL ($0.32) |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL ($0.76) | FAIL ($0.83) |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, $0.77) | PASS (R5, $0.84) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, $0.22) | PASS (R2, $0.18) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R3, $0.56) | PASS (R3, $0.26) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.02) | FAIL ($0.02) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.02) | FAIL ($0.03) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, $0.18) | PASS (R4, $0.15) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.21) | PASS (R3, $0.18) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.33) | PASS (R2, $0.37) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.39) | PASS (R2, $0.40) |
| `verifier_x86_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, $0.27) | PASS (R4, $0.76) |
| `verifier_x86_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, $0.23) | PASS (R5, $0.78) |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.04) | FAIL ($0.04) |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.04) | FAIL ($0.05) |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, $0.27) | FAIL ($0.31) |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, $0.18) | PASS (R2, $0.16) |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.31) | PASS (R3, $0.66) |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.53) | PASS (R2, $0.54) |
