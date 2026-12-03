# Results: Pre-Registered Cold-Room Suite `hl-default-v32-fast`

- **Pre-registration commit:** `4e4e4db662f79bc79b08e5e55786132be6a4aae5`
- **Finished (UTC):** `2026-12-03T07:28:22Z`
- **Strict pass rate:** **38/88** finished cells
- **Independent second verifier (`ode-verify2`):** **38/38** passing cells dual-verified
- **Real-silicon native harness:** **38/38** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **38/88** finished cells
- **Total rounds / API spend:** 297 rounds, **$23.25** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `aes128_ctr64` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `aes128_ctr64` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (api_error) | 5 | — | — | $0.05 | — | not_run |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.54 | — | not_run |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.46 | — | not_run |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 1.17 -> **1.17** | 4 B | $0.84 | shown | NATIVE_PASS 36/36 |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.90 | — | not_run |
| `aes128_encrypt` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (api_error) | 5 | — | — | $0.44 | — | not_run |
| `aes128_encrypt` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (prover_fast_fail) | 5 | — | — | $0.04 | — | not_run |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $0.26 | — | not_run |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.50 | — | not_run |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.25 -> **0.25** | 24 B | $0.40 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.06 -> **0.06** | 152 B | $0.56 | shown | NATIVE_PASS 68/68 |
| `aes128_gcm` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (api_error) | 4 | — | — | $0.50 | — | not_run |
| `aes128_gcm` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (api_error) | 5 | — | — | $0.04 | — | not_run |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 4 | — | — | $0.04 | — | not_run |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.63 | — | not_run |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.62 | — | not_run |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $1.27 | — | not_run |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | FAIL (other) | 5 | — | — | $1.00 | — | not_run |
| `aes_sbox16` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (api_error) | 4 | — | — | $0.46 | — | not_run |
| `aes_sbox16` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (api_error) | 3 | — | — | $0.42 | — | not_run |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.13 | — | not_run |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 2.00 -> **2.00** | 1 B | $0.24 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.17 -> **1.17** | 1 B | $0.23 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 2.00 -> **2.00** | 1 B | $0.34 | shown | NATIVE_PASS 320/320 |
| `ct_base32_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (api_error) | 4 | — | — | $0.29 | — | not_run |
| `ct_base32_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (api_error) | 4 | — | — | $0.27 | — | not_run |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.27 -> **1.27** | 8 B | $0.01 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 2.00 -> **2.00** | 8 B | $0.01 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.19 | — | not_run |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.28 | — | not_run |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.15 -> **1.15** | 8 B | $0.32 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 2.38 -> **2.38** | 8 B | $0.33 | shown | NATIVE_PASS 370/370 |
| `ct_base64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.08 -> **2.08** | 4 B | $0.14 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 2.75 -> **2.75** | 4 B | $0.31 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.46 -> **1.46** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.75 -> **2.75** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.16 | — | not_run |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 0.33 -> **0.33** | 144 B | $0.20 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.33 -> **2.33** | 4 B | $0.17 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.75 -> **2.75** | 4 B | $0.22 | shown | NATIVE_PASS 333/333 |
| `ebpf` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (api_error) | 4 | — | — | $0.28 | — | not_run |
| `ebpf` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.34 -> **0.34** | 464 B | $0.02 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 0.05 -> **0.05** | 201 B | $0.33 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.24 | — | not_run |
| `ebpf` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.06 -> **0.06** | 336 B | $0.24 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.21 -> **0.21** | 368 B | $0.28 | shown | NATIVE_PASS 7/7 |
| `sha256_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.02 -> **1.02** | 256 B | $0.20 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (api_error) | 4 | — | — | $0.32 | — | not_run |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.05 -> **1.05** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.31 | — | not_run |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 4.40 -> **4.40** | 256 B | $0.15 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.20 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.05 -> **1.05** | 256 B | $0.35 | shown | NATIVE_PASS 264/264 |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 2.04 -> **2.04** | 4 B | $0.02 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 8.00 -> **8.00** | 4 B | $0.02 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.38 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.29 | — | not_run |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.81 | — | not_run |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.74 | shown | NATIVE_PASS 1426/1426 |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (api_error) | 2 | — | — | $0.34 | — | not_run |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.38 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (other) | 5 | — | — | $0.02 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.13 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.31 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.35 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.39 | shown | NATIVE_PASS (105 tests) |
| `verifier_x86_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `verifier_x86_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.48 -> **0.48** | 208 B | $0.24 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.04 | — | not_run |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.03 | — | not_run |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.55 | — | not_run |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.52 -> **0.52** | 144 B | $0.26 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.06 -> **0.06** | 256 B | $0.31 | shown | NATIVE_PASS 127/127 |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.41 -> **0.41** | 152 B | $0.70 | shown | NATIVE_PASS 127/127 |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 95 |
| `reg_alloc_no_free_reg` | 37 |
| `compile_or_parse_error` | 36 |
| `api_error` | 19 |
| `arith_need_compare` | 17 |
| `other` | 15 |
| `spec_need_open` | 10 |
| `stack_budget_exceeded` | 9 |
| `unsupported_spec_or_hl` | 7 |
| `concrete_counterexample` | 6 |
| `prover_fast_fail` | 5 |
| `trace_refusal` | 2 |
| `word_vector_rule` | 1 |

## Before vs. After Comparison (`hl-default-v31-fast` -> `hl-default-v32-fast`)

The first table compares totals over the 54 cells that both runs have (the same task, model, target, and arm); each cell was run once in each run, so a difference in one cell may be chance. The second table sets each such cell of the two runs side by side.

| Metric (over the 54 shared cells) | `hl-default-v31-fast` | `hl-default-v32-fast` | Delta |
| --- | --- | --- | --- |
| Strict passes | 36/54 | 30/54 | -6 |
| Total rounds | 175 | 195 | +20 |
| Total API spend (USD) | $11.76 | $13.18 | $+1.42 |
| Failing rounds: `api_error` | 5 | 1 | -4 |
| Failing rounds: `arith_need_compare` | 5 | 8 | +3 |
| Failing rounds: `arith_need_entail` | 63 | 71 | +8 |
| Failing rounds: `compile_or_parse_error` | 22 | 23 | +1 |
| Failing rounds: `concrete_counterexample` | 8 | 5 | -3 |
| Failing rounds: `other` | 6 | 10 | +4 |
| Failing rounds: `prover_fast_fail` | 0 | 4 | +4 |
| Failing rounds: `reg_alloc_no_free_reg` | 21 | 22 | +1 |
| Failing rounds: `spec_need_open` | 0 | 7 | +7 |
| Failing rounds: `stack_budget_exceeded` | 2 | 9 | +7 |
| Failing rounds: `trace_refusal` | 3 | 1 | -2 |
| Failing rounds: `unsupported_spec_or_hl` | 4 | 4 | +0 |

| Task | Model | Target | Arm | `hl-default-v31-fast` | `hl-default-v32-fast` |
| --- | --- | --- | --- | --- | --- |
| `aes128_ctr64` | `amazon/ergo-1.0` | `arm64` | `ode` | — | FAIL ($0.00) |
| `aes128_ctr64` | `amazon/ergo-1.0` | `x86_64` | `ode` | — | FAIL ($0.00) |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.04) | FAIL ($0.04) |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.05) | FAIL ($0.05) |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.28) | FAIL ($0.54) |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.39) | FAIL ($0.46) |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R5, $0.83) | PASS (R5, $0.84) |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.49) | FAIL ($0.90) |
| `aes128_encrypt` | `amazon/ergo-1.0` | `arm64` | `ode` | — | FAIL ($0.44) |
| `aes128_encrypt` | `amazon/ergo-1.0` | `x86_64` | `ode` | — | FAIL ($0.00) |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | FAIL ($0.03) |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.03) | FAIL ($0.04) |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.49) | FAIL ($0.26) |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.60) | FAIL ($0.50) |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.40) | PASS (R2, $0.40) |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.45) | PASS (R3, $0.56) |
| `aes128_gcm` | `amazon/ergo-1.0` | `arm64` | `ode` | — | FAIL ($0.50) |
| `aes128_gcm` | `amazon/ergo-1.0` | `x86_64` | `ode` | — | FAIL ($0.00) |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | — | FAIL ($0.04) |
| `aes128_gcm` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | — | FAIL ($0.04) |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | — | FAIL ($0.63) |
| `aes128_gcm` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | — | FAIL ($0.62) |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `arm64` | `ode` | — | FAIL ($1.27) |
| `aes128_gcm` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | — | FAIL ($1.00) |
| `aes_sbox16` | `amazon/ergo-1.0` | `arm64` | `ode` | — | FAIL ($0.46) |
| `aes_sbox16` | `amazon/ergo-1.0` | `x86_64` | `ode` | — | FAIL ($0.42) |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, $0.01) | FAIL ($0.02) |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.02) | FAIL ($0.02) |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.24) | FAIL ($0.13) |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.27) | PASS (R3, $0.24) |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.25) | PASS (R2, $0.23) |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.30) | PASS (R3, $0.34) |
| `ct_base32_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | — | FAIL ($0.29) |
| `ct_base32_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | — | FAIL ($0.27) |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, $0.02) | PASS (R2, $0.01) |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, $0.02) | PASS (R3, $0.01) |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, $0.12) | FAIL ($0.19) |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.16) | FAIL ($0.28) |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.23) | PASS (R4, $0.32) |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.28) | PASS (R3, $0.33) |
| `ct_base64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | — | PASS (R1, $0.14) |
| `ct_base64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | — | PASS (R2, $0.31) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, $0.01) | PASS (R3, $0.01) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.33) | FAIL ($0.16) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, $0.18) | PASS (R5, $0.20) |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.18) | PASS (R1, $0.17) |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, $0.23) | PASS (R1, $0.22) |
| `ebpf` | `amazon/ergo-1.0` | `arm64` | `ode` | — | FAIL ($0.28) |
| `ebpf` | `amazon/ergo-1.0` | `x86_64` | `ode` | — | FAIL ($0.00) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, $0.02) | FAIL ($0.03) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.04) | PASS (R3, $0.02) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, $0.18) | PASS (R5, $0.33) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, $0.22) | FAIL ($0.24) |
| `ebpf` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.23) | PASS (R1, $0.24) |
| `ebpf` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, $0.27) | PASS (R1, $0.28) |
| `sha256_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | — | PASS (R2, $0.20) |
| `sha256_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | — | FAIL ($0.32) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.02) | FAIL ($0.02) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, $0.06) | FAIL ($0.31) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.46) | PASS (R2, $0.15) |
| `sha256_4way` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.20) | PASS (R1, $0.20) |
| `sha256_4way` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, $0.29) | PASS (R2, $0.35) |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | — | FAIL ($0.00) |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | — | FAIL ($0.00) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, $0.02) | PASS (R2, $0.02) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, $0.02) | PASS (R2, $0.02) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.19) | FAIL ($0.38) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.22) | FAIL ($0.29) |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R4, $0.64) | FAIL ($0.81) |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, $0.66) | PASS (R4, $0.74) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `arm64` | `ode` | — | FAIL ($0.34) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `x86_64` | `ode` | — | PASS (R2, $0.38) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.02) | FAIL ($0.02) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.01) | FAIL ($0.03) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, $0.20) | PASS (R2, $0.13) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, $0.14) | PASS (R4, $0.31) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.33) | PASS (R2, $0.35) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.38) | PASS (R2, $0.39) |
| `verifier_x86_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | — | FAIL ($0.00) |
| `verifier_x86_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | — | PASS (R2, $0.24) |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | — | FAIL ($0.04) |
| `verifier_x86_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | — | FAIL ($0.03) |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | — | FAIL ($0.55) |
| `verifier_x86_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | — | PASS (R3, $0.26) |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | — | PASS (R1, $0.31) |
| `verifier_x86_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | — | PASS (R3, $0.70) |
