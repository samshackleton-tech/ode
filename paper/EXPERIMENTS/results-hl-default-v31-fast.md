# Results: Pre-Registered Cold-Room Suite `hl-default-v31-fast`

- **Pre-registration commit:** `12eb91b71ce218da32659237d0bd6f09f3a509b5`
- **Finished (UTC):** `2026-12-03T01:23:37Z`
- **Strict pass rate:** **46/72** finished cells
- **Independent second verifier (`ode-verify2`):** **46/46** passing cells dual-verified
- **Real-silicon native harness:** **46/46** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **46/72** finished cells
- **Total rounds / API spend:** 238 rounds, **$21.05** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (api_error) | 5 | — | — | $0.04 | — | not_run |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (api_error) | 5 | — | — | $0.05 | — | not_run |
| `aes128_ctr64` | `meta/muse-wonder` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.75 | — | not_run |
| `aes128_ctr64` | `meta/muse-wonder` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.92 | — | not_run |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (api_error) | 5 | — | — | $0.28 | — | not_run |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (api_error) | 5 | — | — | $0.39 | — | not_run |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 1.25 -> **1.25** | 4 B | $0.83 | shown | NATIVE_PASS 36/36 |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.50 -> **1.50** | 4 B | $0.49 | shown | NATIVE_PASS 36/36 |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `aes128_encrypt` | `meta/muse-wonder` | `arm64` | `ode` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $0.88 | — | not_run |
| `aes128_encrypt` | `meta/muse-wonder` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.69 | — | not_run |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.49 | — | not_run |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.60 | — | not_run |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.05 -> **0.05** | 128 B | $0.40 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.06 -> **0.06** | 152 B | $0.45 | shown | NATIVE_PASS 68/68 |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.17 -> **1.17** | 1 B | $0.01 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `aes_sbox16` | `meta/muse-wonder` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.46 | — | not_run |
| `aes_sbox16` | `meta/muse-wonder` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.76 | — | not_run |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.24 | — | not_run |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (other) | 5 | — | — | $0.27 | — | not_run |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.17 -> **1.17** | 1 B | $0.25 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 2.00 -> **2.00** | 1 B | $0.30 | shown | NATIVE_PASS 320/320 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 2.02 -> **2.02** | 8 B | $0.02 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.16 -> **0.16** | 104 B | $0.02 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `meta/muse-wonder` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.07 -> **1.07** | 16 B | $0.37 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `meta/muse-wonder` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 2.88 -> **2.88** | 8 B | $0.32 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.21 -> **1.21** | 16 B | $0.12 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.16 | — | not_run |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.15 -> **1.15** | 8 B | $0.23 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.62 -> **1.62** | 8 B | $0.28 | shown | NATIVE_PASS 370/370 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 2.33 -> **2.33** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.00 -> **2.00** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-wonder` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.33 -> **2.33** | 4 B | $0.17 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-wonder` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.75 -> **2.75** | 4 B | $0.19 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.33 | — | not_run |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 3.00 -> **3.00** | 4 B | $0.18 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.04 -> **2.04** | 4 B | $0.18 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.75 -> **2.75** | 4 B | $0.23 | shown | NATIVE_PASS 333/333 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.05 -> **0.05** | 520 B | $0.02 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.04 | — | not_run |
| `ebpf` | `meta/muse-wonder` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.05 -> **0.05** | 584 B | $0.40 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `meta/muse-wonder` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.38 -> **0.38** | 672 B | $0.48 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.20 -> **0.20** | 142 B | $0.18 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.41 -> **0.41** | 546 B | $0.22 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.06 -> **0.06** | 336 B | $0.23 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.24 -> **0.24** | 448 B | $0.27 | shown | NATIVE_PASS 7/7 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.05 -> **1.05** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 5.37 -> **5.37** | 256 B | $0.02 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `meta/muse-wonder` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.23 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `meta/muse-wonder` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 4.81 -> **4.81** | 256 B | $0.40 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.06 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (api_error) | 4 | — | — | $0.46 | — | not_run |
| `sha256_4way` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.20 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 4.56 -> **4.56** | 256 B | $0.29 | shown | NATIVE_PASS 264/264 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 2.04 -> **2.04** | 4 B | $0.02 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.31 -> **0.31** | 36 B | $0.02 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `meta/muse-wonder` | `arm64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.77 | — | not_run |
| `verifier_arm64_decode` | `meta/muse-wonder` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.73 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.19 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.22 | — | not_run |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.64 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.20 -> **0.20** | 56 B | $0.66 | shown | NATIVE_PASS 1426/1426 |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.01 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `meta/muse-wonder` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.23 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `meta/muse-wonder` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.54 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.20 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.14 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.33 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.38 | shown | NATIVE_PASS (105 tests) |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 93 |
| `reg_alloc_no_free_reg` | 33 |
| `compile_or_parse_error` | 29 |
| `concrete_counterexample` | 9 |
| `arith_need_compare` | 6 |
| `other` | 6 |
| `api_error` | 5 |
| `unsupported_spec_or_hl` | 5 |
| `stack_budget_exceeded` | 3 |
| `trace_refusal` | 3 |

## Before vs. After Comparison (`hl-default-v30-fast` -> `hl-default-v31-fast`)

The first table compares totals over the 72 cells that both runs have (the same task, model, target, and arm); each cell was run once in each run, so a difference in one cell may be chance. The second table sets each such cell of the two runs side by side.

| Metric (over the 72 shared cells) | `hl-default-v30-fast` | `hl-default-v31-fast` | Delta |
| --- | --- | --- | --- |
| Strict passes | 38/72 | 46/72 | +8 |
| Total rounds | 221 | 238 | +17 |
| Total API spend (USD) | $15.17 | $21.05 | $+5.88 |
| Failing rounds: `api_error` | 9 | 5 | -4 |
| Failing rounds: `arith_need_compare` | 14 | 6 | -8 |
| Failing rounds: `arith_need_entail` | 57 | 93 | +36 |
| Failing rounds: `compile_or_parse_error` | 43 | 29 | -14 |
| Failing rounds: `concrete_counterexample` | 6 | 9 | +3 |
| Failing rounds: `other` | 9 | 6 | -3 |
| Failing rounds: `prover_fast_fail` | 3 | 0 | -3 |
| Failing rounds: `reg_alloc_no_free_reg` | 27 | 33 | +6 |
| Failing rounds: `spec_need_open` | 4 | 0 | -4 |
| Failing rounds: `stack_budget_exceeded` | 5 | 3 | -2 |
| Failing rounds: `trace_refusal` | 1 | 3 | +2 |
| Failing rounds: `unsupported_spec_or_hl` | 4 | 5 | +1 |
| Failing rounds: `word_vector_rule` | 1 | 0 | -1 |

| Task | Model | Target | Arm | `hl-default-v30-fast` | `hl-default-v31-fast` |
| --- | --- | --- | --- | --- | --- |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.04) | FAIL ($0.04) |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.05) | FAIL ($0.05) |
| `aes128_ctr64` | `meta/muse-wonder` | `arm64` | `ode` | FAIL ($0.00) | FAIL ($0.75) |
| `aes128_ctr64` | `meta/muse-wonder` | `x86_64` | `ode` | FAIL ($0.00) | FAIL ($0.92) |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.25) | FAIL ($0.28) |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.28) | FAIL ($0.39) |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL ($0.56) | PASS (R5, $0.83) |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | FAIL ($0.70) | PASS (R2, $0.49) |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.02) | FAIL ($0.03) |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.02) | FAIL ($0.03) |
| `aes128_encrypt` | `meta/muse-wonder` | `arm64` | `ode` | FAIL ($0.00) | FAIL ($0.88) |
| `aes128_encrypt` | `meta/muse-wonder` | `x86_64` | `ode` | FAIL ($0.00) | FAIL ($0.69) |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.36) | FAIL ($0.49) |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.32) | FAIL ($0.60) |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.40) | PASS (R2, $0.40) |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, $0.77) | PASS (R2, $0.45) |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.02) | PASS (R3, $0.01) |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.02) | FAIL ($0.02) |
| `aes_sbox16` | `meta/muse-wonder` | `arm64` | `ode` | FAIL ($0.10) | FAIL ($0.46) |
| `aes_sbox16` | `meta/muse-wonder` | `x86_64` | `ode` | PASS (R4, $0.32) | FAIL ($0.76) |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.15) | FAIL ($0.24) |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.29) | FAIL ($0.27) |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.26) | PASS (R2, $0.25) |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.30) | PASS (R2, $0.30) |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R4, $0.02) |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, $0.01) | PASS (R4, $0.02) |
| `ct_base32_decode` | `meta/muse-wonder` | `arm64` | `ode` | PASS (R4, $0.43) | PASS (R4, $0.37) |
| `ct_base32_decode` | `meta/muse-wonder` | `x86_64` | `ode` | PASS (R4, $0.41) | PASS (R3, $0.32) |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, $0.12) | PASS (R4, $0.12) |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.15) | FAIL ($0.16) |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.23) | PASS (R2, $0.23) |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.28) | PASS (R2, $0.28) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R2, $0.01) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `ct_base64_decode` | `meta/muse-wonder` | `arm64` | `ode` | PASS (R1, $0.16) | PASS (R1, $0.17) |
| `ct_base64_decode` | `meta/muse-wonder` | `x86_64` | `ode` | PASS (R2, $0.30) | PASS (R1, $0.19) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.16) | FAIL ($0.33) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.12) | PASS (R3, $0.18) |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R4, $0.31) | PASS (R1, $0.18) |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, $0.22) | PASS (R1, $0.23) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | PASS (R4, $0.02) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.04) | FAIL ($0.04) |
| `ebpf` | `meta/muse-wonder` | `arm64` | `ode` | FAIL ($0.00) | PASS (R2, $0.40) |
| `ebpf` | `meta/muse-wonder` | `x86_64` | `ode` | FAIL ($0.00) | PASS (R3, $0.48) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, $0.07) | PASS (R4, $0.18) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, $0.14) | PASS (R2, $0.22) |
| `ebpf` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.31) | PASS (R1, $0.23) |
| `ebpf` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, $0.28) | PASS (R1, $0.27) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.01) | PASS (R2, $0.02) |
| `sha256_4way` | `meta/muse-wonder` | `arm64` | `ode` | FAIL ($0.00) | PASS (R1, $0.23) |
| `sha256_4way` | `meta/muse-wonder` | `x86_64` | `ode` | FAIL ($0.00) | PASS (R3, $0.40) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, $0.07) | PASS (R1, $0.06) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R5, $0.85) | FAIL ($0.46) |
| `sha256_4way` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.20) | PASS (R1, $0.20) |
| `sha256_4way` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.58) | PASS (R1, $0.29) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | PASS (R4, $0.02) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, $0.02) | PASS (R3, $0.02) |
| `verifier_arm64_decode` | `meta/muse-wonder` | `arm64` | `ode` | FAIL ($0.38) | FAIL ($0.77) |
| `verifier_arm64_decode` | `meta/muse-wonder` | `x86_64` | `ode` | FAIL ($0.48) | FAIL ($0.73) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.18) | FAIL ($0.19) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.23) | FAIL ($0.22) |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL ($0.79) | PASS (R4, $0.64) |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, $0.56) | PASS (R4, $0.66) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, $0.02) | FAIL ($0.02) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, $0.03) | PASS (R2, $0.01) |
| `verifier_farkas_arena` | `meta/muse-wonder` | `arm64` | `ode` | PASS (R1, $0.22) | PASS (R1, $0.23) |
| `verifier_farkas_arena` | `meta/muse-wonder` | `x86_64` | `ode` | PASS (R4, $0.55) | PASS (R4, $0.54) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R3, $0.11) | PASS (R2, $0.20) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, $0.12) | PASS (R3, $0.14) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.34) | PASS (R2, $0.33) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.38) | PASS (R2, $0.38) |
