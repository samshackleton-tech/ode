# Results: Pre-Registered Cold-Room Suite `hl-default-v30-fast`

- **Pre-registration commit:** `f000341214758ff84d58390427bc55eaf482531a`
- **Finished (UTC):** `2026-12-02T22:01:05Z`
- **Strict pass rate:** **38/72** finished cells
- **Independent second verifier (`ode-verify2`):** **38/38** passing cells dual-verified
- **Real-silicon native harness:** **38/38** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **38/72** finished cells
- **Total rounds / API spend:** 221 rounds, **$15.17** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.05 | — | not_run |
| `aes128_ctr64` | `meta/muse-wonder` | `arm64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `aes128_ctr64` | `meta/muse-wonder` | `x86_64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.25 | — | not_run |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.28 | — | not_run |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL (spec_need_open) | 3 | — | — | $0.56 | — | not_run |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 4 | — | — | $0.70 | — | not_run |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.02 | — | not_run |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.02 | — | not_run |
| `aes128_encrypt` | `meta/muse-wonder` | `arm64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `aes128_encrypt` | `meta/muse-wonder` | `x86_64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.36 | — | not_run |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.32 | — | not_run |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.19 -> **0.19** | 32 B | $0.40 | shown | NATIVE_PASS 68/68 |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.06 -> **0.06** | 152 B | $0.77 | shown | NATIVE_PASS 68/68 |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.02 | — | not_run |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.02 | — | not_run |
| `aes_sbox16` | `meta/muse-wonder` | `arm64` | `ode` | FAIL (api_error) | 2 | — | — | $0.10 | — | not_run |
| `aes_sbox16` | `meta/muse-wonder` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 2.00 -> **2.00** | 1 B | $0.32 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.15 | — | not_run |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.29 | — | not_run |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.17 -> **1.17** | 1 B | $0.26 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 2.00 -> **2.00** | 1 B | $0.30 | shown | NATIVE_PASS 320/320 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.42 -> **1.42** | 8 B | $0.01 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.67 -> **0.67** | 24 B | $0.01 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `meta/muse-wonder` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.15 -> **1.15** | 8 B | $0.43 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `meta/muse-wonder` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.29 -> **0.29** | 80 B | $0.41 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 1.21 -> **1.21** | 16 B | $0.12 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.15 | — | not_run |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.15 -> **1.15** | 8 B | $0.23 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 2.12 -> **2.12** | 8 B | $0.28 | shown | NATIVE_PASS 370/370 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.50 -> **1.50** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.75 -> **2.75** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-wonder` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.08 -> **2.08** | 4 B | $0.16 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-wonder` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 2.75 -> **2.75** | 4 B | $0.30 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.16 | — | not_run |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.12 | — | not_run |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.06 -> **1.06** | 8 B | $0.31 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.75 -> **2.75** | 4 B | $0.22 | shown | NATIVE_PASS 333/333 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.04 | — | not_run |
| `ebpf` | `meta/muse-wonder` | `arm64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `ebpf` | `meta/muse-wonder` | `x86_64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.06 -> **0.06** | 458 B | $0.07 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.42 -> **0.42** | 571 B | $0.14 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.08 -> **0.08** | 274 B | $0.31 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.29 -> **0.29** | 474 B | $0.28 | shown | NATIVE_PASS 7/7 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.05 -> **1.05** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 4.80 -> **4.80** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `meta/muse-wonder` | `arm64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `sha256_4way` | `meta/muse-wonder` | `x86_64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.07 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 1.06 -> **1.06** | 256 B | $0.85 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.20 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 5.80 -> **5.80** | 256 B | $0.58 | shown | NATIVE_PASS 264/264 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.03 | — | not_run |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 9.25 -> **9.25** | 4 B | $0.02 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `meta/muse-wonder` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 3 | — | — | $0.38 | — | not_run |
| `verifier_arm64_decode` | `meta/muse-wonder` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 4 | — | — | $0.48 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.18 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.23 | — | not_run |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.79 | — | not_run |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.20 -> **0.20** | 56 B | $0.56 | shown | NATIVE_PASS 1426/1426 |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.02 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.03 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `meta/muse-wonder` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.22 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `meta/muse-wonder` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.55 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.11 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.12 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.34 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.38 | shown | NATIVE_PASS (105 tests) |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 57 |
| `compile_or_parse_error` | 43 |
| `reg_alloc_no_free_reg` | 27 |
| `arith_need_compare` | 14 |
| `api_error` | 9 |
| `other` | 9 |
| `concrete_counterexample` | 6 |
| `stack_budget_exceeded` | 5 |
| `spec_need_open` | 4 |
| `unsupported_spec_or_hl` | 4 |
| `prover_fast_fail` | 3 |
| `trace_refusal` | 1 |
| `word_vector_rule` | 1 |

## Before vs. After Comparison (`hl-default-v29-fast` -> `hl-default-v30-fast`)

The first table compares totals over the 48 cells that both runs have (the same task, model, target, and arm); each cell was run once in each run, so a difference in one cell may be chance. The second table sets each such cell of the two runs side by side.

| Metric (over the 48 shared cells) | `hl-default-v29-fast` | `hl-default-v30-fast` | Delta |
| --- | --- | --- | --- |
| Strict passes | 32/48 | 31/48 | -1 |
| Total rounds | 146 | 157 | +11 |
| Total API spend (USD) | $8.62 | $9.94 | $+1.32 |
| Failing rounds: `arith_need_compare` | 9 | 11 | +2 |
| Failing rounds: `arith_need_entail` | 34 | 35 | +1 |
| Failing rounds: `compile_or_parse_error` | 29 | 33 | +4 |
| Failing rounds: `concrete_counterexample` | 2 | 6 | +4 |
| Failing rounds: `other` | 9 | 8 | -1 |
| Failing rounds: `prover_fast_fail` | 6 | 3 | -3 |
| Failing rounds: `reg_alloc_no_free_reg` | 13 | 17 | +4 |
| Failing rounds: `spec_need_open` | 3 | 3 | +0 |
| Failing rounds: `stack_budget_exceeded` | 1 | 4 | +3 |
| Failing rounds: `trace_refusal` | 3 | 1 | -2 |
| Failing rounds: `unsupported_spec_or_hl` | 4 | 4 | +0 |
| Failing rounds: `word_vector_rule` | 1 | 1 | +0 |

| Task | Model | Target | Arm | `hl-default-v29-fast` | `hl-default-v30-fast` |
| --- | --- | --- | --- | --- | --- |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | — | FAIL ($0.04) |
| `aes128_ctr64` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | — | FAIL ($0.05) |
| `aes128_ctr64` | `meta/muse-wonder` | `arm64` | `ode` | — | FAIL ($0.00) |
| `aes128_ctr64` | `meta/muse-wonder` | `x86_64` | `ode` | — | FAIL ($0.00) |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | — | FAIL ($0.25) |
| `aes128_ctr64` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | — | FAIL ($0.28) |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `arm64` | `ode` | — | FAIL ($0.56) |
| `aes128_ctr64` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | — | FAIL ($0.70) |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | FAIL ($0.02) |
| `aes128_encrypt` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.03) | FAIL ($0.02) |
| `aes128_encrypt` | `meta/muse-wonder` | `arm64` | `ode` | — | FAIL ($0.00) |
| `aes128_encrypt` | `meta/muse-wonder` | `x86_64` | `ode` | — | FAIL ($0.00) |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.38) | FAIL ($0.36) |
| `aes128_encrypt` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.30) | FAIL ($0.32) |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, $0.55) | PASS (R2, $0.40) |
| `aes128_encrypt` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.46) | PASS (R4, $0.77) |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL ($0.03) | FAIL ($0.02) |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.02) | FAIL ($0.02) |
| `aes_sbox16` | `meta/muse-wonder` | `arm64` | `ode` | — | FAIL ($0.10) |
| `aes_sbox16` | `meta/muse-wonder` | `x86_64` | `ode` | — | PASS (R4, $0.32) |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.28) | FAIL ($0.15) |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.22) | FAIL ($0.29) |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.25) | PASS (R2, $0.26) |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.32) | PASS (R2, $0.30) |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, $0.01) | PASS (R3, $0.01) |
| `ct_base32_decode` | `meta/muse-wonder` | `arm64` | `ode` | — | PASS (R4, $0.43) |
| `ct_base32_decode` | `meta/muse-wonder` | `x86_64` | `ode` | — | PASS (R4, $0.41) |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.12) | PASS (R5, $0.12) |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.18) | FAIL ($0.15) |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, $0.45) | PASS (R2, $0.23) |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, $0.39) | PASS (R2, $0.28) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `ct_base64_decode` | `meta/muse-wonder` | `arm64` | `ode` | — | PASS (R1, $0.16) |
| `ct_base64_decode` | `meta/muse-wonder` | `x86_64` | `ode` | — | PASS (R2, $0.30) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R4, $0.11) | FAIL ($0.16) |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, $0.09) | FAIL ($0.12) |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.17) | PASS (R4, $0.31) |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, $0.21) | PASS (R1, $0.22) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, $0.02) | FAIL ($0.03) |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.03) | FAIL ($0.04) |
| `ebpf` | `meta/muse-wonder` | `arm64` | `ode` | — | FAIL ($0.00) |
| `ebpf` | `meta/muse-wonder` | `x86_64` | `ode` | — | FAIL ($0.00) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.17) | PASS (R1, $0.07) |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, $0.11) | PASS (R3, $0.14) |
| `ebpf` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.23) | PASS (R2, $0.31) |
| `ebpf` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, $0.27) | PASS (R1, $0.28) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, $0.01) | PASS (R1, $0.01) |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.02) | PASS (R2, $0.01) |
| `sha256_4way` | `meta/muse-wonder` | `arm64` | `ode` | — | FAIL ($0.00) |
| `sha256_4way` | `meta/muse-wonder` | `x86_64` | `ode` | — | FAIL ($0.00) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, $0.07) | PASS (R1, $0.07) |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, $0.12) | PASS (R5, $0.85) |
| `sha256_4way` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.20) | PASS (R1, $0.20) |
| `sha256_4way` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, $0.27) | PASS (R2, $0.58) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, $0.02) | FAIL ($0.03) |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, $0.02) | PASS (R3, $0.02) |
| `verifier_arm64_decode` | `meta/muse-wonder` | `arm64` | `ode` | — | FAIL ($0.38) |
| `verifier_arm64_decode` | `meta/muse-wonder` | `x86_64` | `ode` | — | FAIL ($0.48) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL ($0.27) | FAIL ($0.18) |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL ($0.25) | FAIL ($0.23) |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, $0.26) | FAIL ($0.79) |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R4, $0.70) | PASS (R3, $0.56) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, $0.02) | PASS (R4, $0.02) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL ($0.03) | PASS (R3, $0.03) |
| `verifier_farkas_arena` | `meta/muse-wonder` | `arm64` | `ode` | — | PASS (R1, $0.22) |
| `verifier_farkas_arena` | `meta/muse-wonder` | `x86_64` | `ode` | — | PASS (R4, $0.55) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R3, $0.11) | PASS (R3, $0.11) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R3, $0.13) | PASS (R3, $0.12) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, $0.32) | PASS (R2, $0.34) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, $0.37) | PASS (R2, $0.38) |
