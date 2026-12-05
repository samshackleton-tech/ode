# Results: Pre-Registered Cold-Room Suite `hl-experienced-v3-frontier3`

- **Pre-registration commit:** `8a11f7c1773cb7554217a49404a23d2fee60866c`
- **Finished (UTC):** `2026-12-05T10:56:57Z`
- **Strict pass rate:** **4/18** finished cells
- **Independent second verifier (`ode-verify2`):** **4/4** passing cells dual-verified
- **Real-silicon native harness:** **4/4** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **4/18** finished cells
- **Total rounds / API spend:** 79 rounds, **$4.31** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `chacha20_poly1305` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `chacha20_poly1305` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.05 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `arm64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.59 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.61 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `arm64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `x86_64` | `ode` | FAIL (api_error) | 1 | — | — | $0.00 | — | not_run |
| `poly1305_mac` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `poly1305_mac` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.05 | — | not_run |
| `poly1305_mac` | `openai/gpt-6.2-sol` | `arm64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.43 | shown | NATIVE_PASS 69/69 |
| `poly1305_mac` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.42 | — | not_run |
| `poly1305_mac` | `qwen/qwen4-max` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.54 | — | not_run |
| `poly1305_mac` | `qwen/qwen4-max` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.40 | — | not_run |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.03 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.03 | — | not_run |
| `verifier_arm64_decode` | `openai/gpt-6.2-sol` | `arm64` | `ode` | FAIL (arith_need_compare) | 5 | — | — | $0.24 | — | not_run |
| `verifier_arm64_decode` | `openai/gpt-6.2-sol` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.30 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `qwen/qwen4-max` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.22 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `qwen/qwen4-max` | `x86_64` | `ode` | FAIL (spec_need_open) | 5 | — | — | $0.31 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 23 |
| `compile_or_parse_error` | 13 |
| `reg_alloc_no_free_reg` | 11 |
| `arith_need_compare` | 7 |
| `spec_need_open` | 7 |
| `place_error` | 5 |
| `concrete_counterexample` | 3 |
| `api_error` | 2 |
| `other` | 2 |
| `unsupported_spec_or_hl` | 1 |
| `word_vector_rule` | 1 |
