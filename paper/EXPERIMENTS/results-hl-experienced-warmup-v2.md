# Results: Pre-Registered Cold-Room Suite `hl-experienced-warmup-v2`

- **Pre-registration commit:** `f3ec1af9dda5042f7fb4c40a49cfb42d55bcbeb5`
- **Finished (UTC):** `2026-12-05T03:29:18Z`
- **Strict pass rate:** **16/24** finished cells
- **Independent second verifier (`ode-verify2`):** **16/16** passing cells dual-verified
- **Real-silicon native harness:** **16/16** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **16/24** finished cells
- **Total rounds / API spend:** 70 rounds, **$5.66** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.95 -> **1.95** | 256 B | $0.02 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.09 | — | not_run |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.93 -> **1.93** | 256 B | $0.23 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 5 | — | — | $0.43 | — | not_run |
| `blake3_compress_4way` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.92 -> **1.92** | 256 B | $0.29 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.72 -> **1.72** | 256 B | $0.32 | shown | NATIVE_PASS 121/121 |
| `der_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.02 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.09 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.21 | — | not_run |
| `der_valid` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.31 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.46 | shown | NATIVE_PASS 257/257 |
| `sha512` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.04 | — | not_run |
| `sha512` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `sha512` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.42 | — | not_run |
| `sha512` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 5 | — | — | $0.44 | — | not_run |
| `sha512` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 0.30 -> **0.30** | 128 B | $1.37 | shown | NATIVE_PASS 42/42 |
| `sha512` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.33 -> **0.33** | 128 B | $0.39 | shown | NATIVE_PASS 42/42 |
| `utf8_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 3.93 -> **3.93** | 7 B | $0.00 | shown | NATIVE_PASS 680/680 |
| `utf8_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.62 -> **2.62** | 7 B | $0.01 | shown | NATIVE_PASS 680/680 |
| `utf8_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 4.79 -> **4.79** | 7 B | $0.04 | shown | NATIVE_PASS 680/680 |
| `utf8_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 3.19 -> **3.19** | 7 B | $0.05 | shown | NATIVE_PASS 680/680 |
| `utf8_valid` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 4.79 -> **4.79** | 7 B | $0.18 | shown | NATIVE_PASS 680/680 |
| `utf8_valid` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 3.14 -> **3.14** | 7 B | $0.22 | shown | NATIVE_PASS 680/680 |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 16 |
| `compile_or_parse_error` | 9 |
| `concrete_counterexample` | 6 |
| `reg_alloc_no_free_reg` | 6 |
| `other` | 5 |
| `stack_budget_exceeded` | 4 |
| `unsupported_spec_or_hl` | 3 |
| `spec_need_open` | 2 |
| `arith_need_compare` | 1 |
| `output_token_limit` | 1 |
| `prover_fast_fail` | 1 |
