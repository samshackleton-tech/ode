# Results: Pre-Registered Cold-Room Suite `crucible8-chacha20-zstd-c209`

- **Pre-registration commit:** `13ffb991c1f1fb770a3deb060bfcb6b0367ace7e`
- **Finished (UTC):** `2026-12-07T19:08:23Z`
- **Strict pass rate:** **11/36** finished cells
- **Independent second verifier (`ode-verify2`):** **11/11** passing cells dual-verified
- **Real-silicon native harness:** **11/11** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **11/36** finished cells
- **Total rounds / API spend:** 173 rounds, **$23.45** USD

## Arm-by-Arm Controlled A/B Comparison

Each row summarizes all cells assigned to one experimental arm: pass rate, rounds and time to pass, API cost, and efficiency of verified code.

| Arm | Passes | Mean rounds (pass) | Mean tool s | Mean total s | Cost (USD) | Mean insns | Mean `cyc/B` | Mean saved regs | Mean stack B | Spills / `stack var` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `exp_prompt` | **6/18** | 4.17 | 31.02 | 253.9 | $11.61 | 3321.5 | — | 4.00 | 837.3 | 0 / 61 |
| `exp_selfload` | **5/18** | 4.60 | 34.82 | 252.5 | $11.84 | 2514.6 | 2.000 | 5.00 | 691.2 | 0 / 24 |

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | PASS (R4, best R4) | 4 | — | — | $0.96 | shown | NATIVE_PASS 54/54 |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | PASS (R5, best R5) | 5 | — | — | $1.05 | shown | NATIVE_PASS 54/54 |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | PASS (R4, best R4) | 4 | — | — | $1.08 | shown | NATIVE_PASS 54/54 |
| `chacha20_poly1305` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $1.16 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (place_error) | 5 | — | — | $0.51 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (other) | 5 | — | — | $0.45 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.46 | — | not_run |
| `chacha20_poly1305` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.67 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `arm64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.16 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.09 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `x86_64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.07 | — | not_run |
| `chacha20_poly1305` | `qwen/qwen4-max` | `x86_64` | `exp_selfload` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.14 | — | not_run |
| `zstd_compressed_block` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | PASS (R3, best R3) | 3 | — | — | $1.18 | shown | NATIVE_PASS 53/53 |
| `zstd_compressed_block` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | PASS (R4, best R4) | 4 | — | — | $1.46 | shown | NATIVE_PASS 53/53 |
| `zstd_compressed_block` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | PASS (R5, best R5) | 5 | — | — | $1.88 | shown | NATIVE_PASS 53/53 |
| `zstd_compressed_block` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $1.89 | — | not_run |
| `zstd_compressed_block` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | PASS (R4, best R4) | 4 | — | — | $0.50 | shown | NATIVE_PASS 53/53 |
| `zstd_compressed_block` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | PASS (R4, best R4) | 4 | — | — | $0.47 | shown | NATIVE_PASS 53/53 |
| `zstd_compressed_block` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | PASS (R5, best R5) | 5 | — | — | $0.61 | shown | NATIVE_PASS 53/53 |
| `zstd_compressed_block` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.61 | — | not_run |
| `zstd_compressed_block` | `qwen/qwen4-max` | `arm64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.20 | — | not_run |
| `zstd_compressed_block` | `qwen/qwen4-max` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.18 | — | not_run |
| `zstd_compressed_block` | `qwen/qwen4-max` | `x86_64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.42 | — | not_run |
| `zstd_compressed_block` | `qwen/qwen4-max` | `x86_64` | `exp_selfload` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $0.15 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $1.31 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $1.19 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $1.19 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | PASS (R5, best R5) | 5 | 2.00 -> **2.00** | 1 B | $1.27 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.48 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | PASS (R5, best R5) | 5 | — | — | $0.42 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.41 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.39 | — | not_run |
| `zstd_frame_decode` | `qwen/qwen4-max` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.11 | — | not_run |
| `zstd_frame_decode` | `qwen/qwen4-max` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.08 | — | not_run |
| `zstd_frame_decode` | `qwen/qwen4-max` | `x86_64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.09 | — | not_run |
| `zstd_frame_decode` | `qwen/qwen4-max` | `x86_64` | `exp_selfload` | FAIL (other) | 5 | — | — | $0.17 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 47 |
| `compile_or_parse_error` | 41 |
| `reg_alloc_no_free_reg` | 25 |
| `stack_budget_exceeded` | 12 |
| `arith_need_compare` | 11 |
| `unsupported_spec_or_hl` | 9 |
| `other` | 5 |
| `place_error` | 5 |
| `spec_need_open` | 4 |
| `concrete_counterexample` | 2 |
| `spec_depth_limit` | 1 |
