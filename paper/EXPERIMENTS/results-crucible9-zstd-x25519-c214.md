# Results: Pre-Registered Cold-Room Suite `crucible9-zstd-x25519-c214`

- **Pre-registration commit:** `8279ec90a6e6f546b50e3dff486554673436d584`
- **Finished (UTC):** `2026-12-07T22:55:00Z`
- **Strict pass rate:** **6/36** finished cells
- **Independent second verifier (`ode-verify2`):** **6/6** passing cells dual-verified
- **Real-silicon native harness:** **6/6** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **6/36** finished cells
- **Total rounds / API spend:** 172 rounds, **$25.56** USD

## Arm-by-Arm Controlled A/B Comparison

Each row summarizes all cells assigned to one experimental arm: pass rate, rounds and time to pass, API cost, and efficiency of verified code.

| Arm | Passes | Mean rounds (pass) | Mean tool s | Mean total s | Cost (USD) | Mean insns | Mean `cyc/B` | Mean saved regs | Mean stack B | Spills / `stack var` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `exp_prompt` | **3/18** | 3.67 | 33.00 | 264.1 | $12.36 | 3743.7 | — | 7.33 | 528.0 | 0 / 3 |
| `exp_selfload` | **3/18** | 3.67 | 34.77 | 289.5 | $13.20 | 2864.3 | 1.000 | 6.33 | 602.7 | 0 / 2 |

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.65 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $1.79 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.76 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $1.78 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (spec_need_open) | 5 | — | — | $0.53 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.55 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (spec_need_open) | 5 | — | — | $0.55 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $0.56 | — | not_run |
| `x25519` | `qwen/qwen4-max` | `arm64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.18 | — | not_run |
| `x25519` | `qwen/qwen4-max` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.23 | — | not_run |
| `x25519` | `qwen/qwen4-max` | `x86_64` | `exp_prompt` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.24 | — | not_run |
| `x25519` | `qwen/qwen4-max` | `x86_64` | `exp_selfload` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.27 | — | not_run |
| `zstd_compressed_block` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | PASS (R3, best R3) | 3 | — | — | $1.19 | shown | NATIVE_PASS 53/53 |
| `zstd_compressed_block` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | PASS (R3, best R3) | 3 | — | — | $1.11 | shown | NATIVE_PASS 53/53 |
| `zstd_compressed_block` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | PASS (R3, best R3) | 3 | — | — | $1.26 | shown | NATIVE_PASS 53/53 |
| `zstd_compressed_block` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | PASS (R4, best R4) | 4 | — | — | $1.56 | shown | NATIVE_PASS 53/53 |
| `zstd_compressed_block` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | PASS (R5, best R5) | 5 | — | — | $0.62 | shown | NATIVE_PASS 53/53 |
| `zstd_compressed_block` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $0.64 | — | not_run |
| `zstd_compressed_block` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (other) | 5 | — | — | $0.65 | — | not_run |
| `zstd_compressed_block` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.61 | — | not_run |
| `zstd_compressed_block` | `qwen/qwen4-max` | `arm64` | `exp_prompt` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.12 | — | not_run |
| `zstd_compressed_block` | `qwen/qwen4-max` | `arm64` | `exp_selfload` | FAIL (concrete_counterexample) | 5 | — | — | $0.37 | — | not_run |
| `zstd_compressed_block` | `qwen/qwen4-max` | `x86_64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.18 | — | not_run |
| `zstd_compressed_block` | `qwen/qwen4-max` | `x86_64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.16 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $1.21 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $1.42 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $1.16 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $1.17 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.42 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | PASS (R4, best R4) | 4 | 1.00 -> **1.00** | 1 B | $0.33 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.42 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (spec_need_open) | 5 | — | — | $0.38 | — | not_run |
| `zstd_frame_decode` | `qwen/qwen4-max` | `arm64` | `exp_prompt` | FAIL (place_error) | 5 | — | — | $0.12 | — | not_run |
| `zstd_frame_decode` | `qwen/qwen4-max` | `arm64` | `exp_selfload` | FAIL (stack_budget_exceeded) | 5 | — | — | $0.13 | — | not_run |
| `zstd_frame_decode` | `qwen/qwen4-max` | `x86_64` | `exp_prompt` | FAIL (other) | 5 | — | — | $0.10 | — | not_run |
| `zstd_frame_decode` | `qwen/qwen4-max` | `x86_64` | `exp_selfload` | FAIL (other) | 5 | — | — | $0.14 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `compile_or_parse_error` | 41 |
| `arith_need_entail` | 36 |
| `reg_alloc_no_free_reg` | 27 |
| `arith_need_compare` | 20 |
| `unsupported_spec_or_hl` | 12 |
| `place_error` | 11 |
| `other` | 7 |
| `spec_need_open` | 7 |
| `stack_budget_exceeded` | 3 |
| `concrete_counterexample` | 2 |
