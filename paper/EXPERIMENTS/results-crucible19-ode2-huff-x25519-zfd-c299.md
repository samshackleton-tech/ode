# Results: Pre-Registered Cold-Room Suite `crucible19-ode2-huff-x25519-zfd-c299`

- **Pre-registration commit:** `98426565c61383b2a11c96a33f7098384eec3d60`
- **Finished (UTC):** `2026-12-11T05:16:04Z`
- **Strict pass rate:** **0/36** finished cells
- **Independent second verifier (`ode-verify2`):** **0/0** passing cells dual-verified
- **Real-silicon native harness:** **0/0** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **0/36** finished cells
- **Total rounds / API spend:** 180 rounds, **$25.28** USD

## Arm-by-Arm Controlled A/B Comparison

Each row summarizes all cells assigned to one experimental arm: pass rate, rounds and time to pass, API cost, and efficiency of verified code.

| Arm | Passes | Mean rounds (pass) | Mean tool s | Mean total s | Cost (USD) | Mean insns | Mean `cyc/B` | Mean saved regs | Mean stack B | Spills / `stack var` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `exp_prompt` | **0/18** | — | 6.00 | 333.8 | $12.78 | — | — | — | — | — |
| `exp_selfload` | **0/18** | — | 5.08 | 319.9 | $12.50 | — | — | — | — | — |

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.06 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.04 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.05 | — | not_run |
| `x25519` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.05 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $1.39 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $1.49 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $1.87 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $1.56 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (arith_need_entail) | 5 | — | — | $0.49 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.62 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (other) | 5 | — | — | $0.66 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $0.61 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.04 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.03 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.04 | — | not_run |
| `zstd_frame_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.04 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $1.13 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $1.18 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $1.33 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (arith_need_compare) | 5 | — | — | $1.30 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $0.39 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (compile_or_parse_error) | 5 | — | — | $0.38 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.46 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.44 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_prompt` | FAIL (arith_need_compare) | 5 | — | — | $0.03 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `arm64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.04 | — | not_run |
| `zstd_huffman_literals` | `anthropic/claude-haiku-5.5` | `x86_64` | `exp_selfload` | FAIL (arith_need_entail) | 5 | — | — | $0.03 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `exp_prompt` | FAIL (calling_syntax_error) | 5 | — | — | $1.76 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `exp_selfload` | FAIL (unsupported_spec_or_hl) | 5 | — | — | $1.62 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $1.82 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `exp_selfload` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $1.91 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `exp_prompt` | FAIL (compile_or_parse_error) | 5 | — | — | $0.58 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `exp_selfload` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.58 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `exp_prompt` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.65 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `exp_selfload` | FAIL (reg_alloc_no_free_reg) | 5 | — | — | $0.59 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `compile_or_parse_error` | 82 |
| `unsupported_spec_or_hl` | 38 |
| `reg_alloc_no_free_reg` | 17 |
| `trace_refusal` | 16 |
| `arith_need_compare` | 9 |
| `arith_need_entail` | 7 |
| `output_token_limit` | 4 |
| `no_candidate` | 3 |
| `output_token_limit_partial` | 2 |
| `calling_syntax_error` | 1 |
| `other` | 1 |
