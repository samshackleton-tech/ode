# Results: Pre-Registered Cold-Room Suite `crucible29-ode2-advice-c650`

- **Pre-registration commit:** `af86435b3e8d143e99714fc9225344feb0ce401b`
- **Finished (UTC):** `2026-12-15T18:32:42Z`
- **Strict pass rate:** **7/72** finished cells
- **Independent second verifier (`ode-verify2`):** **7/7** passing cells dual-verified
- **Real-silicon native harness:** **7/7** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **7/72** finished cells
- **Total rounds / API spend:** 72 rounds, **$18.54** USD

## Arm-by-Arm Controlled A/B Comparison

Each row summarizes all cells assigned to one experimental arm: pass rate, rounds and time to pass, API cost, and efficiency of verified code.

| Arm | Passes | Mean rounds (pass) | Mean tool s | Mean total s | Cost (USD) | Mean insns | Mean `cyc/B` | Mean saved regs | Mean stack B | Spills / `stack var` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `advice` | **2/36** | 1.00 | 51.17 | 112.6 | $9.13 | 1711.0 | — | — | — | — |
| `facts` | **5/36** | 1.00 | 55.61 | 117.9 | $9.41 | 1420.2 | — | — | — | — |

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `copy` | `anthropic/claude-haiku-5.5` | `x86_64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.01 | — | not_run |
| `copy` | `anthropic/claude-haiku-5.5` | `x86_64` | `facts` | FAIL (compile_or_parse_error) | 1 | — | — | $0.01 | — | not_run |
| `copy` | `openai/gpt-6.2-astra` | `x86_64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.49 | — | not_run |
| `copy` | `openai/gpt-6.2-astra` | `x86_64` | `facts` | FAIL (arith_need_entail) | 1 | — | — | $0.49 | — | not_run |
| `copy` | `openai/gpt-6.2-sol` | `x86_64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.11 | — | not_run |
| `copy` | `openai/gpt-6.2-sol` | `x86_64` | `facts` | FAIL (arith_need_entail) | 1 | — | — | $0.11 | — | not_run |
| `decode` | `anthropic/claude-haiku-5.5` | `arm64` | `advice` | FAIL (arith_need_compare) | 1 | — | — | $0.01 | — | not_run |
| `decode` | `anthropic/claude-haiku-5.5` | `arm64` | `facts` | FAIL (arith_need_compare) | 1 | — | — | $0.01 | — | not_run |
| `decode` | `openai/gpt-6.2-astra` | `arm64` | `advice` | FAIL (arith_need_compare) | 1 | — | — | $0.54 | — | not_run |
| `decode` | `openai/gpt-6.2-astra` | `arm64` | `facts` | FAIL (place_error) | 1 | — | — | $0.85 | — | not_run |
| `decode` | `openai/gpt-6.2-sol` | `arm64` | `advice` | FAIL (arith_need_compare) | 1 | — | — | $0.15 | — | not_run |
| `decode` | `openai/gpt-6.2-sol` | `arm64` | `facts` | FAIL (arith_need_compare) | 1 | — | — | $0.15 | — | not_run |
| `mul` | `anthropic/claude-haiku-5.5` | `x86_64` | `advice` | FAIL (spec_need_open) | 1 | — | — | $0.02 | — | not_run |
| `mul` | `anthropic/claude-haiku-5.5` | `x86_64` | `facts` | FAIL (call_contract_args) | 1 | — | — | $0.02 | — | not_run |
| `mul` | `openai/gpt-6.2-astra` | `x86_64` | `advice` | FAIL (spec_need_open) | 1 | — | — | $0.91 | — | not_run |
| `mul` | `openai/gpt-6.2-astra` | `x86_64` | `facts` | FAIL (spec_need_open) | 1 | — | — | $0.91 | — | not_run |
| `mul` | `openai/gpt-6.2-sol` | `x86_64` | `advice` | FAIL (spec_need_open) | 1 | — | — | $0.22 | — | not_run |
| `mul` | `openai/gpt-6.2-sol` | `x86_64` | `facts` | FAIL (spec_need_open) | 1 | — | — | $0.22 | — | not_run |
| `packed` | `anthropic/claude-haiku-5.5` | `x86_64` | `advice` | FAIL (arith_need_compare) | 1 | — | — | $0.01 | — | not_run |
| `packed` | `anthropic/claude-haiku-5.5` | `x86_64` | `facts` | FAIL (arith_need_entail) | 1 | — | — | $0.01 | — | not_run |
| `packed` | `openai/gpt-6.2-astra` | `x86_64` | `advice` | FAIL (arith_need_compare) | 1 | — | — | $0.64 | — | not_run |
| `packed` | `openai/gpt-6.2-astra` | `x86_64` | `facts` | FAIL (arith_need_compare) | 1 | — | — | $0.64 | — | not_run |
| `packed` | `openai/gpt-6.2-sol` | `x86_64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.16 | — | not_run |
| `packed` | `openai/gpt-6.2-sol` | `x86_64` | `facts` | FAIL (place_error) | 1 | — | — | $0.17 | — | not_run |
| `payload` | `anthropic/claude-haiku-5.5` | `arm64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.01 | — | not_run |
| `payload` | `anthropic/claude-haiku-5.5` | `arm64` | `facts` | FAIL (arith_need_entail) | 1 | — | — | $0.01 | — | not_run |
| `payload` | `openai/gpt-6.2-astra` | `arm64` | `advice` | FAIL (compile_or_parse_error) | 1 | — | — | $0.43 | — | not_run |
| `payload` | `openai/gpt-6.2-astra` | `arm64` | `facts` | PASS (R1, best R1) | 1 | — | — | $0.41 | shown | NATIVE_PASS 50/50 |
| `payload` | `openai/gpt-6.2-sol` | `arm64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.12 | — | not_run |
| `payload` | `openai/gpt-6.2-sol` | `arm64` | `facts` | PASS (R1, best R1) | 1 | — | — | $0.12 | shown | NATIVE_PASS 50/50 |
| `plus` | `anthropic/claude-haiku-5.5` | `x86_64` | `advice` | PASS (R1, best R1) | 1 | — | — | $0.01 | shown | NATIVE_PASS 26/26 |
| `plus` | `anthropic/claude-haiku-5.5` | `x86_64` | `facts` | PASS (R1, best R1) | 1 | — | — | $0.01 | shown | NATIVE_PASS 26/26 |
| `plus` | `openai/gpt-6.2-astra` | `x86_64` | `advice` | PASS (R1, best R1) | 1 | — | — | $0.73 | shown | NATIVE_PASS 26/26 |
| `plus` | `openai/gpt-6.2-astra` | `x86_64` | `facts` | PASS (R1, best R1) | 1 | — | — | $0.73 | shown | NATIVE_PASS 26/26 |
| `plus` | `openai/gpt-6.2-sol` | `x86_64` | `advice` | FAIL (place_error) | 1 | — | — | $0.17 | — | not_run |
| `plus` | `openai/gpt-6.2-sol` | `x86_64` | `facts` | PASS (R1, best R1) | 1 | — | — | $0.17 | shown | NATIVE_PASS 26/26 |
| `rank` | `anthropic/claude-haiku-5.5` | `arm64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.01 | — | not_run |
| `rank` | `anthropic/claude-haiku-5.5` | `arm64` | `facts` | FAIL (unsupported_spec_or_hl) | 1 | — | — | $0.01 | — | not_run |
| `rank` | `openai/gpt-6.2-astra` | `arm64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.49 | — | not_run |
| `rank` | `openai/gpt-6.2-astra` | `arm64` | `facts` | FAIL (arith_need_entail) | 1 | — | — | $0.50 | — | not_run |
| `rank` | `openai/gpt-6.2-sol` | `arm64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.13 | — | not_run |
| `rank` | `openai/gpt-6.2-sol` | `arm64` | `facts` | FAIL (arith_need_entail) | 1 | — | — | $0.13 | — | not_run |
| `raw` | `anthropic/claude-haiku-5.5` | `x86_64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.01 | — | not_run |
| `raw` | `anthropic/claude-haiku-5.5` | `x86_64` | `facts` | FAIL (unsupported_spec_or_hl) | 1 | — | — | $0.01 | — | not_run |
| `raw` | `openai/gpt-6.2-astra` | `x86_64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.48 | — | not_run |
| `raw` | `openai/gpt-6.2-astra` | `x86_64` | `facts` | FAIL (arith_need_entail) | 1 | — | — | $0.48 | — | not_run |
| `raw` | `openai/gpt-6.2-sol` | `x86_64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.13 | — | not_run |
| `raw` | `openai/gpt-6.2-sol` | `x86_64` | `facts` | FAIL (arith_need_entail) | 1 | — | — | $0.14 | — | not_run |
| `scan` | `anthropic/claude-haiku-5.5` | `arm64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.01 | — | not_run |
| `scan` | `anthropic/claude-haiku-5.5` | `arm64` | `facts` | FAIL (arith_need_entail) | 1 | — | — | $0.01 | — | not_run |
| `scan` | `openai/gpt-6.2-astra` | `arm64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.56 | — | not_run |
| `scan` | `openai/gpt-6.2-astra` | `arm64` | `facts` | FAIL (arith_need_entail) | 1 | — | — | $0.58 | — | not_run |
| `scan` | `openai/gpt-6.2-sol` | `arm64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.15 | — | not_run |
| `scan` | `openai/gpt-6.2-sol` | `arm64` | `facts` | FAIL (arith_need_entail) | 1 | — | — | $0.15 | — | not_run |
| `table` | `anthropic/claude-haiku-5.5` | `arm64` | `advice` | FAIL (place_error) | 1 | — | — | $0.01 | — | not_run |
| `table` | `anthropic/claude-haiku-5.5` | `arm64` | `facts` | FAIL (compile_or_parse_error) | 1 | — | — | $0.01 | — | not_run |
| `table` | `openai/gpt-6.2-astra` | `arm64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.52 | — | not_run |
| `table` | `openai/gpt-6.2-astra` | `arm64` | `facts` | FAIL (arith_need_entail) | 1 | — | — | $0.51 | — | not_run |
| `table` | `openai/gpt-6.2-sol` | `arm64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.14 | — | not_run |
| `table` | `openai/gpt-6.2-sol` | `arm64` | `facts` | FAIL (arith_need_entail) | 1 | — | — | $0.14 | — | not_run |
| `weights` | `anthropic/claude-haiku-5.5` | `x86_64` | `advice` | FAIL (arith_need_compare) | 1 | — | — | $0.01 | — | not_run |
| `weights` | `anthropic/claude-haiku-5.5` | `x86_64` | `facts` | FAIL (arith_need_entail) | 1 | — | — | $0.01 | — | not_run |
| `weights` | `openai/gpt-6.2-astra` | `x86_64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.59 | — | not_run |
| `weights` | `openai/gpt-6.2-astra` | `x86_64` | `facts` | FAIL (arith_need_entail) | 1 | — | — | $0.59 | — | not_run |
| `weights` | `openai/gpt-6.2-sol` | `x86_64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.17 | — | not_run |
| `weights` | `openai/gpt-6.2-sol` | `x86_64` | `facts` | FAIL (arith_need_entail) | 1 | — | — | $0.17 | — | not_run |
| `words` | `anthropic/claude-haiku-5.5` | `arm64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.02 | — | not_run |
| `words` | `anthropic/claude-haiku-5.5` | `arm64` | `facts` | FAIL (arith_need_entail) | 1 | — | — | $0.01 | — | not_run |
| `words` | `openai/gpt-6.2-astra` | `arm64` | `advice` | FAIL (spec_need_open) | 1 | — | — | $0.77 | — | not_run |
| `words` | `openai/gpt-6.2-astra` | `arm64` | `facts` | FAIL (spec_need_open) | 1 | — | — | $0.76 | — | not_run |
| `words` | `openai/gpt-6.2-sol` | `arm64` | `advice` | FAIL (arith_need_entail) | 1 | — | — | $0.20 | — | not_run |
| `words` | `openai/gpt-6.2-sol` | `arm64` | `facts` | FAIL (arith_need_entail) | 1 | — | — | $0.18 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 39 |
| `arith_need_compare` | 9 |
| `spec_need_open` | 7 |
| `place_error` | 4 |
| `compile_or_parse_error` | 3 |
| `unsupported_spec_or_hl` | 2 |
| `call_contract_args` | 1 |
