# Results: Pre-Registered Cold-Room Suite `crucible28-ode2-repair-c649`

- **Pre-registration commit:** `41711f9ff67701b2c12b95d7ad6eac03181ca87c`
- **Finished (UTC):** `2026-12-15T16:50:24Z`
- **Strict pass rate:** **9/48** finished cells
- **Independent second verifier (`ode-verify2`):** **9/9** passing cells dual-verified
- **Real-silicon native harness:** **9/9** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **9/48** finished cells
- **Total rounds / API spend:** 48 rounds, **$12.10** USD

## Arm-by-Arm Controlled A/B Comparison

Each row summarizes all cells assigned to one experimental arm: pass rate, rounds and time to pass, API cost, and efficiency of verified code.

| Arm | Passes | Mean rounds (pass) | Mean tool s | Mean total s | Cost (USD) | Mean insns | Mean `cyc/B` | Mean saved regs | Mean stack B | Spills / `stack var` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `new` | **5/24** | 1.00 | 78.48 | 139.6 | $6.17 | 1426.6 | — | — | — | — |
| `old` | **4/24** | 1.00 | 76.79 | 135.8 | $5.93 | 1535.2 | — | — | — | — |

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `copy` | `anthropic/claude-haiku-5.5` | `x86_64` | `new` | FAIL (arith_need_entail) | 1 | — | — | $0.01 | — | not_run |
| `copy` | `anthropic/claude-haiku-5.5` | `x86_64` | `old` | FAIL (arith_need_entail) | 1 | — | — | $0.01 | — | not_run |
| `copy` | `openai/gpt-6.2-astra` | `x86_64` | `new` | FAIL (arith_need_entail) | 1 | — | — | $0.48 | — | not_run |
| `copy` | `openai/gpt-6.2-astra` | `x86_64` | `old` | FAIL (arith_need_entail) | 1 | — | — | $0.49 | — | not_run |
| `copy` | `openai/gpt-6.2-sol` | `x86_64` | `new` | FAIL (arith_need_entail) | 1 | — | — | $0.11 | — | not_run |
| `copy` | `openai/gpt-6.2-sol` | `x86_64` | `old` | FAIL (arith_need_entail) | 1 | — | — | $0.11 | — | not_run |
| `decode` | `anthropic/claude-haiku-5.5` | `arm64` | `new` | FAIL (arith_need_compare) | 1 | — | — | $0.01 | — | not_run |
| `decode` | `anthropic/claude-haiku-5.5` | `arm64` | `old` | FAIL (arith_need_entail) | 1 | — | — | $0.01 | — | not_run |
| `decode` | `openai/gpt-6.2-astra` | `arm64` | `new` | FAIL (arith_need_compare) | 1 | — | — | $0.53 | — | not_run |
| `decode` | `openai/gpt-6.2-astra` | `arm64` | `old` | FAIL (arith_need_entail) | 1 | — | — | $0.57 | — | not_run |
| `decode` | `openai/gpt-6.2-sol` | `arm64` | `new` | FAIL (arith_need_compare) | 1 | — | — | $0.15 | — | not_run |
| `decode` | `openai/gpt-6.2-sol` | `arm64` | `old` | FAIL (place_error) | 1 | — | — | $0.15 | — | not_run |
| `payload` | `anthropic/claude-haiku-5.5` | `arm64` | `new` | FAIL (arith_need_entail) | 1 | — | — | $0.01 | — | not_run |
| `payload` | `anthropic/claude-haiku-5.5` | `arm64` | `old` | FAIL (arith_need_entail) | 1 | — | — | $0.01 | — | not_run |
| `payload` | `openai/gpt-6.2-astra` | `arm64` | `new` | PASS (R1, best R1) | 1 | — | — | $0.67 | shown | NATIVE_PASS 50/50 |
| `payload` | `openai/gpt-6.2-astra` | `arm64` | `old` | FAIL (compile_or_parse_error) | 1 | — | — | $0.42 | — | not_run |
| `payload` | `openai/gpt-6.2-sol` | `arm64` | `new` | PASS (R1, best R1) | 1 | — | — | $0.12 | shown | NATIVE_PASS 50/50 |
| `payload` | `openai/gpt-6.2-sol` | `arm64` | `old` | PASS (R1, best R1) | 1 | — | — | $0.12 | shown | NATIVE_PASS 50/50 |
| `plus` | `anthropic/claude-haiku-5.5` | `x86_64` | `new` | PASS (R1, best R1) | 1 | — | — | $0.01 | shown | NATIVE_PASS 26/26 |
| `plus` | `anthropic/claude-haiku-5.5` | `x86_64` | `old` | PASS (R1, best R1) | 1 | — | — | $0.01 | shown | NATIVE_PASS 26/26 |
| `plus` | `openai/gpt-6.2-astra` | `x86_64` | `new` | PASS (R1, best R1) | 1 | — | — | $0.73 | shown | NATIVE_PASS 26/26 |
| `plus` | `openai/gpt-6.2-astra` | `x86_64` | `old` | PASS (R1, best R1) | 1 | — | — | $0.72 | shown | NATIVE_PASS 26/26 |
| `plus` | `openai/gpt-6.2-sol` | `x86_64` | `new` | PASS (R1, best R1) | 1 | — | — | $0.17 | shown | NATIVE_PASS 26/26 |
| `plus` | `openai/gpt-6.2-sol` | `x86_64` | `old` | PASS (R1, best R1) | 1 | — | — | $0.17 | shown | NATIVE_PASS 26/26 |
| `scan` | `anthropic/claude-haiku-5.5` | `arm64` | `new` | FAIL (arith_need_entail) | 1 | — | — | $0.01 | — | not_run |
| `scan` | `anthropic/claude-haiku-5.5` | `arm64` | `old` | FAIL (compile_or_parse_error) | 1 | — | — | $0.01 | — | not_run |
| `scan` | `openai/gpt-6.2-astra` | `arm64` | `new` | FAIL (arith_need_entail) | 1 | — | — | $0.59 | — | not_run |
| `scan` | `openai/gpt-6.2-astra` | `arm64` | `old` | FAIL (arith_need_entail) | 1 | — | — | $0.58 | — | not_run |
| `scan` | `openai/gpt-6.2-sol` | `arm64` | `new` | FAIL (arith_need_entail) | 1 | — | — | $0.15 | — | not_run |
| `scan` | `openai/gpt-6.2-sol` | `arm64` | `old` | FAIL (arith_need_entail) | 1 | — | — | $0.14 | — | not_run |
| `table` | `anthropic/claude-haiku-5.5` | `arm64` | `new` | FAIL (arith_need_entail) | 1 | — | — | $0.01 | — | not_run |
| `table` | `anthropic/claude-haiku-5.5` | `arm64` | `old` | FAIL (arith_need_entail) | 1 | — | — | $0.01 | — | not_run |
| `table` | `openai/gpt-6.2-astra` | `arm64` | `new` | FAIL (arith_need_entail) | 1 | — | — | $0.52 | — | not_run |
| `table` | `openai/gpt-6.2-astra` | `arm64` | `old` | FAIL (arith_need_entail) | 1 | — | — | $0.51 | — | not_run |
| `table` | `openai/gpt-6.2-sol` | `arm64` | `new` | FAIL (arith_need_entail) | 1 | — | — | $0.14 | — | not_run |
| `table` | `openai/gpt-6.2-sol` | `arm64` | `old` | FAIL (arith_need_entail) | 1 | — | — | $0.15 | — | not_run |
| `weights` | `anthropic/claude-haiku-5.5` | `x86_64` | `new` | FAIL (arith_need_compare) | 1 | — | — | $0.01 | — | not_run |
| `weights` | `anthropic/claude-haiku-5.5` | `x86_64` | `old` | FAIL (arith_need_entail) | 1 | — | — | $0.01 | — | not_run |
| `weights` | `openai/gpt-6.2-astra` | `x86_64` | `new` | FAIL (arith_need_entail) | 1 | — | — | $0.59 | — | not_run |
| `weights` | `openai/gpt-6.2-astra` | `x86_64` | `old` | FAIL (arith_need_entail) | 1 | — | — | $0.59 | — | not_run |
| `weights` | `openai/gpt-6.2-sol` | `x86_64` | `new` | FAIL (arith_need_entail) | 1 | — | — | $0.17 | — | not_run |
| `weights` | `openai/gpt-6.2-sol` | `x86_64` | `old` | FAIL (arith_need_entail) | 1 | — | — | $0.17 | — | not_run |
| `words` | `anthropic/claude-haiku-5.5` | `arm64` | `new` | FAIL (arith_need_entail) | 1 | — | — | $0.01 | — | not_run |
| `words` | `anthropic/claude-haiku-5.5` | `arm64` | `old` | FAIL (arith_need_entail) | 1 | — | — | $0.02 | — | not_run |
| `words` | `openai/gpt-6.2-astra` | `arm64` | `new` | FAIL (spec_need_open) | 1 | — | — | $0.75 | — | not_run |
| `words` | `openai/gpt-6.2-astra` | `arm64` | `old` | FAIL (spec_need_open) | 1 | — | — | $0.76 | — | not_run |
| `words` | `openai/gpt-6.2-sol` | `arm64` | `new` | FAIL (spec_need_open) | 1 | — | — | $0.20 | — | not_run |
| `words` | `openai/gpt-6.2-sol` | `arm64` | `old` | FAIL (spec_need_open) | 1 | — | — | $0.19 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 28 |
| `arith_need_compare` | 4 |
| `spec_need_open` | 4 |
| `compile_or_parse_error` | 2 |
| `place_error` | 1 |
