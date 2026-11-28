# Results: Pre-Registered Cold-Room Suite `hl-default-v12-gemini`

- **Pre-registration commit:** `eca3941a89959918b82f8b5145d4fcdedd4b0cd5`
- **Finished (UTC):** `2026-11-28T21:54:49Z`
- **Strict pass rate:** **10/18** finished cells
- **Independent second verifier (`verify2.py`):** **10/10** passing cells dual-verified
- **Real-silicon native harness:** **10/10** passing cells executed and passed on matching hardware
- **Total rounds / API spend:** 68 rounds, **$12.40** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `verify2.py` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `verify2.py` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `blake3_compress1` | `google/gemini-4-neon` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 5.47 -> **5.47** | 64 B | $0.79 | shown | NATIVE_PASS 201/201 |
| `blake3_compress1` | `google/gemini-4-neon` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 4.35 -> **4.35** | 64 B | $0.52 | shown | NATIVE_PASS 201/201 |
| `blake3_compress_4way` | `google/gemini-4-neon` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.93 -> **1.93** | 256 B | $0.83 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `google/gemini-4-neon` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.61 | — | not_run |
| `chacha20_4way` | `google/gemini-4-neon` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.63 -> **2.63** | 256 B | $0.25 | shown | NATIVE_PASS 98/98 |
| `chacha20_4way` | `google/gemini-4-neon` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 2.04 -> **2.04** | 256 B | $0.58 | shown | NATIVE_PASS 98/98 |
| `ct_base64_decode` | `google/gemini-4-neon` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.98 | — | not_run |
| `ct_base64_decode` | `google/gemini-4-neon` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.81 | — | not_run |
| `der_valid` | `google/gemini-4-neon` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.18 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `google/gemini-4-neon` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.22 | shown | NATIVE_PASS 257/257 |
| `ebpf` | `google/gemini-4-neon` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.06 -> **0.06** | 458 B | $0.26 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `google/gemini-4-neon` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.87 | — | not_run |
| `ipv4_valid` | `google/gemini-4-neon` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 0.50 -> **0.50** | 4 B | $0.83 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `google/gemini-4-neon` | `x86_64` | `ode` | FAIL (other) | 7 | — | — | $1.28 | — | not_run |
| `sha256_4way` | `google/gemini-4-neon` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.02 -> **1.02** | 256 B | $0.56 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `google/gemini-4-neon` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.61 | — | not_run |
| `verifier_farkas_arena` | `google/gemini-4-neon` | `arm64` | `ode` | FAIL (output_token_limit) | 7 | — | — | $1.35 | — | not_run |
| `verifier_farkas_arena` | `google/gemini-4-neon` | `x86_64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.85 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `compile_or_parse_error` | 16 |
| `arith_need_entail` | 13 |
| `output_token_limit` | 12 |
| `other` | 9 |
| `arith_need_compare` | 4 |
| `spec_need_open` | 3 |
| `trace_refusal` | 1 |
