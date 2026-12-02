# Results: Pre-Registered Cold-Room Suite `ergo-low-v24`

- **Pre-registration commit:** `a2c4759f3043f7c993fad4c18e9d439820acbf2f`
- **Finished (UTC):** `2026-12-02T00:25:34Z`
- **Strict pass rate:** **2/18** finished cells
- **Independent second verifier (`ode-verify2`):** **2/2** passing cells dual-verified
- **Real-silicon native harness:** **2/2** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **2/18** finished cells
- **Total rounds / API spend:** 36 rounds, **$3.96** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `blake3_compress_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `blake3_compress_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `ct_base64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `ct_base64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `der_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `der_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `dns_qname_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `dns_qname_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.20 | shown | NATIVE_PASS 1342/1342 |
| `ebpf` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `ebpf` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.23 | — | not_run |
| `ipv4_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `ipv4_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 1.00 -> **1.00** | 4 B | $0.21 | shown | NATIVE_PASS 607/607 |
| `sha256_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `sha256_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.23 | — | not_run |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `arm64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.22 | — | not_run |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (output_token_limit) | 2 | — | — | $0.23 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `output_token_limit` | 34 |
