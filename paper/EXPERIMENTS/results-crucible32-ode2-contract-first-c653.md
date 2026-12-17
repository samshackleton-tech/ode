# Results: Pre-Registered Cold-Room Suite `crucible32-ode2-contract-first-c653`

- **Pre-registration commit:** `400187ed8bfea22476b4104a7cc04eba60e671b8`
- **Finished (UTC):** `2026-12-16T16:17:01Z`
- **Strict pass rate:** **67/96** finished cells
- **Independent second verifier (`ode-verify2`):** 67 successful audits, including late results
- **Real-silicon native harness:** 67 passes on matching hardware, including late results
- **Dual-verified + native intersection:** **67/96** finished cells
- **Total rounds / API spend:** 1147 rounds, **$167.94** USD

### Time to a working library

A miss counts as 720 seconds. The columns count complete deliveries by each time, out of 48 assignments per workflow.

| Workflow | Mean wait | 120 s | 300 s | 600 s | 720 s | Late passes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| current | 342.74 s | 19 | 26 | 31 | 34 | 0 |
| headers | 329.29 s | 19 | 27 | 32 | 33 | 0 |

Mean seconds saved per assignment by headers: +13.45.
Pairs delivered on time: both 31, current only 3, headers only 2, neither 12.

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `radix64_crc` | `openai/gpt-6.2-astra` | `arm64` | `current_w1` | PASS (28.159 s) | 1 | — | — | $0.25 | shown | NATIVE_PASS 6040/6040 |
| `radix64_crc` | `openai/gpt-6.2-astra` | `arm64` | `current_w2` | PASS (27.908 s) | 1 | — | — | $0.10 | shown | NATIVE_PASS 6040/6040 |
| `radix64_crc` | `openai/gpt-6.2-astra` | `arm64` | `headers_w1` | PASS (26.230 s) | 1 | — | — | $0.23 | shown | NATIVE_PASS 6040/6040 |
| `radix64_crc` | `openai/gpt-6.2-astra` | `arm64` | `headers_w2` | PASS (28.082 s) | 1 | — | — | $0.10 | shown | NATIVE_PASS 6040/6040 |
| `radix64_crc` | `openai/gpt-6.2-astra` | `x86_64` | `current_w1` | PASS (29.156 s) | 1 | — | — | $0.30 | shown | NATIVE_PASS 6040/6040 |
| `radix64_crc` | `openai/gpt-6.2-astra` | `x86_64` | `current_w2` | PASS (24.940 s) | 1 | — | — | $0.27 | shown | NATIVE_PASS 6040/6040 |
| `radix64_crc` | `openai/gpt-6.2-astra` | `x86_64` | `headers_w1` | PASS (27.620 s) | 1 | — | — | $0.29 | shown | NATIVE_PASS 6040/6040 |
| `radix64_crc` | `openai/gpt-6.2-astra` | `x86_64` | `headers_w2` | PASS (25.033 s) | 1 | — | — | $0.27 | shown | NATIVE_PASS 6040/6040 |
| `radix64_crc` | `openai/gpt-6.2-sol` | `arm64` | `current_w1` | PASS (42.780 s) | 4 | — | — | $0.10 | shown | NATIVE_PASS 6040/6040 |
| `radix64_crc` | `openai/gpt-6.2-sol` | `arm64` | `current_w2` | PASS (51.553 s) | 7 | — | — | $0.10 | shown | NATIVE_PASS 6040/6040 |
| `radix64_crc` | `openai/gpt-6.2-sol` | `arm64` | `headers_w1` | PASS (38.673 s) | 1 | — | — | $0.11 | shown | NATIVE_PASS 6040/6040 |
| `radix64_crc` | `openai/gpt-6.2-sol` | `arm64` | `headers_w2` | PASS (81.021 s) | 1 | — | — | $0.23 | shown | NATIVE_PASS 6040/6040 |
| `radix64_crc` | `openai/gpt-6.2-sol` | `x86_64` | `current_w1` | PASS (65.511 s) | 8 | — | — | $0.22 | shown | NATIVE_PASS 6040/6040 |
| `radix64_crc` | `openai/gpt-6.2-sol` | `x86_64` | `current_w2` | PASS (68.794 s) | 7 | — | — | $0.18 | shown | NATIVE_PASS 6040/6040 |
| `radix64_crc` | `openai/gpt-6.2-sol` | `x86_64` | `headers_w1` | PASS (84.114 s) | 1 | — | — | $0.29 | shown | NATIVE_PASS 6040/6040 |
| `radix64_crc` | `openai/gpt-6.2-sol` | `x86_64` | `headers_w2` | PASS (74.954 s) | 6 | — | — | $0.26 | shown | NATIVE_PASS 6040/6040 |
| `ustar_file` | `openai/gpt-6.2-astra` | `arm64` | `current_w1` | PASS (480.682 s) | 79 | — | — | $3.81 | shown | NATIVE_PASS 2050/2050 |
| `ustar_file` | `openai/gpt-6.2-astra` | `arm64` | `current_w2` | PASS (533.303 s) | 4 | — | — | $6.38 | shown | NATIVE_PASS 2050/2050 |
| `ustar_file` | `openai/gpt-6.2-astra` | `arm64` | `headers_w1` | PASS (609.662 s) | 57 | — | — | $6.46 | shown | NATIVE_PASS 2050/2050 |
| `ustar_file` | `openai/gpt-6.2-astra` | `arm64` | `headers_w2` | PASS (380.449 s) | 52 | — | — | $3.59 | shown | NATIVE_PASS 2050/2050 |
| `ustar_file` | `openai/gpt-6.2-astra` | `x86_64` | `current_w1` | MISS (window_closed) | 132 | — | — | $6.66 | — | not_run |
| `ustar_file` | `openai/gpt-6.2-astra` | `x86_64` | `current_w2` | PASS (657.327 s) | 109 | — | — | $5.28 | shown | NATIVE_PASS 2050/2050 |
| `ustar_file` | `openai/gpt-6.2-astra` | `x86_64` | `headers_w1` | PASS (206.630 s) | 26 | — | — | $2.37 | shown | NATIVE_PASS 2050/2050 |
| `ustar_file` | `openai/gpt-6.2-astra` | `x86_64` | `headers_w2` | PASS (407.304 s) | 5 | — | — | $4.66 | shown | NATIVE_PASS 2050/2050 |
| `ustar_file` | `openai/gpt-6.2-sol` | `arm64` | `current_w1` | MISS (window_closed) | 146 | — | — | $1.81 | — | not_run |
| `ustar_file` | `openai/gpt-6.2-sol` | `arm64` | `current_w2` | PASS (251.061 s) | 42 | — | — | $0.59 | shown | NATIVE_PASS 2050/2050 |
| `ustar_file` | `openai/gpt-6.2-sol` | `arm64` | `headers_w1` | PASS (422.611 s) | 39 | — | — | $0.91 | shown | NATIVE_PASS 2050/2050 |
| `ustar_file` | `openai/gpt-6.2-sol` | `arm64` | `headers_w2` | PASS (122.369 s) | 2 | — | — | $0.31 | shown | NATIVE_PASS 2050/2050 |
| `ustar_file` | `openai/gpt-6.2-sol` | `x86_64` | `current_w1` | PASS (271.145 s) | 10 | — | — | $1.12 | shown | NATIVE_PASS 2050/2050 |
| `ustar_file` | `openai/gpt-6.2-sol` | `x86_64` | `current_w2` | PASS (309.956 s) | 41 | — | — | $0.99 | shown | NATIVE_PASS 2050/2050 |
| `ustar_file` | `openai/gpt-6.2-sol` | `x86_64` | `headers_w1` | PASS (348.055 s) | 2 | — | — | $1.40 | shown | NATIVE_PASS 2050/2050 |
| `ustar_file` | `openai/gpt-6.2-sol` | `x86_64` | `headers_w2` | MISS (window_closed) | 64 | — | — | $1.66 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `current_w1` | PASS (406.170 s) | 1 | — | — | $3.90 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `current_w2` | PASS (279.114 s) | 2 | — | — | $1.26 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `headers_w1` | PASS (200.266 s) | 1 | — | — | $1.45 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `headers_w2` | PASS (186.620 s) | 2 | — | — | $1.40 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `current_w1` | PASS (609.064 s) | 1 | — | — | $3.50 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `current_w2` | MISS (window_closed) | 3 | — | — | $7.26 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `headers_w1` | PASS (448.137 s) | 1 | — | — | $1.73 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `headers_w2` | MISS (window_closed) | 2 | — | — | $5.79 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `current_w1` | MISS (window_closed) | 10 | — | — | $0.69 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `current_w2` | MISS (window_closed) | 6 | — | — | $0.74 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `headers_w1` | MISS (window_closed) | 2 | — | — | $0.80 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `headers_w2` | MISS (window_closed) | 3 | — | — | $0.52 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `current_w1` | MISS (window_closed) | 7 | — | — | $3.70 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `current_w2` | MISS (window_closed) | 9 | — | — | $1.28 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `headers_w1` | MISS (voluntary_stop) | 5 | — | — | $1.67 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `headers_w2` | MISS (window_closed) | 4 | — | — | $1.55 | — | not_run |
| `zlib_stored` | `openai/gpt-6.2-astra` | `arm64` | `current_w1` | PASS (23.231 s) | 1 | — | — | $0.23 | shown | NATIVE_PASS 6519/6519 |
| `zlib_stored` | `openai/gpt-6.2-astra` | `arm64` | `current_w2` | PASS (25.261 s) | 1 | — | — | $0.08 | shown | NATIVE_PASS 6519/6519 |
| `zlib_stored` | `openai/gpt-6.2-astra` | `arm64` | `headers_w1` | PASS (23.622 s) | 1 | — | — | $0.23 | shown | NATIVE_PASS 6519/6519 |
| `zlib_stored` | `openai/gpt-6.2-astra` | `arm64` | `headers_w2` | PASS (25.599 s) | 2 | — | — | $0.12 | shown | NATIVE_PASS 6519/6519 |
| `zlib_stored` | `openai/gpt-6.2-astra` | `x86_64` | `current_w1` | PASS (19.753 s) | 1 | — | — | $0.31 | shown | NATIVE_PASS 6519/6519 |
| `zlib_stored` | `openai/gpt-6.2-astra` | `x86_64` | `current_w2` | PASS (16.500 s) | 1 | — | — | $0.09 | shown | NATIVE_PASS 6519/6519 |
| `zlib_stored` | `openai/gpt-6.2-astra` | `x86_64` | `headers_w1` | PASS (21.798 s) | 1 | — | — | $0.31 | shown | NATIVE_PASS 6519/6519 |
| `zlib_stored` | `openai/gpt-6.2-astra` | `x86_64` | `headers_w2` | PASS (17.924 s) | 1 | — | — | $0.09 | shown | NATIVE_PASS 6519/6519 |
| `zlib_stored` | `openai/gpt-6.2-sol` | `arm64` | `current_w1` | PASS (21.898 s) | 1 | — | — | $0.06 | shown | NATIVE_PASS 6519/6519 |
| `zlib_stored` | `openai/gpt-6.2-sol` | `arm64` | `current_w2` | PASS (25.893 s) | 1 | — | — | $0.03 | shown | NATIVE_PASS 6519/6519 |
| `zlib_stored` | `openai/gpt-6.2-sol` | `arm64` | `headers_w1` | PASS (45.431 s) | 1 | — | — | $0.10 | shown | NATIVE_PASS 6519/6519 |
| `zlib_stored` | `openai/gpt-6.2-sol` | `arm64` | `headers_w2` | PASS (23.971 s) | 1 | — | — | $0.03 | shown | NATIVE_PASS 6519/6519 |
| `zlib_stored` | `openai/gpt-6.2-sol` | `x86_64` | `current_w1` | PASS (36.252 s) | 2 | — | — | $0.15 | shown | NATIVE_PASS 6519/6519 |
| `zlib_stored` | `openai/gpt-6.2-sol` | `x86_64` | `current_w2` | PASS (37.956 s) | 2 | — | — | $0.07 | shown | NATIVE_PASS 6519/6519 |
| `zlib_stored` | `openai/gpt-6.2-sol` | `x86_64` | `headers_w1` | PASS (34.851 s) | 1 | — | — | $0.14 | shown | NATIVE_PASS 6519/6519 |
| `zlib_stored` | `openai/gpt-6.2-sol` | `x86_64` | `headers_w2` | PASS (27.637 s) | 2 | — | — | $0.05 | shown | NATIVE_PASS 6519/6519 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `current_w1` | PASS (116.002 s) | 3 | — | — | $0.89 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `current_w2` | PASS (126.207 s) | 2 | — | — | $0.72 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `headers_w1` | PASS (97.513 s) | 1 | — | — | $0.68 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `headers_w2` | MISS (window_closed) | 12 | — | — | $7.93 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `current_w1` | PASS (95.532 s) | 3 | — | — | $0.87 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `current_w2` | PASS (113.143 s) | 3 | — | — | $1.29 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `headers_w1` | PASS (133.835 s) | 3 | — | — | $1.10 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `headers_w2` | PASS (94.591 s) | 2 | — | — | $0.87 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `current_w1` | PASS (179.733 s) | 2 | — | — | $0.49 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `current_w2` | PASS (123.694 s) | 2 | — | — | $0.29 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `headers_w1` | PASS (270.182 s) | 1 | — | — | $0.53 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `headers_w2` | PASS (217.934 s) | 2 | — | — | $0.40 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `current_w1` | PASS (285.766 s) | 4 | — | — | $0.68 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `current_w2` | PASS (359.115 s) | 3 | — | — | $0.53 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `headers_w1` | PASS (100.250 s) | 2 | — | — | $0.32 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `headers_w2` | PASS (153.188 s) | 5 | — | — | $0.50 | shown | NATIVE_PASS 50/50 |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `current_w1` | MISS (window_closed) | 5 | — | — | $4.07 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `current_w2` | MISS (window_closed) | 2 | — | — | $3.22 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `headers_w1` | MISS (window_closed) | 5 | — | — | $5.53 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `headers_w2` | MISS (window_closed) | 17 | — | — | $4.61 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `current_w1` | MISS (window_closed) | 26 | — | — | $4.27 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `current_w2` | PASS (629.060 s) | 7 | — | — | $2.71 | shown | NATIVE_PASS 56/56 |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `headers_w1` | MISS (window_closed) | 18 | — | — | $4.57 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `headers_w2` | MISS (window_closed) | 3 | — | — | $6.57 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `current_w1` | MISS (window_closed) | 16 | — | — | $3.90 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `current_w2` | MISS (window_closed) | 14 | — | — | $1.34 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `headers_w1` | MISS (window_closed) | 2 | — | — | $1.19 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `headers_w2` | MISS (window_closed) | 19 | — | — | $1.36 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `current_w1` | MISS (window_closed) | 12 | — | — | $5.00 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `current_w2` | MISS (window_closed) | 7 | — | — | $2.11 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `headers_w1` | MISS (window_closed) | 3 | — | — | $5.77 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `headers_w2` | MISS (window_closed) | 9 | — | — | $2.98 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_compare` | 448 |
| `arith_need_entail` | 342 |
| `compile_or_parse_error` | 122 |
| `arith_need_below` | 95 |
| `call_contract_args` | 21 |
| `place_error` | 18 |
| `spec_need_open` | 13 |
| `reg_alloc_no_free_reg` | 4 |
| `trace_refusal` | 4 |
| `unsupported_spec_or_hl` | 4 |
| `repeat_submission` | 3 |
| `spec_condition_not_decided` | 2 |
| `call_write_contract` | 1 |
| `other` | 1 |
| `spec_depth_limit` | 1 |
| `stack_budget_exceeded` | 1 |
