# Results: Pre-Registered Cold-Room Suite `crucible31-ode2-incremental-c652`

- **Pre-registration commit:** `b9daf091551340a5d7f37e89f2d246159466a3c6`
- **Finished (UTC):** `2026-12-16T05:48:04Z`
- **Strict pass rate:** **104/144** finished cells
- **Independent second verifier (`ode-verify2`):** 105 successful audits, including late results
- **Real-silicon native harness:** 105 passes on matching hardware, including late results
- **Dual-verified + native intersection:** **104/144** finished cells
- **Total rounds / API spend:** 801 rounds, **$148.12** USD

### Time to a working library

A miss counts as 720 seconds. The columns count complete deliveries by each time, out of 48 assignments per workflow.

| Workflow | Mean wait | 120 s | 300 s | 600 s | 720 s | Late passes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| editor | 251.00 s | 26 | 34 | 35 | 37 | 0 |
| split | 271.63 s | 28 | 32 | 33 | 34 | 0 |
| shared | 278.77 s | 26 | 31 | 33 | 33 | 1 |

Mean seconds saved per assignment (positive favors the first workflow):

- shared over editor: -27.76 s
- split over editor: -20.63 s
- shared over split: -7.13 s

Timely deliveries within triplets: editor: 2, editor+shared: 2, editor+split: 3, editor+split+shared: 30, none: 10, split+shared: 1.

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `editor_w1` | PASS (14.501 s) | 1 | — | — | $0.23 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `editor_w2` | PASS (10.253 s) | 1 | — | — | $0.20 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `shared_w1` | PASS (13.276 s) | 1 | — | — | $0.05 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `shared_w2` | PASS (11.453 s) | 1 | — | — | $0.20 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `split_w1` | PASS (11.681 s) | 1 | — | — | $0.20 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `split_w2` | PASS (11.441 s) | 1 | — | — | $0.20 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `editor_w1` | PASS (15.816 s) | 1 | — | — | $0.24 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `editor_w2` | PASS (17.602 s) | 1 | — | — | $0.27 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `shared_w1` | PASS (21.415 s) | 1 | — | — | $0.11 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `shared_w2` | PASS (16.430 s) | 1 | — | — | $0.24 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `split_w1` | PASS (15.633 s) | 1 | — | — | $0.23 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `split_w2` | PASS (16.258 s) | 1 | — | — | $0.05 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-sol` | `arm64` | `editor_w1` | PASS (58.109 s) | 3 | — | — | $0.15 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-sol` | `arm64` | `editor_w2` | PASS (42.926 s) | 2 | — | — | $0.07 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-sol` | `arm64` | `shared_w1` | PASS (26.319 s) | 1 | — | — | $0.08 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-sol` | `arm64` | `shared_w2` | PASS (19.429 s) | 2 | — | — | $0.03 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-sol` | `arm64` | `split_w1` | PASS (18.047 s) | 1 | — | — | $0.05 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-sol` | `arm64` | `split_w2` | PASS (36.236 s) | 1 | — | — | $0.05 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-sol` | `x86_64` | `editor_w1` | PASS (35.717 s) | 1 | — | — | $0.10 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-sol` | `x86_64` | `editor_w2` | PASS (34.775 s) | 1 | — | — | $0.12 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-sol` | `x86_64` | `shared_w1` | PASS (36.359 s) | 1 | — | — | $0.12 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-sol` | `x86_64` | `shared_w2` | PASS (17.570 s) | 1 | — | — | $0.02 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-sol` | `x86_64` | `split_w1` | PASS (31.137 s) | 1 | — | — | $0.09 | shown | NATIVE_PASS 1281/1281 |
| `base64_decode` | `openai/gpt-6.2-sol` | `x86_64` | `split_w2` | PASS (23.359 s) | 1 | — | — | $0.04 | shown | NATIVE_PASS 1281/1281 |
| `png_chunk` | `openai/gpt-6.2-astra` | `arm64` | `editor_w1` | PASS (27.279 s) | 1 | — | — | $0.36 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-astra` | `arm64` | `editor_w2` | PASS (15.004 s) | 1 | — | — | $0.21 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-astra` | `arm64` | `shared_w1` | PASS (12.752 s) | 1 | — | — | $0.21 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-astra` | `arm64` | `shared_w2` | PASS (15.168 s) | 1 | — | — | $0.20 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-astra` | `arm64` | `split_w1` | PASS (15.131 s) | 1 | — | — | $0.21 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-astra` | `arm64` | `split_w2` | PASS (15.168 s) | 1 | — | — | $0.06 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-astra` | `x86_64` | `editor_w1` | PASS (11.321 s) | 1 | — | — | $0.26 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-astra` | `x86_64` | `editor_w2` | PASS (20.751 s) | 1 | — | — | $0.05 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-astra` | `x86_64` | `shared_w1` | PASS (13.312 s) | 1 | — | — | $0.26 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-astra` | `x86_64` | `shared_w2` | PASS (32.723 s) | 1 | — | — | $0.09 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-astra` | `x86_64` | `split_w1` | PASS (14.174 s) | 1 | — | — | $0.25 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-astra` | `x86_64` | `split_w2` | PASS (12.283 s) | 1 | — | — | $0.05 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-sol` | `arm64` | `editor_w1` | PASS (37.378 s) | 1 | — | — | $0.08 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-sol` | `arm64` | `editor_w2` | PASS (27.466 s) | 1 | — | — | $0.03 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-sol` | `arm64` | `shared_w1` | PASS (18.739 s) | 2 | — | — | $0.05 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-sol` | `arm64` | `shared_w2` | PASS (16.382 s) | 2 | — | — | $0.02 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-sol` | `arm64` | `split_w1` | PASS (16.859 s) | 2 | — | — | $0.02 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-sol` | `arm64` | `split_w2` | PASS (14.610 s) | 1 | — | — | $0.01 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-sol` | `x86_64` | `editor_w1` | PASS (37.725 s) | 1 | — | — | $0.09 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-sol` | `x86_64` | `editor_w2` | PASS (13.692 s) | 1 | — | — | $0.06 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-sol` | `x86_64` | `shared_w1` | PASS (13.107 s) | 1 | — | — | $0.06 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-sol` | `x86_64` | `shared_w2` | PASS (36.501 s) | 1 | — | — | $0.07 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-sol` | `x86_64` | `split_w1` | PASS (12.763 s) | 1 | — | — | $0.06 | shown | NATIVE_PASS 1243/1243 |
| `png_chunk` | `openai/gpt-6.2-sol` | `x86_64` | `split_w2` | PASS (15.209 s) | 1 | — | — | $0.06 | shown | NATIVE_PASS 1243/1243 |
| `utf8_to_utf16` | `openai/gpt-6.2-astra` | `arm64` | `editor_w1` | PASS (18.637 s) | 1 | — | — | $0.24 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-astra` | `arm64` | `editor_w2` | PASS (17.118 s) | 1 | — | — | $0.08 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-astra` | `arm64` | `shared_w1` | PASS (19.033 s) | 1 | — | — | $0.25 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-astra` | `arm64` | `shared_w2` | PASS (18.039 s) | 1 | — | — | $0.08 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-astra` | `arm64` | `split_w1` | PASS (22.957 s) | 1 | — | — | $0.26 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-astra` | `arm64` | `split_w2` | PASS (43.029 s) | 1 | — | — | $0.18 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-astra` | `x86_64` | `editor_w1` | PASS (24.741 s) | 1 | — | — | $0.31 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-astra` | `x86_64` | `editor_w2` | PASS (23.651 s) | 1 | — | — | $0.31 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-astra` | `x86_64` | `shared_w1` | PASS (24.452 s) | 1 | — | — | $0.10 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-astra` | `x86_64` | `shared_w2` | PASS (30.073 s) | 1 | — | — | $0.17 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-astra` | `x86_64` | `split_w1` | PASS (27.360 s) | 1 | — | — | $0.32 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-astra` | `x86_64` | `split_w2` | PASS (30.175 s) | 1 | — | — | $0.35 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-sol` | `arm64` | `editor_w1` | PASS (74.608 s) | 2 | — | — | $0.12 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-sol` | `arm64` | `editor_w2` | PASS (25.462 s) | 1 | — | — | $0.06 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-sol` | `arm64` | `shared_w1` | PASS (60.456 s) | 2 | — | — | $0.15 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-sol` | `arm64` | `shared_w2` | PASS (49.099 s) | 1 | — | — | $0.10 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-sol` | `arm64` | `split_w1` | PASS (78.776 s) | 1 | — | — | $0.15 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-sol` | `arm64` | `split_w2` | PASS (67.591 s) | 1 | — | — | $0.12 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-sol` | `x86_64` | `editor_w1` | PASS (18.015 s) | 2 | — | — | $0.09 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-sol` | `x86_64` | `editor_w2` | PASS (39.771 s) | 2 | — | — | $0.07 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-sol` | `x86_64` | `shared_w1` | PASS (34.044 s) | 2 | — | — | $0.06 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-sol` | `x86_64` | `shared_w2` | PASS (46.600 s) | 1 | — | — | $0.10 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-sol` | `x86_64` | `split_w1` | PASS (19.188 s) | 1 | — | — | $0.08 | shown | NATIVE_PASS 867/867 |
| `utf8_to_utf16` | `openai/gpt-6.2-sol` | `x86_64` | `split_w2` | PASS (22.329 s) | 1 | — | — | $0.02 | shown | NATIVE_PASS 867/867 |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `editor_w1` | PASS (224.395 s) | 4 | — | — | $1.60 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `editor_w2` | PASS (430.164 s) | 9 | — | — | $1.68 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `shared_w1` | LATE (947.177 s) | 2 | — | — | $1.26 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `shared_w2` | PASS (228.908 s) | 1 | — | — | $1.02 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `split_w1` | PASS (313.771 s) | 3 | — | — | $1.67 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `arm64` | `split_w2` | MISS (window_closed) | 2 | — | — | $1.87 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `editor_w1` | PASS (245.422 s) | 4 | — | — | $1.53 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `editor_w2` | PASS (175.601 s) | 4 | — | — | $1.45 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `shared_w1` | PASS (531.891 s) | 2 | — | — | $2.73 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `shared_w2` | MISS (voluntary_stop) | 0 | — | — | $6.11 | — | not_run |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `split_w1` | PASS (278.084 s) | 2 | — | — | $1.78 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-astra` | `x86_64` | `split_w2` | PASS (257.621 s) | 1 | — | — | $2.91 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `editor_w1` | MISS (window_closed) | 12 | — | — | $0.71 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `editor_w2` | PASS (708.119 s) | 9 | — | — | $0.65 | shown | NATIVE_PASS 26/26 |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `shared_w1` | MISS (window_closed) | 3 | — | — | $0.70 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `shared_w2` | MISS (window_closed) | 6 | — | — | $0.75 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `split_w1` | MISS (window_closed) | 3 | — | — | $0.73 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `arm64` | `split_w2` | MISS (window_closed) | 1 | — | — | $0.65 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `editor_w1` | MISS (voluntary_stop) | 12 | — | — | $1.04 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `editor_w2` | MISS (window_closed) | 17 | — | — | $1.02 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `shared_w1` | MISS (window_closed) | 6 | — | — | $0.75 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `shared_w2` | MISS (voluntary_stop) | 8 | — | — | $1.60 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `split_w1` | MISS (window_closed) | 5 | — | — | $1.11 | — | not_run |
| `x25519` | `openai/gpt-6.2-sol` | `x86_64` | `split_w2` | MISS (window_closed) | 6 | — | — | $1.53 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `editor_w1` | PASS (80.120 s) | 3 | — | — | $0.61 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `editor_w2` | PASS (89.681 s) | 4 | — | — | $0.68 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `shared_w1` | PASS (148.231 s) | 1 | — | — | $0.81 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `shared_w2` | MISS (voluntary_stop) | 13 | — | — | $6.24 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `split_w1` | PASS (93.458 s) | 1 | — | — | $0.66 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `arm64` | `split_w2` | PASS (99.427 s) | 2 | — | — | $0.75 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `editor_w1` | PASS (122.348 s) | 7 | — | — | $1.04 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `editor_w2` | MISS (window_closed) | 29 | — | — | $6.57 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `shared_w1` | PASS (113.625 s) | 4 | — | — | $0.96 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `shared_w2` | PASS (94.331 s) | 3 | — | — | $0.97 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `split_w1` | PASS (93.814 s) | 2 | — | — | $0.87 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-astra` | `x86_64` | `split_w2` | PASS (699.746 s) | 24 | — | — | $8.33 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `editor_w1` | PASS (197.404 s) | 7 | — | — | $0.34 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `editor_w2` | PASS (257.355 s) | 13 | — | — | $0.43 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `shared_w1` | PASS (171.579 s) | 3 | — | — | $0.32 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `shared_w2` | PASS (139.471 s) | 4 | — | — | $0.23 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `split_w1` | MISS (api_error) | 1 | — | — | $0.11 | — | not_run |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `arm64` | `split_w2` | PASS (182.520 s) | 3 | — | — | $0.27 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `editor_w1` | PASS (173.313 s) | 10 | — | — | $0.46 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `editor_w2` | PASS (149.618 s) | 4 | — | — | $0.35 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `shared_w1` | PASS (241.852 s) | 7 | — | — | $0.90 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `shared_w2` | PASS (308.212 s) | 2 | — | — | $0.75 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `split_w1` | PASS (228.964 s) | 2 | — | — | $0.64 | shown | NATIVE_PASS 50/50 |
| `zstd_frame_decode` | `openai/gpt-6.2-sol` | `x86_64` | `split_w2` | PASS (119.647 s) | 1 | — | — | $0.38 | shown | NATIVE_PASS 50/50 |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `editor_w1` | MISS (window_closed) | 36 | — | — | $5.19 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `editor_w2` | MISS (window_closed) | 21 | — | — | $2.83 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `shared_w1` | MISS (window_closed) | 12 | — | — | $4.47 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `shared_w2` | MISS (window_closed) | 10 | — | — | $3.28 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `split_w1` | MISS (window_closed) | 17 | — | — | $5.68 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `arm64` | `split_w2` | MISS (window_closed) | 10 | — | — | $2.31 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `editor_w1` | MISS (window_closed) | 24 | — | — | $4.38 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `editor_w2` | MISS (window_closed) | 29 | — | — | $4.29 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `shared_w1` | MISS (window_closed) | 19 | — | — | $4.19 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `shared_w2` | MISS (window_closed) | 4 | — | — | $4.54 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `split_w1` | MISS (window_closed) | 3 | — | — | $5.62 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-astra` | `x86_64` | `split_w2` | MISS (window_closed) | 4 | — | — | $5.61 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `editor_w1` | PASS (612.274 s) | 19 | — | — | $0.82 | shown | NATIVE_PASS 56/56 |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `editor_w2` | MISS (window_closed) | 29 | — | — | $1.10 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `shared_w1` | MISS (window_closed) | 11 | — | — | $1.34 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `shared_w2` | MISS (window_closed) | 23 | — | — | $1.59 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `split_w1` | MISS (window_closed) | 13 | — | — | $1.81 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `arm64` | `split_w2` | MISS (window_closed) | 17 | — | — | $1.21 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `editor_w1` | MISS (window_closed) | 45 | — | — | $1.86 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `editor_w2` | MISS (window_closed) | 37 | — | — | $1.44 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `shared_w1` | MISS (api_error) | 1 | — | — | $0.54 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `shared_w2` | MISS (api_error) | 9 | — | — | $0.53 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `split_w1` | MISS (window_closed) | 37 | — | — | $1.79 | — | not_run |
| `zstd_huffman_literals` | `openai/gpt-6.2-sol` | `x86_64` | `split_w2` | MISS (window_closed) | 15 | — | — | $1.40 | — | not_run |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_below` | 242 |
| `arith_need_compare` | 101 |
| `arith_need_entail` | 100 |
| `place_error` | 44 |
| `call_contract_args` | 39 |
| `compile_or_parse_error` | 34 |
| `reg_alloc_no_free_reg` | 33 |
| `trace_refusal` | 27 |
| `repeat_submission` | 15 |
| `prover_fact_cap` | 12 |
| `spec_need_open` | 11 |
| `unsupported_spec_or_hl` | 11 |
| `word_vector_rule` | 5 |
| `concrete_counterexample` | 4 |
| `other` | 4 |
| `api_error` | 3 |
| `spec_fact_form` | 3 |
| `stack_budget_exceeded` | 3 |
| `call_write_contract` | 2 |
| `entry_missing` | 1 |
| `spec_depth_limit` | 1 |
| `spec_operand_kind` | 1 |
