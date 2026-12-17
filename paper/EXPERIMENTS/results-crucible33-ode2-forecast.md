# Results: Pre-Registered Cold-Room Suite `crucible33-ode2-forecast`

- **Pre-registration commit:** `8614ae29b331b887d3c31d3ac955d36d9930cba0`
- **Finished (UTC):** `2026-12-17T16:29:01Z`
- **Strict pass rate:** **87/96** finished cells
- **Independent second verifier (`ode-verify2`):** 87 successful audits, including late results
- **Real-silicon native harness:** 87 passes on matching hardware, including late results
- **Dual-verified + native intersection:** **87/96** finished cells
- **Total rounds / API spend:** 92 rounds, **$174.35** USD

### Time to a working library

A miss counts as 360 seconds. The columns count complete deliveries by each time, out of 48 assignments per workflow.

| Workflow | Mean wait | 120 s | 300 s | 360 s | Late passes |
| --- | ---: | ---: | ---: | ---: | ---: |
| listing | 310.48 s | 0 | 11 | 44 | 0 |
| forecast | 327.51 s | 0 | 5 | 43 | 0 |

Mean seconds saved per assignment by forecast: -17.03.
Pairs delivered on time: both 39, listing only 5, forecast only 4, neither 0.

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `blake3_block` | `openai/gpt-6.2-astra` | `arm64` | `forecast_w1` | PASS (339.531 s) | 1 | — | — | $5.71 | shown | NATIVE_PASS 4096/4096 |
| `blake3_block` | `openai/gpt-6.2-astra` | `arm64` | `forecast_w2` | PASS (345.237 s) | 1 | — | — | $5.90 | shown | NATIVE_PASS 4096/4096 |
| `blake3_block` | `openai/gpt-6.2-astra` | `arm64` | `listing_w1` | PASS (297.660 s) | 1 | — | — | $2.10 | shown | NATIVE_PASS 4096/4096 |
| `blake3_block` | `openai/gpt-6.2-astra` | `arm64` | `listing_w2` | PASS (287.196 s) | 1 | — | — | $1.89 | shown | NATIVE_PASS 4096/4096 |
| `blake3_block` | `openai/gpt-6.2-astra` | `x86_64` | `forecast_w1` | PASS (352.954 s) | 1 | — | — | $5.13 | shown | NATIVE_PASS 4096/4096 |
| `blake3_block` | `openai/gpt-6.2-astra` | `x86_64` | `forecast_w2` | PASS (348.649 s) | 1 | — | — | $5.03 | shown | NATIVE_PASS 4096/4096 |
| `blake3_block` | `openai/gpt-6.2-astra` | `x86_64` | `listing_w1` | PASS (342.836 s) | 1 | — | — | $5.00 | shown | NATIVE_PASS 4096/4096 |
| `blake3_block` | `openai/gpt-6.2-astra` | `x86_64` | `listing_w2` | PASS (335.661 s) | 1 | — | — | $4.29 | shown | NATIVE_PASS 4096/4096 |
| `blake3_block` | `openai/gpt-6.2-sol` | `arm64` | `forecast_w1` | MISS (api_error) | 1 | — | — | $0.07 | — | not_run |
| `blake3_block` | `openai/gpt-6.2-sol` | `arm64` | `forecast_w2` | PASS (316.777 s) | 1 | — | — | $0.57 | shown | NATIVE_PASS 4096/4096 |
| `blake3_block` | `openai/gpt-6.2-sol` | `arm64` | `listing_w1` | PASS (234.869 s) | 1 | — | — | $0.43 | shown | NATIVE_PASS 4096/4096 |
| `blake3_block` | `openai/gpt-6.2-sol` | `arm64` | `listing_w2` | PASS (310.274 s) | 1 | — | — | $0.39 | shown | NATIVE_PASS 4096/4096 |
| `blake3_block` | `openai/gpt-6.2-sol` | `x86_64` | `forecast_w1` | MISS (api_error) | 1 | — | — | $0.95 | — | not_run |
| `blake3_block` | `openai/gpt-6.2-sol` | `x86_64` | `forecast_w2` | PASS (322.642 s) | 1 | — | — | $0.72 | shown | NATIVE_PASS 4096/4096 |
| `blake3_block` | `openai/gpt-6.2-sol` | `x86_64` | `listing_w1` | PASS (318.690 s) | 1 | — | — | $0.94 | shown | NATIVE_PASS 4096/4096 |
| `blake3_block` | `openai/gpt-6.2-sol` | `x86_64` | `listing_w2` | PASS (321.941 s) | 1 | — | — | $0.71 | shown | NATIVE_PASS 4096/4096 |
| `cancel_pair` | `openai/gpt-6.2-astra` | `arm64` | `forecast_w1` | PASS (331.972 s) | 1 | — | — | $3.35 | shown | NATIVE_PASS 147559/147559 |
| `cancel_pair` | `openai/gpt-6.2-astra` | `arm64` | `forecast_w2` | PASS (342.965 s) | 1 | — | — | $3.50 | shown | NATIVE_PASS 147559/147559 |
| `cancel_pair` | `openai/gpt-6.2-astra` | `arm64` | `listing_w1` | PASS (311.310 s) | 1 | — | — | $3.36 | shown | NATIVE_PASS 147559/147559 |
| `cancel_pair` | `openai/gpt-6.2-astra` | `arm64` | `listing_w2` | PASS (306.475 s) | 1 | — | — | $3.55 | shown | NATIVE_PASS 147559/147559 |
| `cancel_pair` | `openai/gpt-6.2-astra` | `x86_64` | `forecast_w1` | PASS (320.394 s) | 1 | — | — | $3.84 | shown | NATIVE_PASS 147559/147559 |
| `cancel_pair` | `openai/gpt-6.2-astra` | `x86_64` | `forecast_w2` | PASS (319.610 s) | 1 | — | — | $3.78 | shown | NATIVE_PASS 147559/147559 |
| `cancel_pair` | `openai/gpt-6.2-astra` | `x86_64` | `listing_w1` | PASS (306.475 s) | 1 | — | — | $3.69 | shown | NATIVE_PASS 147559/147559 |
| `cancel_pair` | `openai/gpt-6.2-astra` | `x86_64` | `listing_w2` | PASS (306.016 s) | 1 | — | — | $3.19 | shown | NATIVE_PASS 147559/147559 |
| `cancel_pair` | `openai/gpt-6.2-sol` | `arm64` | `forecast_w1` | PASS (293.862 s) | 1 | — | — | $0.51 | shown | NATIVE_PASS 147559/147559 |
| `cancel_pair` | `openai/gpt-6.2-sol` | `arm64` | `forecast_w2` | PASS (316.473 s) | 1 | — | — | $0.53 | shown | NATIVE_PASS 147559/147559 |
| `cancel_pair` | `openai/gpt-6.2-sol` | `arm64` | `listing_w1` | PASS (309.618 s) | 1 | — | — | $0.54 | shown | NATIVE_PASS 147559/147559 |
| `cancel_pair` | `openai/gpt-6.2-sol` | `arm64` | `listing_w2` | PASS (311.450 s) | 1 | — | — | $0.43 | shown | NATIVE_PASS 147559/147559 |
| `cancel_pair` | `openai/gpt-6.2-sol` | `x86_64` | `forecast_w1` | PASS (303.995 s) | 1 | — | — | $0.59 | shown | NATIVE_PASS 147559/147559 |
| `cancel_pair` | `openai/gpt-6.2-sol` | `x86_64` | `forecast_w2` | PASS (282.994 s) | 1 | — | — | $0.46 | shown | NATIVE_PASS 147559/147559 |
| `cancel_pair` | `openai/gpt-6.2-sol` | `x86_64` | `listing_w1` | MISS (api_error) | 1 | — | — | $0.13 | — | not_run |
| `cancel_pair` | `openai/gpt-6.2-sol` | `x86_64` | `listing_w2` | PASS (298.585 s) | 1 | — | — | $0.74 | shown | NATIVE_PASS 147559/147559 |
| `contract_spelling` | `openai/gpt-6.2-astra` | `arm64` | `forecast_w1` | PASS (341.342 s) | 1 | — | — | $2.11 | shown | NATIVE_PASS 26680/26680 |
| `contract_spelling` | `openai/gpt-6.2-astra` | `arm64` | `forecast_w2` | PASS (330.337 s) | 1 | — | — | $2.01 | shown | NATIVE_PASS 26680/26680 |
| `contract_spelling` | `openai/gpt-6.2-astra` | `arm64` | `listing_w1` | PASS (327.460 s) | 1 | — | — | $2.90 | shown | NATIVE_PASS 26680/26680 |
| `contract_spelling` | `openai/gpt-6.2-astra` | `arm64` | `listing_w2` | PASS (323.871 s) | 1 | — | — | $2.17 | shown | NATIVE_PASS 26680/26680 |
| `contract_spelling` | `openai/gpt-6.2-astra` | `x86_64` | `forecast_w1` | PASS (327.816 s) | 1 | — | — | $6.77 | shown | NATIVE_PASS 26680/26680 |
| `contract_spelling` | `openai/gpt-6.2-astra` | `x86_64` | `forecast_w2` | PASS (334.055 s) | 1 | — | — | $1.48 | shown | NATIVE_PASS 26680/26680 |
| `contract_spelling` | `openai/gpt-6.2-astra` | `x86_64` | `listing_w1` | PASS (320.465 s) | 1 | — | — | $1.77 | shown | NATIVE_PASS 26680/26680 |
| `contract_spelling` | `openai/gpt-6.2-astra` | `x86_64` | `listing_w2` | PASS (304.352 s) | 1 | — | — | $1.74 | shown | NATIVE_PASS 26680/26680 |
| `contract_spelling` | `openai/gpt-6.2-sol` | `arm64` | `forecast_w1` | PASS (322.191 s) | 1 | — | — | $0.41 | shown | NATIVE_PASS 26680/26680 |
| `contract_spelling` | `openai/gpt-6.2-sol` | `arm64` | `forecast_w2` | PASS (313.413 s) | 1 | — | — | $0.30 | shown | NATIVE_PASS 26680/26680 |
| `contract_spelling` | `openai/gpt-6.2-sol` | `arm64` | `listing_w1` | PASS (294.679 s) | 1 | — | — | $0.56 | shown | NATIVE_PASS 26680/26680 |
| `contract_spelling` | `openai/gpt-6.2-sol` | `arm64` | `listing_w2` | PASS (311.014 s) | 1 | — | — | $0.42 | shown | NATIVE_PASS 26680/26680 |
| `contract_spelling` | `openai/gpt-6.2-sol` | `x86_64` | `forecast_w1` | PASS (270.648 s) | 1 | — | — | $0.34 | shown | NATIVE_PASS 26680/26680 |
| `contract_spelling` | `openai/gpt-6.2-sol` | `x86_64` | `forecast_w2` | PASS (310.410 s) | 2 | — | — | $0.31 | shown | NATIVE_PASS 26680/26680 |
| `contract_spelling` | `openai/gpt-6.2-sol` | `x86_64` | `listing_w1` | MISS (window_closed) | 0 | — | — | $0.83 | — | not_run |
| `contract_spelling` | `openai/gpt-6.2-sol` | `x86_64` | `listing_w2` | PASS (317.548 s) | 1 | — | — | $0.42 | shown | NATIVE_PASS 26680/26680 |
| `decimal_word` | `openai/gpt-6.2-astra` | `arm64` | `forecast_w1` | PASS (319.106 s) | 1 | — | — | $2.65 | shown | NATIVE_PASS 3228/3228 |
| `decimal_word` | `openai/gpt-6.2-astra` | `arm64` | `forecast_w2` | PASS (336.315 s) | 1 | — | — | $2.40 | shown | NATIVE_PASS 3228/3228 |
| `decimal_word` | `openai/gpt-6.2-astra` | `arm64` | `listing_w1` | PASS (323.875 s) | 1 | — | — | $2.46 | shown | NATIVE_PASS 3228/3228 |
| `decimal_word` | `openai/gpt-6.2-astra` | `arm64` | `listing_w2` | PASS (302.918 s) | 1 | — | — | $2.26 | shown | NATIVE_PASS 3228/3228 |
| `decimal_word` | `openai/gpt-6.2-astra` | `x86_64` | `forecast_w1` | PASS (339.741 s) | 1 | — | — | $2.89 | shown | NATIVE_PASS 3228/3228 |
| `decimal_word` | `openai/gpt-6.2-astra` | `x86_64` | `forecast_w2` | PASS (350.555 s) | 1 | — | — | $2.71 | shown | NATIVE_PASS 3228/3228 |
| `decimal_word` | `openai/gpt-6.2-astra` | `x86_64` | `listing_w1` | PASS (311.937 s) | 1 | — | — | $3.30 | shown | NATIVE_PASS 3228/3228 |
| `decimal_word` | `openai/gpt-6.2-astra` | `x86_64` | `listing_w2` | PASS (306.483 s) | 1 | — | — | $3.05 | shown | NATIVE_PASS 3228/3228 |
| `decimal_word` | `openai/gpt-6.2-sol` | `arm64` | `forecast_w1` | MISS (window_closed) | 0 | — | — | $0.22 | — | not_run |
| `decimal_word` | `openai/gpt-6.2-sol` | `arm64` | `forecast_w2` | PASS (312.598 s) | 1 | — | — | $0.72 | shown | NATIVE_PASS 3228/3228 |
| `decimal_word` | `openai/gpt-6.2-sol` | `arm64` | `listing_w1` | PASS (301.612 s) | 1 | — | — | $0.71 | shown | NATIVE_PASS 3228/3228 |
| `decimal_word` | `openai/gpt-6.2-sol` | `arm64` | `listing_w2` | PASS (289.641 s) | 1 | — | — | $0.89 | shown | NATIVE_PASS 3228/3228 |
| `decimal_word` | `openai/gpt-6.2-sol` | `x86_64` | `forecast_w1` | PASS (312.911 s) | 1 | — | — | $0.61 | shown | NATIVE_PASS 3228/3228 |
| `decimal_word` | `openai/gpt-6.2-sol` | `x86_64` | `forecast_w2` | PASS (323.962 s) | 1 | — | — | $0.35 | shown | NATIVE_PASS 3228/3228 |
| `decimal_word` | `openai/gpt-6.2-sol` | `x86_64` | `listing_w1` | PASS (279.309 s) | 1 | — | — | $0.58 | shown | NATIVE_PASS 3228/3228 |
| `decimal_word` | `openai/gpt-6.2-sol` | `x86_64` | `listing_w2` | PASS (309.978 s) | 1 | — | — | $0.45 | shown | NATIVE_PASS 3228/3228 |
| `hex_chunk` | `openai/gpt-6.2-astra` | `arm64` | `forecast_w1` | PASS (358.356 s) | 1 | — | — | $2.58 | shown | NATIVE_PASS 79630/79630 |
| `hex_chunk` | `openai/gpt-6.2-astra` | `arm64` | `forecast_w2` | MISS (window_closed) | 0 | — | — | $2.07 | — | not_run |
| `hex_chunk` | `openai/gpt-6.2-astra` | `arm64` | `listing_w1` | PASS (317.533 s) | 1 | — | — | $2.37 | shown | NATIVE_PASS 79630/79630 |
| `hex_chunk` | `openai/gpt-6.2-astra` | `arm64` | `listing_w2` | PASS (326.261 s) | 1 | — | — | $2.15 | shown | NATIVE_PASS 79630/79630 |
| `hex_chunk` | `openai/gpt-6.2-astra` | `x86_64` | `forecast_w1` | PASS (340.196 s) | 1 | — | — | $1.97 | shown | NATIVE_PASS 79630/79630 |
| `hex_chunk` | `openai/gpt-6.2-astra` | `x86_64` | `forecast_w2` | PASS (345.114 s) | 1 | — | — | $1.43 | shown | NATIVE_PASS 79630/79630 |
| `hex_chunk` | `openai/gpt-6.2-astra` | `x86_64` | `listing_w1` | PASS (333.783 s) | 1 | — | — | $1.96 | shown | NATIVE_PASS 79630/79630 |
| `hex_chunk` | `openai/gpt-6.2-astra` | `x86_64` | `listing_w2` | PASS (332.197 s) | 1 | — | — | $1.58 | shown | NATIVE_PASS 79630/79630 |
| `hex_chunk` | `openai/gpt-6.2-sol` | `arm64` | `forecast_w1` | PASS (326.704 s) | 1 | — | — | $0.61 | shown | NATIVE_PASS 79630/79630 |
| `hex_chunk` | `openai/gpt-6.2-sol` | `arm64` | `forecast_w2` | PASS (331.749 s) | 1 | — | — | $0.50 | shown | NATIVE_PASS 79630/79630 |
| `hex_chunk` | `openai/gpt-6.2-sol` | `arm64` | `listing_w1` | PASS (315.582 s) | 1 | — | — | $0.48 | shown | NATIVE_PASS 79630/79630 |
| `hex_chunk` | `openai/gpt-6.2-sol` | `arm64` | `listing_w2` | PASS (326.567 s) | 1 | — | — | $0.54 | shown | NATIVE_PASS 79630/79630 |
| `hex_chunk` | `openai/gpt-6.2-sol` | `x86_64` | `forecast_w1` | PASS (326.428 s) | 1 | — | — | $0.61 | shown | NATIVE_PASS 79630/79630 |
| `hex_chunk` | `openai/gpt-6.2-sol` | `x86_64` | `forecast_w2` | PASS (328.307 s) | 1 | — | — | $0.42 | shown | NATIVE_PASS 79630/79630 |
| `hex_chunk` | `openai/gpt-6.2-sol` | `x86_64` | `listing_w1` | PASS (327.177 s) | 1 | — | — | $0.61 | shown | NATIVE_PASS 79630/79630 |
| `hex_chunk` | `openai/gpt-6.2-sol` | `x86_64` | `listing_w2` | MISS (window_closed) | 0 | — | — | $0.42 | — | not_run |
| `line_end` | `openai/gpt-6.2-astra` | `arm64` | `forecast_w1` | PASS (341.680 s) | 1 | — | — | $3.98 | shown | NATIVE_PASS 48517/48517 |
| `line_end` | `openai/gpt-6.2-astra` | `arm64` | `forecast_w2` | PASS (309.166 s) | 1 | — | — | $4.90 | shown | NATIVE_PASS 48517/48517 |
| `line_end` | `openai/gpt-6.2-astra` | `arm64` | `listing_w1` | PASS (298.724 s) | 1 | — | — | $3.69 | shown | NATIVE_PASS 48517/48517 |
| `line_end` | `openai/gpt-6.2-astra` | `arm64` | `listing_w2` | PASS (295.545 s) | 1 | — | — | $3.26 | shown | NATIVE_PASS 48517/48517 |
| `line_end` | `openai/gpt-6.2-astra` | `x86_64` | `forecast_w1` | PASS (291.143 s) | 1 | — | — | $2.97 | shown | NATIVE_PASS 48517/48517 |
| `line_end` | `openai/gpt-6.2-astra` | `x86_64` | `forecast_w2` | PASS (321.049 s) | 1 | — | — | $3.10 | shown | NATIVE_PASS 48517/48517 |
| `line_end` | `openai/gpt-6.2-astra` | `x86_64` | `listing_w1` | PASS (210.652 s) | 1 | — | — | $2.17 | shown | NATIVE_PASS 48517/48517 |
| `line_end` | `openai/gpt-6.2-astra` | `x86_64` | `listing_w2` | PASS (197.903 s) | 1 | — | — | $1.80 | shown | NATIVE_PASS 48517/48517 |
| `line_end` | `openai/gpt-6.2-sol` | `arm64` | `forecast_w1` | PASS (313.705 s) | 1 | — | — | $0.79 | shown | NATIVE_PASS 48517/48517 |
| `line_end` | `openai/gpt-6.2-sol` | `arm64` | `forecast_w2` | MISS (api_error) | 1 | — | — | $0.05 | — | not_run |
| `line_end` | `openai/gpt-6.2-sol` | `arm64` | `listing_w1` | MISS (window_closed) | 0 | — | — | $0.89 | — | not_run |
| `line_end` | `openai/gpt-6.2-sol` | `arm64` | `listing_w2` | PASS (330.791 s) | 1 | — | — | $0.71 | shown | NATIVE_PASS 48517/48517 |
| `line_end` | `openai/gpt-6.2-sol` | `x86_64` | `forecast_w1` | PASS (307.225 s) | 1 | — | — | $0.87 | shown | NATIVE_PASS 48517/48517 |
| `line_end` | `openai/gpt-6.2-sol` | `x86_64` | `forecast_w2` | PASS (296.155 s) | 1 | — | — | $0.70 | shown | NATIVE_PASS 48517/48517 |
| `line_end` | `openai/gpt-6.2-sol` | `x86_64` | `listing_w1` | PASS (319.069 s) | 1 | — | — | $0.87 | shown | NATIVE_PASS 48517/48517 |
| `line_end` | `openai/gpt-6.2-sol` | `x86_64` | `listing_w2` | PASS (306.921 s) | 1 | — | — | $0.44 | shown | NATIVE_PASS 48517/48517 |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `api_error` | 4 |
| `arith_need_below` | 1 |
