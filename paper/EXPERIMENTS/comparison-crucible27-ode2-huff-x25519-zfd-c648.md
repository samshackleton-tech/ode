# Ode Crucible Report: `crucible27-ode2-huff-x25519-zfd-c648`

**The cOders made several clear repairs, but this run does not establish that the new feedback made them more effective.** In both runs seven programs passed. Four attempts gained a pass and four lost one. Total tool time fell 21%, mostly because the longest X25519 waits were shorter. The frame and Huffman tasks used more tool time. These are fresh programs, not a controlled timing comparison on identical sources.

### Did the next edit address the reported difficulty?

We followed the [pre-registration](prereg-crucible27-ode2-huff-x25519-zfd-c648.md). For each attempt we read the first primary report at each loop, join or failing helper probe, and reports of missing held calls. We compared the next source and outcome, including earlier stops and changes of approach. We counted a held call in a loop once, under the held call. A loop is one site even when a later question at it changes. Distinct loops in one function are separate sites. We used the emitted instruction and source location to recover sites not printed in C26, including body instructions. The join at line 58 was identified by the recorded join obligation, not the following instruction. No saved failure exceeded the 6,000-character feedback threshold in either run.

The table counts sites, not independent attempts. Multiple sites can come from one attempt. The last column counts a later report at a site already included, outside the first-site total.

| Run | First sites | Targeted progress | Repeat | Earlier stop | Rewrite | Next reply had no code | No next round | Later reports |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| C26 | 36 | 10 | 6 | 9 | 7 | 0 | 4 | 9 |
| C27 | 34 | 11 | 2 | 7 | 6 | 1 | 7 | 7 |

Of the sites with a next round, **10/32** in C26 and **11/27** in C27 had a targeted edit and evidence that the proof moved past that obligation. Counting only next rounds with code gives 10/32 and 11/26. Of the loop and join sites with another round, the counts are 9/23 and 10/24. The mix changed: C26 also had eight first helper probes and one held-call report with another round, C27 had three such probes and no held-call report. Only two and three targeted edits respectively led immediately to a strict pass. A rewrite can succeed without giving evidence about repairing the original site. The classifications are judgments made from the saved artifacts. In particular, an earlier failure prevents us from saying whether an edit would have worked.

- **Specific progress:** In C27, Astra ARM64 Huffman prompt R4 could not justify reading rank `w + 1` on the last iteration. R5 stopped at the last real rank, changed `w < 12` to `w < 11` and retained `w <= 11`. The proof passed the rank loop and stopped at a different loop, the symbol scan. In the self-load arm, R4 stopped at `rs := rs + d`. R5 used a bounded `rank_increment` helper, passed rank construction and stopped at the symbol-table prefix. No Huffman binary passed.
- **A useful contrast:** Sol x86-64 frame self-load R2 added `hdr_ok` and the start of the block to the output loop in R3. That moved proof past `write_payload`. A similar edit had worked in C26. The C27 attempt eventually stopped in `validate_frame`. An intermediate repair is not an end-to-end result.
- **Misleading feedback:** In C27, Sol x86-64 frame prompt R4 saw a failed relation on entry to `expand_blocks`. R5 introduced a list equality over a suffix. That same loop still stopped on entry. The valid prefix was not at fault. Another message said the search limit did not establish a missing fact, then recommended adding that fact. We do not know what the model inferred from that advice.
- **No live test of the new held-call display:** There were two `need held` reports in C26 and none in C27. In C26 Sol ARM64 X25519 prompt R2, the displayed message named no arguments. Even so, R3 replaced `residual` with the decoded words and explicit equations and passed `ladder`. Offline replay now displays `u_byte(u, 25)` versus the four `decode_u_w` calls. This demonstrates visibility, not a causal repair advantage.

<details>
<summary>Review ledger for all first sites</summary>

The arm names omit the `exp_` prefix. Each row gives the round that supplied the diagnostic. Progress means the next edit addressed the obligation and got past it, including progress to a later helper. Repeat includes persistence in a secondary report. Earlier means a failure before we could establish progress. Rewrite means the original site disappeared or changed too much for comparison. Last means round five. The ledger excludes secondary probes as new sites and excludes entry-point counterexamples from the helper group.

| Run | Task | Model | Target | Arm | Round | Function and site | Next outcome |
| --- | --- | --- | --- | --- | ---: | --- | --- |
| 26 | X25519 | Haiku | arm64 | prompt | 4 | `fe_add`, helper probe | repeat |
| 26 | X25519 | Haiku | x86_64 | prompt | 3 | `fe_load`, helper probe | repeat |
| 26 | X25519 | Haiku | x86_64 | prompt | 4 | `fe_add`, helper probe | repeat |
| 26 | X25519 | Astra | arm64 | prompt | 3 | `norm`, helper probe | earlier |
| 26 | X25519 | Astra | arm64 | selfload | 3 | `product_word`, for L201 | progress |
| 26 | X25519 | Astra | arm64 | selfload | 4 | `ladder`, for L383 | earlier |
| 26 | X25519 | Astra | x86_64 | prompt | 4 | `ladder`, for L457 | rewrite |
| 26 | X25519 | Sol | arm64 | prompt | 2 | `ladder`, held call | progress |
| 26 | X25519 | Sol | arm64 | selfload | 4 | `mul_bits`, while L229 | repeat |
| 26 | X25519 | Sol | x86_64 | prompt | 4 | `ladder`, for L485 | earlier |
| 26 | X25519 | Sol | x86_64 | selfload | 3 | `multiply`, for L246 | earlier |
| 26 | Frame | Haiku | arm64 | prompt | 3 | `xxh_low32`, helper probe | earlier |
| 26 | Frame | Haiku | arm64 | prompt | 4 | `xxh_low32`, while L66 | progress |
| 26 | Frame | Haiku | x86_64 | prompt | 5 | `zstd_frame_decode`, while L118 | last |
| 26 | Frame | Haiku | x86_64 | selfload | 5 | `zstd_frame_decode`, for L47 | last |
| 26 | Frame | Astra | arm64 | prompt | 2 | `payload`, for L192 | rewrite |
| 26 | Frame | Astra | arm64 | selfload | 2 | `digest`, while L351 | rewrite |
| 26 | Frame | Astra | arm64 | selfload | 3 | `stripes`, while L348 | earlier |
| 26 | Frame | Astra | arm64 | selfload | 4 | `materialize`, for L221 | progress |
| 26 | Frame | Astra | x86_64 | prompt | 3 | `zstd_frame_decode`, for L387 | progress |
| 26 | Frame | Sol | arm64 | selfload | 1 | `hash_tail`, helper probe | repeat |
| 26 | Frame | Sol | arm64 | selfload | 3 | `hash_bytes`, helper probe | repeat |
| 26 | Frame | Sol | x86_64 | prompt | 2 | `raw_output`, for L289 | earlier |
| 26 | Frame | Sol | x86_64 | prompt | 3 | `raw_output`, for L264 | rewrite |
| 26 | Frame | Sol | x86_64 | selfload | 3 | `copy_raw`, for L207 | progress |
| 26 | Frame | Sol | x86_64 | selfload | 4 | `zstd_frame_decode`, for L364 | progress |
| 26 | Huffman | Haiku | x86_64 | selfload | 4 | `zhl_rsz_fn`, helper probe | earlier |
| 26 | Huffman | Astra | arm64 | prompt | 4 | `header_ok`, join L58 | progress |
| 26 | Huffman | Astra | arm64 | prompt | 5 | `weights`, for L102 | last |
| 26 | Huffman | Astra | arm64 | selfload | 3 | `weights`, for L98 | rewrite |
| 26 | Huffman | Astra | x86_64 | prompt | 4 | `header_ok`, join L51 | progress |
| 26 | Huffman | Astra | x86_64 | prompt | 5 | `tree`, held call | last |
| 26 | Huffman | Astra | x86_64 | selfload | 2 | `weights`, for L82 | rewrite |
| 26 | Huffman | Sol | arm64 | prompt | 3 | `header`, join L41 | earlier |
| 26 | Huffman | Sol | arm64 | selfload | 3 | `partial_weights`, for L102 | rewrite |
| 26 | Huffman | Sol | arm64 | selfload | 4 | `partial_weights`, for L110 | progress |
| 27 | X25519 | Haiku | arm64 | prompt | 5 | `x25519_scalarmult`, for L82 | last |
| 27 | X25519 | Haiku | arm64 | selfload | 1 | `fe_decode`, helper probe | repeat |
| 27 | X25519 | Haiku | x86_64 | selfload | 1 | `x25519_scalarmult`, for L73 | no code |
| 27 | X25519 | Astra | x86_64 | prompt | 4 | `ladder`, for L437 | earlier |
| 27 | X25519 | Astra | x86_64 | selfload | 5 | `ladder`, for L372 | last |
| 27 | X25519 | Sol | arm64 | selfload | 3 | `mul_n`, for L259 | progress |
| 27 | X25519 | Sol | x86_64 | prompt | 3 | `mul_bits`, for L249 | earlier |
| 27 | Frame | Haiku | arm64 | prompt | 3 | `xxh_low32`, helper probe | earlier |
| 27 | Frame | Haiku | arm64 | selfload | 1 | `zstd_frame_decode`, for L15 | earlier |
| 27 | Frame | Haiku | x86_64 | selfload | 2 | `zstd_frame_decode`, while L19 | progress |
| 27 | Frame | Astra | arm64 | prompt | 2 | `payload`, for L237 | rewrite |
| 27 | Frame | Astra | arm64 | selfload | 2 | `payload`, for L240 | rewrite |
| 27 | Frame | Astra | arm64 | selfload | 3 | `zstd_frame_decode`, for L414 | progress |
| 27 | Frame | Astra | x86_64 | prompt | 2 | `payload`, for L210 | rewrite |
| 27 | Frame | Astra | x86_64 | prompt | 3 | `zstd_frame_decode`, for L368 | progress |
| 27 | Frame | Astra | x86_64 | selfload | 3 | `materialize`, for L219 | progress |
| 27 | Frame | Sol | arm64 | prompt | 3 | `gather8`, while L257 | rewrite |
| 27 | Frame | Sol | arm64 | prompt | 4 | `hash_payload`, while L347 | earlier |
| 27 | Frame | Sol | arm64 | selfload | 3 | `lookup_four`, while L216 | rewrite |
| 27 | Frame | Sol | x86_64 | prompt | 4 | `expand_blocks`, while L158 | repeat |
| 27 | Frame | Sol | x86_64 | selfload | 2 | `write_payload`, for L221 | progress |
| 27 | Frame | Sol | x86_64 | selfload | 3 | `decoded_length`, join L342 | rewrite |
| 27 | Frame | Sol | x86_64 | selfload | 5 | `validate_frame`, while L323 | last |
| 27 | Huffman | Haiku | arm64 | selfload | 3 | `zhl_hdr_gate`, helper probe | progress |
| 27 | Huffman | Astra | arm64 | prompt | 4 | `sorted`, while L269 | progress |
| 27 | Huffman | Astra | arm64 | prompt | 5 | `sorted`, while L291 | last |
| 27 | Huffman | Astra | arm64 | selfload | 2 | `header`, join L43 | progress |
| 27 | Huffman | Astra | arm64 | selfload | 4 | `rank_table`, for L207 | progress |
| 27 | Huffman | Astra | arm64 | selfload | 5 | `symbol_table`, for L247 | last |
| 27 | Huffman | Sol | arm64 | prompt | 2 | `weights`, for L44 | earlier |
| 27 | Huffman | Sol | arm64 | prompt | 4 | `weights`, for L63 | progress |
| 27 | Huffman | Sol | arm64 | prompt | 5 | `tree_info`, for L117 | last |
| 27 | Huffman | Sol | arm64 | selfload | 2 | `weights`, for L107 | earlier |
| 27 | Huffman | Sol | arm64 | selfload | 5 | `sorted`, while L358 | last |

</details>

## 1. Meta (Harness, Spend, Concurrency, Self-Loaded Experience)
- **Cells:** 36 | **Strict passes:** 7/36 | **Verify2:** 7 | **Native:** 7 | **Spend:** `$24.4862`

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `claude-haiku-5.5` | `gpt-6.2-astra` | `gpt-6.2-sol` | All models |
| --- | --- | :---: | :---: | :---: | ---: |
| crucible27-ode2-huff-x25519-zfd-c648 | `x25519` | 🟥🟥🟥🟥 ($0.020 · 87.7s api · 43.1s ode) | 🟩🟩🟥🟥 ($1.765 · 329.9s api · 207.3s ode) | 🟥🟥🟥🟥 ($0.700 · 577.4s api · 241.9s ode) | **2/12** ($0.828 · 331.6s api · 164.1s ode) |
| crucible27-ode2-huff-x25519-zfd-c648 | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.027 · 121.8s api · 8.5s ode) | 🟩🟩🟩🟩 ($1.028 · 132.9s api · 31.6s ode) | 🟥🟩🟥🟥 ($0.385 · 299.9s api · 54.5s ode) | **5/12** ($0.480 · 184.8s api · 31.5s ode) |
| crucible27-ode2-huff-x25519-zfd-c648 | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.023 · 98.2s api · 15.3s ode) | 🟥🟥🟥🟥 ($1.609 · 298.0s api · 29.6s ode) | 🟥🟥🟥🟥 ($0.565 · 456.3s api · 27.7s ode) | **0/12** ($0.732 · 284.2s api · 24.2s ode) |
| **All Crucibles** | **All tasks** | **0/12** ($0.023 · 102.6s api · 22.3s ode; tot $0.28) | **6/12** ($1.467 · 253.6s api · 89.5s ode; tot $17.61) | **1/12** ($0.550 · 444.5s api · 108.0s ode; tot $6.60) | **7/36** ($0.680; tot $24.49) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| crucible27-ode2-huff-x25519-zfd-c648 | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.023 | 102.6 s | 22.3 s | **124.9 s** | $0.28 |
| crucible27-ode2-huff-x25519-zfd-c648 | `gpt-6.2-astra` | 🟩🟩🟥🟩🟩🟥🟥🟩🟥🟥🟩🟥 | 6/12 (50.0%) | $1.467 | 253.6 s | 89.5 s | **343.1 s** | $17.61 |
| crucible27-ode2-huff-x25519-zfd-c648 | `gpt-6.2-sol` | 🟥🟥🟥🟥🟩🟥🟥🟥🟥🟥🟥🟥 | 1/12 (8.3%) | $0.550 | 444.5 s | 108.0 s | **552.5 s** | $6.60 |
| **crucible27-ode2-huff-x25519-zfd-c648** | **All models** | — | **7/36 (19.4%)** | **$0.680** | **266.9 s** | **73.3 s** | **340.1 s** | **$24.49** |

### crucible27-ode2-huff-x25519-zfd-c648 — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.022 | 93.4 s | 35.6 s | **129.0 s** |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.023 | 134.3 s | 45.1 s | **179.4 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.023 | 77.7 s | 63.9 s | **141.6 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.013 | 45.4 s | 27.8 s | **73.2 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟩 PASS | $1.512 | 282.1 s | 175.8 s | **457.9 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟩 PASS | $1.515 | 283.1 s | 116.0 s | **399.1 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $2.075 | 385.0 s | 415.7 s | **800.7 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.959 | 369.3 s | 121.7 s | **491.0 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.653 | 545.0 s | 464.8 s | **1009.8 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.679 | 565.2 s | 189.2 s | **754.4 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.747 | 619.8 s | 121.5 s | **741.4 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.720 | 579.5 s | 191.9 s | **771.4 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.028 | 126.4 s | 17.8 s | **144.2 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.024 | 125.5 s | 6.2 s | **131.7 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.032 | 143.2 s | 1.9 s | **145.1 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.022 | 92.0 s | 7.9 s | **100.0 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟩 PASS | $0.860 | 119.4 s | 26.9 s | **146.3 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟩 PASS | $1.072 | 144.1 s | 39.7 s | **183.7 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟩 PASS | $1.094 | 130.9 s | 33.5 s | **164.4 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟩 PASS | $1.086 | 137.1 s | 26.3 s | **163.4 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.428 | 351.6 s | 124.6 s | **476.2 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟩 PASS | $0.336 | 263.6 s | 40.9 s | **304.5 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.398 | 304.9 s | 12.4 s | **317.4 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.378 | 279.3 s | 40.2 s | **319.6 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.035 | 179.0 s | 22.4 s | **201.4 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.018 | 73.0 s | 13.4 s | **86.3 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.022 | 78.7 s | 15.6 s | **94.3 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.018 | 62.2 s | 9.9 s | **72.1 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.715 | 328.6 s | 55.6 s | **384.3 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.473 | 274.9 s | 43.4 s | **318.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.437 | 254.0 s | 2.1 s | **256.1 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.810 | 334.4 s | 17.1 s | **351.5 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.549 | 447.7 s | 42.7 s | **490.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.520 | 414.3 s | 50.7 s | **465.0 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.595 | 485.2 s | 4.2 s | **489.3 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.596 | 477.9 s | 13.0 s | **490.9 s** |

### Paired Baseline Delta (`results-crucible26-ode2-huff-x25519-zfd-c647.json` -> `results-crucible27-ode2-huff-x25519-zfd-c648.json`)
- **Matched cells:** 36 | **Strict passes:** 7 -> **7** (+0) | **Spend:** `$25.93` -> `$24.49`
- **FAIL -> PASS flips:** `x25519`/gpt-6.2-astra/arm64/exp_prompt, `x25519`/gpt-6.2-astra/arm64/exp_selfload, `zstd_frame_decode`/gpt-6.2-astra/arm64/exp_selfload, `zstd_frame_decode`/gpt-6.2-sol/arm64/exp_selfload
- **PASS -> FAIL flips:**
  - `x25519` `gpt-6.2-astra` `x86_64` `exp_selfload`: `['place_error', 'reg_alloc_no_free_reg', 'arith_need_entail', 'arith_need_entail', 'passed']` -> `['place_error', 'compile_or_parse_error', 'spec_need_open', 'arith_need_entail', 'arith_need_entail']`
  - `zstd_frame_decode` `gpt-6.2-sol` `arm64` `exp_prompt`: `['arith_need_entail', 'arith_need_entail', 'passed']` -> `['unsupported_spec_or_hl', 'arith_need_entail', 'arith_need_entail', 'arith_need_entail', 'arith_need_entail']`
  - `zstd_frame_decode` `gpt-6.2-sol` `x86_64` `exp_prompt`: `['arith_need_entail', 'arith_need_entail', 'arith_need_entail', 'passed']` -> `['reg_alloc_no_free_reg', 'compile_or_parse_error', 'arith_need_entail', 'arith_need_entail', 'unsupported_spec_or_hl']`
  - `zstd_frame_decode` `gpt-6.2-sol` `x86_64` `exp_selfload`: `['reg_alloc_no_free_reg', 'arith_need_entail', 'arith_need_entail', 'arith_need_entail', 'passed']` -> `['arith_need_entail', 'arith_need_entail', 'arith_need_entail', 'arith_need_entail', 'arith_need_entail']`
- **Passing in both:** `zstd_frame_decode`/gpt-6.2-astra/arm64/exp_prompt, `zstd_frame_decode`/gpt-6.2-astra/x86_64/exp_prompt, `zstd_frame_decode`/gpt-6.2-astra/x86_64/exp_selfload

| Failure / Round Category | Baseline | Current | Delta |
| --- | ---: | ---: | ---: |
| `concrete_counterexample` | 13 | 4 | **-9** |
| `arith_need_compare` | 19 | 25 | **+6** |
| `call_contract_args` | 0 | 6 | **+6** |
| `compile_or_parse_error` | 26 | 20 | **-6** |
| `stack_budget_exceeded` | 6 | 0 | **-6** |
| `arith_need_entail` | 57 | 61 | **+4** |
| `reg_alloc_no_free_reg` | 11 | 7 | **-4** |
| `spec_need_open` | 3 | 7 | **+4** |
| `unsupported_spec_or_hl` | 1 | 4 | **+3** |
| `no_candidate` | 2 | 4 | **+2** |
| `place_error` | 10 | 12 | **+2** |
| `trace_refusal` | 16 | 14 | **-2** |
| `entry_missing` | 0 | 1 | **+1** |
| `spec_fact_form` | 1 | 0 | **-1** |
| `passed` | 7 | 7 | **+0** |

### Self-Load Experience Audit (`exp_selfload` vs `exp_prompt`)
- **Matched pairs:** 18 | **Passes:** `exp_selfload` 4/18 vs `exp_prompt` 3/18 | **Latency:** `exp_selfload` faster on 12/18 pairs by active wall time (API+tool mean: 314.2s vs 366.1s)
- **No LOAD turns issued:** 4/18 (`zstd_frame_decode__claude-haiku-5.5__x86_64__exp_selfload`, `zstd_huffman_literals__claude-haiku-5.5__arm64__exp_selfload`, `zstd_huffman_literals__claude-haiku-5.5__x86_64__exp_selfload`, `zstd_huffman_literals__gpt-6.2-astra__arm64__exp_selfload`)
- **Skipped `field_notes.md`:** 4/18

## 2. Ode Toolchain Behavior (Steps 1–8)
- **Steps 1–2 (Fresh-Context Audits):** The design was recorded at `56c11a7`. Six independent reviews ($0.6156) informed `200d5e0`, including the test that a slice without a right endpoint cannot silently turn a full list into a prefix. The tool now shares packed sequence lowering and reports facts at the lexical proof boundary. On a saved C26 input, `check --fn` had skipped local calls and reported a false mismatch. We fixed selection rather than duplicating the probes already in `pack`.
- **Step 3 (Run):** Both runs used 172 rounds. C26 passed three attempts in round 3, two in round 4 and two in round 5. C27 passed one in round 3 and six in round 4. The C27 reference controls passed on both targets, with 26 X25519, 50 frame and 56 Huffman native cases per target. We also replayed all 15 prior passing attempts with proof caching off and checked the chosen contract IDs with both verifiers.
- **Steps 4–5 (Harness Bugs & Speedups):** Summed tool seconds by task went from 2,786.72 to 1,969.02 for X25519, 307.67 to 378.40 for frames and 247.39 to 290.16 for Huffman. Total tool time fell from 3,341.78 to 2,637.58 seconds. The largest single attempt fell from 991.81 to 464.80 tool seconds. Summed API waits rose from 9,068.43 to 9,607.73 seconds. Suite elapsed time fell from 1,605.74 to 1,269.98 seconds. These sums overlap across workers. Future rounds now record per-function search attempts, arithmetic charges, duration, role and cache source separately from the diagnostic sent to the cOder. HTTP error responses are closed before retries. No timing threshold was used to accept code.
- **Step 6 (Verifiers):** All seven passing binaries met the chosen contract through both verifiers and passed native cases. We found no disagreement in those runs. That is not a proof of parity for other binaries. The post-run changes report why a byte input failed by replaying the same input rule in isolation. The error text in the soundness proof and the verifier use the same definition. No additional condition for accepting code was introduced.
- **Step 7 (Compiler / Prover / Adviser):** There were 32 search-budget reports in C26 and 26 in C27. Of the 25 `arith_need_compare` rounds in C27, six hit a limit (C26: four of 19). The rise in `call_contract_args` from zero to six partly reflects the classifier fix: the primary messages show four in C26. Post-run commit `361d352` separates the stop cause from the question and avoids missing-fact advice on a limit. The selected question alone cannot tell the cOder why search stopped. A larger global search was not added.
- **Step 8 (Docs & Error Messages):** The live Quickstart used a tested word-count versus byte-count example. After the run, `361d352` moved list and disjunction errors to the offending clause, distinguished constant bounds from relations between inputs, and clarified division and remainder diagnostics. C27 had 20 `compile_or_parse_error` rounds versus 26, no `stack_budget_exceeded` rounds versus six, and four `concrete_counterexample` rounds versus 13. Different candidates and new labels prevent attributing those counts to one intervention. An AArch64 stack adjustment that cannot encode the frame size is now counted separately from a contract stack budget.

## 3. Ode Language Learnings & Step 9 Residual Failure RCA

The four gains were all on ARM64: both Astra X25519 arms and both Astra and Sol frame self-load. Three Astra frame attempts passed in both runs. The four losses tell different stories:

- Astra x86-64 X25519 self-load stopped in the ladder after 6,000 queries. The displayed bit question is not evidence that a bit must always equal one.
- Sol ARM64 frame prompt stopped at the header result at a search limit. Sol x86-64 frame self-load also stopped at a limit, in frame validation. Replay of the latter counted 4,935 queries and 2,500 steps without progress at one goal.
- Sol x86-64 frame prompt used a general equality on two remaining suffixes. Replay now points to line 165, not the prefix on line 164.

For the separate Astra x86-64 X25519 prompt attempt, replay identified arguments 2 and 3 of `plus` as 32-byte local inputs. The verifier could not recover all four-byte words. This is more precise than saying an inline store can never suffice. There is another limit: even when the input passes, known words alone need not provide the sequence relation required at the caller's return. Extending that relation would require a separate design and soundness argument. The current changes only report the failure.

All seven C27 passes and six references passed dual audit after the fixes. Six saved failures exercised two input diagnostics, two budget stops and two source errors. None counts as a new pass. The test suite reported 369 passes and three skips; the ISA matrix, soundness tests and search-view tests also passed. The four post-run reviews cost $2.6471, separate from the live suite. Of 36 required dispositions, 11 record tool fixes, 18 identify candidate limitations and seven are deferred (two symbol-scan cases and five latency cases). A fixed diagnostic is not a fixed candidate.

**Next discriminating test:** start with identical failing sources, give fresh cOders either the previous or the new message and compare the next edit at the same obligation. Include the two held-call cases and the Huffman rank-to-symbol boundary. Keep prompt size and scheduling changes separate. That would test the effect of feedback more directly than another fresh-program comparison.

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:arith_need_compare_e7edec24` | `arith_need_compare` | 19 (5) | `model_limit` | Comparisons include X25519 code writing zeros. No branch or wider search can supply missing scalar multiplication. |
| `cluster:arith_need_entail_bee2225d` | `arith_need_entail` | 12 (4) | `fixed` | `361d352` — Report the search stop separately from the sampled below request. The final x86-64 ladder still reaches 6,000 queries. |
| `cluster:arith_need_entail_48d288d1` | `arith_need_entail` | 8 (2) | `model_limit` | Haiku omits tree and stream decoding. A size-format restriction would exclude valid inputs. |
| `cluster:arith_need_compare_f11a5f97` | `arith_need_compare` | 6 (2) | `fixed` | `361d352` — Keep six comparison reports at a limit distinct from ordinary comparisons. The selected question need not lack a fact. |
| `cluster:call_contract_args_0702bd22` | `call_contract_args` | 6 (2) | `fixed` | `361d352` — Replay names inputs 2 and 3 of plus in ladder R5. The verifier cannot recover every local word. No change to acceptance. |
| `cluster:arith_need_entail_4946cef3` | `arith_need_entail` | 4 (2) | `model_limit` | The skip walk needs a relation to the original input, not just a bound on the cursor at the magic-word test. |
| `cluster:spec_need_open_4bbceaa1` | `spec_need_open` | 7 (1) | `fixed` | `361d352` — Three of seven spec requests came at a search limit. Stop inferring depth exhaustion from the count of opens. |
| `cluster:arith_need_entail_1d1263a8` | `arith_need_entail` | 1 (1) | `deferred` | The rank step passed but separate scans do not establish the symbol prefix. Need a matched lookup-helper control before proposing a new rule. |
| `cluster:arith_need_entail_2278aa4f` | `arith_need_entail` | 1 (1) | `deferred` | The sorted-symbol equality stops at inner scan entry. Test a named lookup with the existing contract before changing proof rules. |
| `cluster:arith_need_entail_5f25836c` | `arith_need_entail` | 1 (1) | `model_limit` | The load needs tp < src.len. A bound allowing equality is insufficient; do not wrap the address. |
| `cluster:arith_need_entail_63936f25` | `arith_need_entail` | 1 (1) | `model_limit` | The le64 result equation needs both halves of a word. No contrary execution was established. |
| `cluster:arith_need_entail_998796c2` | `arith_need_entail` | 1 (1) | `model_limit` | The tree-header read in weights still lacks a strict bound on the address. Do not weaken the contract. |
| `cluster:arith_need_entail_9bf8c5ac` | `arith_need_entail` | 1 (1) | `fixed` | `361d352` — Replay reports 4,935 queries and 2,500 steps without progress. Group by request and goal, not the register map. |
| `cluster:compile_or_parse_error_1696f140` | `compile_or_parse_error` | 1 (1) | `fixed` | `361d352` — The disjunction diagnostic now names the actual clause at line 229 with source fields and the spec alias. |
| `cluster:compile_or_parse_error_7cf8e669` | `compile_or_parse_error` | 1 (1) | `model_limit` | The candidate calls a function inside a condition. The diagnostic already explains how to bind the result first. |
| `cluster:reg_alloc_no_free_reg_2116bbbd` | `reg_alloc_no_free_reg` | 1 (1) | `model_limit` | The expression keeps 13 eligible registers occupied. The cOder chooses which values to put in a frame or compute later. |
| `cluster:trace_refusal_d91b11b2` | `trace_refusal` | 1 (1) | `model_limit` | The branch depends on ok, which is kept out of the trace. Do not relax the trace contract. |
| `cluster:unsupported_spec_or_hl_6fb3f57b` | `unsupported_spec_or_hl` | 1 (1) | `fixed` | `361d352` — Replay rejects the suffix equality at line 165 before search and distinguishes the valid prefix at line 164. |
| `cluster:arith_need_entail_853f8da2` | `arith_need_entail` | 5 (0) | `model_limit` | Intermediate header cases stop at a field-width decision. All four Astra frame attempts eventually pass. |
| `cluster:no_candidate_1bb6891c` | `no_candidate` | 4 (0) | `model_limit` | Four replies contained no candidate. No token limit event supports a change to the generation cap. |
| `cluster:concrete_counterexample_68f2ba7e` | `concrete_counterexample` | 3 (0) | `model_limit` | Actual disagreements. A comment edit in fe_decode repeated the mismatch. The Huffman header edit progressed. |
| `cluster:place_error_84632a61` | `place_error` | 3 (0) | `model_limit` | Early return paths do not establish writes of every promised byte. Arithmetic search cannot supply missing stores. |
| `cluster:arith_need_entail_15b4c45d` | `arith_need_entail` | 2 (0) | `model_limit` | Astra replaced split output loops with a per-byte helper. Both final ARM64 frame versions pass. |
| `cluster:arith_need_entail_38804e92` | `arith_need_entail` | 2 (0) | `fixed` | `361d352` — Apply limit wording to same as well as compare. No missing-fact advice for sampled steps. |
| `cluster:arith_need_entail_63c4d729` | `arith_need_entail` | 2 (0) | `model_limit` | Preserving header facts and the block start advanced Sol past write_payload but did not solve the entire decoder. |
| `cluster:arith_need_entail_6966e2ba` | `arith_need_entail` | 2 (0) | `fixed` | `361d352` — Separate the limit from the address question. A later edit checked the packed interval. No full Huffman pass. |
| `cluster:arith_need_entail_9a282023` | `arith_need_entail` | 2 (0) | `model_limit` | Sol replaced the nibble helper with a matching parity branch. The next stop was in tree_info. |
| `cluster:arith_need_entail_f6a9d15b` | `arith_need_entail` | 2 (0) | `model_limit` | Both Astra x86-64 frame attempts used a per-byte helper to establish the output prefix and eventually passed. |
| `cluster:compile_or_parse_error_69ff6161` | `compile_or_parse_error` | 2 (0) | `model_limit` | Both mutable declarations used =. The tool already gives the precise := correction. |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | API 545.01s, tool=464.8s. Saved pack timings lack per-function costs. Telemetry landed in 361d352; a prompt or scheduling change needs its own paired trial. |
| `straggler:x25519__gpt-6.2-astra__x86_64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | API 384.98s, tool=415.72s. Saved pack timings lack per-function costs. Telemetry landed in 361d352; a prompt or scheduling change needs its own paired trial. |
| `straggler:x25519__gpt-6.2-sol__x86_64__exp_selfload` | `meta_speedup` | 5 (0) | `deferred` | API 579.47s, tool=191.92s. Saved pack timings lack per-function costs. Telemetry landed in 361d352; a prompt or scheduling change needs its own paired trial. |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_selfload` | `meta_speedup` | 5 (0) | `deferred` | API 565.21s, tool=189.16s. Saved pack timings lack per-function costs. Telemetry landed in 361d352; a prompt or scheduling change needs its own paired trial. |
| `straggler:x25519__gpt-6.2-sol__x86_64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | API 619.82s, tool=121.53s. Saved pack timings lack per-function costs. Telemetry landed in 361d352; a prompt or scheduling change needs its own paired trial. |
| `surge:arith_need_compare` | `arith_need_compare` | 25 (0) | `fixed` | `361d352` — Of 25 comparison reports, six came at a limit versus four of 19 in C26. Retain both stop cause and request. |
| `surge:call_contract_args` | `call_contract_args` | 6 (0) | `fixed` | `361d352` — Four C26 call failures had place labels. Comparing primary messages gives four to six, not zero to six. Name the failed inputs. |

### Automated Smell Hits
- `framerun_join_or_multibyte`: 1 files
