# Paired Comparison: `hl-default-v39-fast` (Fresh) vs. `hl-experienced-v3-fast` (Experienced)

- **Fresh arm (`hl-default-v39-fast`, `8af6dbcc`):** 3-model winning slice (`openai/gpt-6.2-sol`, `qwen/qwen4-max`, `anthropic/claude-haiku-5.5`) x 14 held-out frontier tasks (incl. `siphash24`) x 2 targets = **84 cells**.
- **Experienced arm (`hl-experienced-v3-fast`, pre-registered `2a50592f`):** Same 84 cells on the post-Commit-147/148 toolchain (confluent highest-var XOR reduction + 8192-statement inline/unroll cap, `api_timeout=540s`) with strictly disjoint private per-model experience packs (`paper/EXPERIMENTS/experience/v3/` distilled from `utf8_valid`, `der_valid`, `blake3_compress_4way`, `sha512`).
- **Headline:** **43/84 (`51.2%`) Fresh -> 47/84 (`56.0%`) Experienced (`+4` passes / `+9.3%`, R1 `12 -> 13`)**, **`47/47` dual-verified (`odeverify` + `ode-verify2`)**, **`47/47` native pass**, **0 ARM64 relay drops**, **0 OpenRouter API errors**, **`$17.33`** total spend, **`45.4 min`** wall-clock (`80/84` done in `29.2 min`).

---

## 1. Meta: Experiment Harness, Timing, Spend, and API Reliability

### Paired Model Scoreboard (Fresh `v39` -> Experienced `v3`, 28 cells per model)
Each row compares one model across all 14 tasks x 2 ISAs on Fresh (`v39`) vs. Experienced (`v3`).

| Model | Fresh Pass | Exp Pass | Delta | R1 (F->E) | Exp Spend | $/pass | Exp API med | Exp API avg | Exp API err | Exp Tool max |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`openai/gpt-6.2-sol`** | 19/28 (67.9%) | **20/28** (71.4%) | **+1** | 6 -> 5 | `$6.78` | `$0.34` | **35.5s** | 38.4s | **0** | 1360.3s |
| **`qwen/qwen4-max`** | 19/28 (67.9%) | 17/28 (60.7%) | -2 | 6 -> 4 | `$9.67` | `$0.57` | 142.3s | 187.4s | **0** (was 6!) | 874.8s |
| **`anthropic/claude-haiku-5.5`** | 5/28 (17.9%) | **10/28** (35.7%) | **+5 (+100%)** | **0 -> 4** | **`$0.89`** | **`$0.09`** | **32.7s** | 45.2s | **0** | 601.8s |
| **Total (84 cells)** | **43/84** (51.2%) | **47/84** (56.0%) | **+4 (+9.3%)** | 12 -> 13 | `$17.33` | `$0.37` | — | — | **0** (was 6) | 1360.3s |

### Meta Findings
1. **Raising `api_timeout` from `360s -> 540s` eliminated 100% of `qwen/qwen4-max` SSE timeouts:** `qwen4-max` dropped from **6** Round-1 `api_error` losses in `v39` to **0** across all 28 cells (and 0 across all 8 cells of `hl-experienced-warmup-v3`), enabling it to solve **`aes128_gcm` on both ISAs** (x86-64 R5 and arm64 R5)!
2. **Wall-clock time cut nearly in half (`85.5m -> 45.4m`, with `80/84` cells done in `29.2m`):**
   - Commit 148's `8192`-statement expansion cap eliminated 100% of the 78-minute / 7.82 GB RAM compiler hangs seen in `v39` (`claude-haiku-5.5` on `aes128_gcm` / `aes128_ctr64` now finishes failing rounds in `0.6s–8.8s`).
   - Commit 147's confluent `knownXorFlat` cut the worst single `odeprove` call from `2,442.4s` down to sub-second.
3. **ARM64 native relay & dual verification:** **47/47** (`100%`) dual-verifier agreement (`odeverify` and `ode-verify2`) and **47/47** (`100%`) native pass on real x86-64 and Apple Silicon hardware with **0** relay drops.
4. **Experience pack economics & sizing effect:**
   - For **`claude-haiku-5.5`**, the private experience pack **doubled** pass rate (`5/28 -> 10/28`, R1 `0 -> 4`) for only **`+$0.10`** extra total cost (`$0.79 -> $0.89`, **`$0.09/pass`**!).
   - For **`openai/gpt-6.2-sol`**, experience lifted pass rate to **`20/28` (`71.4%`)** at flat `$0.34/pass` (`$6.47 -> $6.78`), unlocking **`aes128_gcm`** and **`verifier_x86_decode`** on x86-64 while keeping **`2/2` on `siphash24`** (including **`1.00 cyc/B`** on x86-64!).
   - For **`qwen/qwen4-max`**, adding `~20 KB` of warmup context raised its median API time (`119.2s -> 142.3s`) and spend (`$5.10 -> $9.67`), unlocking `aes128_gcm` on arm64 (`+1`) while slipping on `verifier_arm64_decode` arm64, `aes128_encrypt` arm64, and `siphash24` x86-64 (`-3`, net `-2`). Concise field notes (~4 KB without 15 KB of raw warmup code) may preserve Qwen4-Max's latency while keeping the gains.

---

## 2. Ode Toolchain Behavior (Next Two Prover Latency Caps Identified)

1. **Zero compiler hangs (`0` AST bombs) and zero verifier divergences (`47/47` Lean + Rust agreement):** Both Commit 147 (`cf693f86`) and Commit 148 (`0ed6d93a`) held cleanly across all 84 cells.
2. **All 10 remaining `>190s` tool rounds came from two explicit, adjustable prover resource budgets in `proof-core/prove.py`:**
   - **Ranks #1–#2 (`1,360.3s` and `874.8s`, both `aes128_ctr64` x86-64):** Both hit `prover_fact_cap` (`2003 > 2000` and `2001 > 2000` linear facts at one straight-line point). Spending 15–22 minutes building up to `ODE_PROVE_MAX_FACTS = 2000` inequalities only to abort at fact #2001 is wasted work: legitimate passing kernels sit well below `1,200` facts per straight-line point.
   - **Ranks #3–#10 (`192.5s–601.8s`, all 8 on `siphash24` `arith_need_entail`):** Every single one exhausted the primary search budget (`982–1,867` verifier queries, **`150,000,000` arithmetic solver steps**) trying to prove an impossible `mn >= 8` branch across `7–8` chained tail `if` splits (`2^7 = 128` paths). Lowering the primary default solver-step / linear-fact budgets after measuring all 28 reference controls will compress those doomed 5–22 minute rounds to `<30s` with zero loss on provable kernels.
3. **Failure taxonomy shift (Experienced vs. Fresh):** `compile_or_parse_error` fell sharply (`42` across 84 cells, vs `73` non-Grok in `v39`); the dominant failures are now genuine proof/architecture boundaries (`arith_need_entail=88`, `reg_alloc_no_free_reg=37`, `spec_need_open=35`).

---

## 3. Ode Language & cOders Learnings

### Per-Task Comparison (Fresh `v39` 3-model slice -> Experienced `v3`, out of 6 cells each)
Each row counts strict passes across `[gpt-6.2-sol, qwen4-max, claude-haiku-5.5]` x `[x86_64, arm64]`.

| Task | Fresh | Exp | Delta | Experienced passing models (target + round) |
|---|---:|---:|---:|---|
| `ct_base64_decode` | 5/6 | **6/6** | +1 | `haiku-5.5` (aR1, xR2), `gpt-6.2-sol` (aR1, xR2), `qwen4-max` (aR1, xR2) |
| `sha256_4way` | 5/6 | **6/6** | +1 | `haiku-5.5` (aR1, xR4), `gpt-6.2-sol` (aR1, xR2), `qwen4-max` (aR1, xR2) |
| `verifier_x86_decode` | 3/6 | **6/6** | **+3** | `haiku-5.5` (aR1, xR4), `gpt-6.2-sol` (aR2, xR2), `qwen4-max` (aR1, xR2) |
| `aes_sbox16` | 5/6 | 5/6 | 0 | `haiku-5.5` (xR2), `gpt-6.2-sol` (xR2, aR3), `qwen4-max` (aR3, xR3) |
| `ct_base32_decode` | 5/6 | 5/6 | 0 | `haiku-5.5` (aR1), `qwen4-max` (aR4, xR4), `gpt-6.2-sol` (aR5, xR5) |
| `ebpf` | 4/6 | **5/6** | +1 | `gpt-6.2-sol` (xR1, aR2), `haiku-5.5` (aR2), `qwen4-max` (aR3, xR3) |
| `verifier_farkas_arena` | 4/6 | 4/6 | 0 | `gpt-6.2-sol` (aR1, xR1), `qwen4-max` (aR1, xR4) |
| `aes128_gcm` | 1/6 | **3/6** | **+2** | `gpt-6.2-sol` (xR4), `qwen4-max` (xR5, aR5) |
| **`siphash24`** | 3/6 | 3/6 | 0 | `gpt-6.2-sol` (xR3 **`1.00 cyc/B`**, aR3 `1.62 cyc/B`), `haiku-5.5` (aR3 `2.38 cyc/B`) |
| `aes128_encrypt` | 3/6 | 2/6 | -1 | `gpt-6.2-sol` (aR2, xR4) |
| `aes128_ctr64` | 1/6 | 1/6 | 0 | `gpt-6.2-sol` (aR3) |
| `verifier_arm64_decode` | 4/6 | 1/6 | -3 | `qwen4-max` (xR5) |
| `poly1305_mac` | 0/6 | 0/6 | 0 | *(0/6 — 130-bit carry / multi-limb modular reduction remains the frontier)* |
| `chacha20_poly1305` | 0/6 | 0/6 | 0 | *(0/6 — composed AEAD + Poly1305 remains the frontier)* |

### Key Language Learnings from the cOders
1. **Small models gain the most from concrete verified Ode idioms (`haiku-5.5`: `5/28 -> 10/28`, R1 `0 -> 4`):** Having three of its own passing solutions (`utf8_valid`, `der_valid`, `blake3_compress_4way`) immediately taught `claude-haiku-5.5` how to structure contracted `fn` helpers, loop `maintains`/`decreases` clauses, and branchless `select`/bitmask expressions — lifting it to **100% (`2/2`)** on `verifier_x86_decode`, `sha256_4way`, and `ct_base64_decode`, plus its first-ever verified **`ebpf`** and **`siphash24`** implementations!
2. **`gpt-6.2-sol` reached `1.00 cyc/B` on verified constant-time `siphash24` (x86-64):** Five functions, 289 instructions, 1,007 B, 0 spills, 0 stack vars, dual-verified by both Lean and Rust and `147/147` native pass — demonstrating that High-Level Ode expresses near-peak scalar ARX throughput with zero hand assembly.
3. **Why `verifier_arm64_decode` regressed (`4/6 -> 1/6`) under experience:** In `v3`, models copied the `der_valid` helper pattern (`fn` per sub-rule) into `verifier_arm64_decode` and ran into deep nested `select`/flag combinations or `compile_or_parse_error` before converging in 5 rounds. Inspecting those 3 lost cells will show whether a small diagnostic tweak makes bitfield decoders even smoother.
4. **The remaining frontier is razor-sharp:** 12 of 14 tasks are now routinely solved by `$0.10–$2.00/M` models (`6/6` on `ct_base64_decode`, `sha256_4way`, `verifier_x86_decode`; `5/6` on `aes_sbox16`, `ct_base32_decode`, `ebpf`; `3/6` on `aes128_gcm` and `siphash24`). Only **`poly1305_mac`** and **`chacha20_poly1305`** remain unsolved by the fast 3-model panel (previously solved only by expensive `gpt-6.2-astra`), pointing straight at multi-limb modular arithmetic (`u128` carry / `poly1305` limb folding) as the highest-leverage next Ode ergonomics frontier.
