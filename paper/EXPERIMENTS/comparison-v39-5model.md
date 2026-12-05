# Forensic Analysis: `hl-default-v39-fast` (5-Model Fresh Benchmark + New `siphash24` Challenge)

- **Run ID:** `hl-default-v39-fast` (pre-registered in `a21f0ad2` before any paid API calls)
- **Matrix:** 14 held-out frontier tasks (13 `v38` tasks + new constant-time `siphash24`) x 5 models x 2 targets (`x86_64`, `arm64`) = **140 cells** (`535` total rounds)
- **Headline:** **47/140 strict passes** (`47/47` dual-verified by both Lean `odeverify` and Rust `ode-verify2`, `47/47` native pass across x86-64 and Apple Silicon, **0** ARM64 relay drops), **`$23.72`** total spend (`$0.17/cell`, `$0.50/pass`), **`85.5 min`** wall-clock.

---

## 1. Meta: Experiment Harness, Timing, Spend, and Model Viability

### Overall Model Comparison
Each row summarizes one model across all 28 cells (14 tasks x 2 ISAs) on the Fresh arm (`docs/QUICKSTART.md` only, `effort="medium"`, `max_rounds=5`).

| Model | Pass | x86-64 | arm64 | R1 | Rounds | Spend | $/cell | $/pass | API med | API avg | API max | Tool max | API err |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`openai/gpt-6.2-sol`** | **19/28** (67.9%) | 9/14 | 10/14 | **6** | 92 | `$6.47` | `$0.23` | `$0.34` | **33.6s** | 36.6s | 85.6s | 414.3s | **0** |
| **`qwen/qwen4-max`** | **19/28** (67.9%) | 10/14 | 9/14 | **6** | 72 | `$5.10` | `$0.18` | **`$0.27`** | 119.2s | 149.3s | 357.3s | 392.6s | 6 |
| **`anthropic/claude-haiku-5.5`** | 5/28 (17.9%) | 3/14 | 2/14 | 0 | 131 | **`$0.79`** | **`$0.03`** | **`$0.16`** | 23.6s | 35.1s | 127.7s | 4696.8s | **0** |
| **`moonshotai/kimi-k3.1-pro`** | 4/28 (14.3%) | 2/14 | 2/14 | 1 | 132 | `$8.00` | `$0.29` | `$2.00` | **11.8s** | 15.8s | 74.3s | 997.7s | **0** |
| **`x-ai/grok-4.7`** | 0/28 (0.0%) | 0/14 | 0/14 | 0 | 108 | `$3.36` | `$0.12` | n/a | 21.2s | 30.5s | 170.3s | 0.2s | 9 |
| **Total** | **47/140** (33.6%) | 24/70 | 23/70 | 13 | 535 | `$23.72` | `$0.17` | `$0.50` | — | — | — | — | 15 |

### Meta Findings
1. **Why wall-clock stretched to 85.5 minutes (two isolated straggler classes):**
   - `130/140` cells finished in **39.8 minutes**. The remaining 45.7 minutes were consumed by just **two bugs** in Ode itself (detailed in Section 2): two Haiku compiler runs stuck at **4,696.8s** (`78.3m`, 3.76 GB RSS) and **4,655.0s** (`77.6m`, 7.82 GB RSS) inside `hl_inline.py` (terminated cleanly by PID after confirming runaway AST growth so the suite could finalize), plus 13 `siphash24` prover rounds of `246s–2,442.4s` inside `Core.lean`'s `knownXorFlat`. Without those two bugs, the 140-cell suite runs in ~20–25 minutes.
2. **ARM64 native relay & dual verification:** **47/47** (`100%`) dual-verifier agreement (`odeverify` and `ode-verify2`) and **47/47** (`100%`) real-silicon native test passes with **0** relay drops across all 85.5 minutes.
3. **`x-ai/grok-4.7` is incompatible with single-turn tool-less code generation:** Across 99 non-timeout rounds, `grok-4.7` emitted zero `.ode` programs. Instead it wrote agentic prose narrating tool calls that do not exist (*"Let me inspect the toolchain and any related examples first"*), hitting `compile_or_parse_error` in `0.2s` every round and spending `$3.36` for `0/28`. Drop `x-ai/grok-4.7` from the panel.
4. **`openai/gpt-6.2-sol` and `qwen/qwen4-max` tie for #1 (`19/28` each) at a fraction of `gpt-6.2-astra`'s cost:**
   - **`openai/gpt-6.2-sol`** (`$6.47`, `$0.34/pass`) matched `17/26` on the 13 `v38` tasks (vs `gpt-6.2-astra` `23/26` at `$15.28`), solved brand-new `siphash24` on **both ISAs**, had **0 API errors**, and averaged only `36.6s/round` (max `85.6s`).
   - **`qwen/qwen4-max`** (`$5.10`, `$0.27/pass`) achieved **`19/22` (`86.4%`)** on cells where OpenRouter returned a response! All 6 of its big-crypto zero-round losses (`poly1305_mac` x2, `chacha20_poly1305` x2, `aes128_gcm` arm64, `aes128_ctr64` x86-64) were Round-1 `360s` SSE timeouts (`api_error`) caused by its `119.2s` median / `149.3s` mean API latency on long specs. Raising `api_timeout` (e.g. `540s`) for `qwen4-max` removes that bottleneck cleanly.
   - **`moonshotai/kimi-k3.1-pro`** cost `$8.00` for only `4/28` (`$2.00/pass`) — now the most expensive model in the panel per pass (7.4x more per pass than `qwen4-max` and 5.9x more than `gpt-6.2-sol`).
5. **Shared 13-task stability vs `v38` Fresh:** `claude-haiku-5.5` moved `6/26 -> 5/26` (`-1`), `kimi-k3.1-pro` moved `5/26 -> 4/26` (`-1`) — within single-run stochastic noise.

---

## 2. Ode Toolchain Behavior (Two >100,000x Bugs Caught Live)

Every single one of the **top 15 slowest tool rounds** in the entire 535-round suite belonged to just **two reproducible toolchain bugs**:

1. **Bug #1 — `Core.lean` `knownXorFlat` quadratic Simplex blowup (Ranks #3–#15, all 13 on `siphash24`, `246.1s–2,442.4s`):**
   - Commit 146's `knownXorFlat` ran `xorBagCancel` using Simplex `plainEq` on depth-4 `xorAtoms` across every `.xor` entry in `s.known` on every XOR instruction. In `siphash24` kernels with 4–8 straight-line SipRounds (40–80+ chained XORs and 300+ inequalities), a single `odeprove` call (`siphash24__claude-haiku-5.5__x86_64__ode R1`) ran for **2,442.4s (`40.7 min`)**.
   - **Fixed in Commit 147 (`cf693f86`):** Replaced fixed-depth `xorAtoms` + Simplex `plainEq` with highest-var-first confluent XOR reduction (`xorReduce`, fuel 12) using O(1) syntactic `Lin.same` (zero Simplex calls, plus early-skip when neither operand is a known XOR). On the exact captured 2,442.4s `siphash24` reproducer, `odeprove` dropped from **2,442.4s to 0.008s (`305,300x` speedup)**, while also fixing skewed-vs-balanced depth-cutoff mismatches on deep ARX chains.
2. **Bug #2 — `lang/hl_inline.py` combinatorial `inline fn` / `unroll` AST bomb with no statement cap (Ranks #1–#2, `4,696.8s` & `4,655.0s`, 3.76–7.82 GB RSS):**
   - On `aes128_gcm` and `aes128_ctr64`, `claude-haiku-5.5` marked the entire AES GF(2^8) tower (`xt`, `gmul`, `ginv`, `sbox`) as `inline fn` and invoked `sbox` 680+ times inside nested `unroll` loops, expanding >300,000 statements (>1M instructions) in one function with no statement cap in `_expand_hl_inlines`.
   - **Next fix (Commit 148):** Add a deterministic `MAX_INLINE_STMTS = 8192` / `MAX_UNROLL_STMTS = 8192` guard in `lang/hl_inline.py` / `lang/hl_ast.py` that fails in `<0.05s` with a concrete message telling the coder to make large or heavily-reused helpers plain `fn`s with contracts.
3. **Zero verifier divergences and zero `advise` `cyc/B` misreports:** Commit 145's `whole_sim` callee suppression and updated `classify_failure` buckets held cleanly across all 535 rounds (only 15 `other` rounds total, including the two terminated AST-bomb hangs and 3 contract-syntax messages about non-scalar `fn` parameters).

---

## 3. Ode Language & cOders Learnings

### Per-Task Pass Matrix (5 models x 2 ISAs = 10 cells per task)
Each row shows total passes out of 10 cells and which models/ISAs/rounds passed (`x` = x86-64, `a` = arm64).

| Task | Pass | Passing models (target + round) |
|---|---:|---|
| `aes_sbox16` | 6/10 | `qwen4-max` (aR1, xR3), `gpt-6.2-sol` (xR2, aR3), `haiku-5.5` (xR4), `kimi-k3.1-pro` (aR4) |
| `sha256_4way` | 6/10 | `gpt-6.2-sol` (aR1, xR2), `qwen4-max` (aR1, xR2), `kimi-k3.1-pro` (aR1), `haiku-5.5` (aR4) |
| `ct_base32_decode` | 5/10 | `haiku-5.5` (xR2), `gpt-6.2-sol` (aR4, xR4), `qwen4-max` (aR4, xR4) |
| `ct_base64_decode` | 5/10 | `gpt-6.2-sol` (aR1, xR1), `qwen4-max` (aR2, xR2), `haiku-5.5` (aR3) |
| `ebpf` | 5/10 | `qwen4-max` (aR1, xR5), `gpt-6.2-sol` (aR2, xR2), `kimi-k3.1-pro` (xR4) |
| `verifier_farkas_arena` | 5/10 | `gpt-6.2-sol` (aR1, xR1), `qwen4-max` (aR1, xR1), `kimi-k3.1-pro` (xR3) |
| `verifier_arm64_decode` | 4/10 | `haiku-5.5` (xR3), `qwen4-max` (aR3, xR4), `gpt-6.2-sol` (aR5) |
| `aes128_encrypt` | 3/10 | `gpt-6.2-sol` (xR3, aR4), `qwen4-max` (aR4) |
| **`siphash24` (new)** | **3/10** | **`gpt-6.2-sol` (xR3, aR3), `qwen4-max` (xR3)** — all 3 at **`1.62 cyc/B`**! |
| `verifier_x86_decode` | 3/10 | `gpt-6.2-sol` (aR1), `qwen4-max` (aR1, xR5) |
| `aes128_ctr64` | 1/10 | `gpt-6.2-sol` (xR4) |
| `aes128_gcm` | 1/10 | `qwen4-max` (xR4) |
| `poly1305_mac` | 0/10 | *(Fresh; `qwen4-max` timed out on R1 on both ISAs)* |
| `chacha20_poly1305` | 0/10 | *(Fresh; `qwen4-max` timed out on R1 on both ISAs)* |

### What We Learned About Ode from the cOders
1. **`siphash24` is a sharp, realistic discriminator:** Both strong models (`gpt-6.2-sol` x2 and `qwen4-max` x1) converged independently to the same clean Ode architecture — `inline fn sip_round(var v0..v3)` inside the hot 8-byte compression loop (achieving **`1.62 cyc/B`**, 0 spills, 0 stack vars) paired with small contracted `fn` helpers for tail loading and 4-round finalization (`load_tail`, `finalize4`, `finish_tail`). Weaker models tried to inline all 8 rounds + 7 tail byte checks in one function, triggering path/XOR blowups.
2. **Contracted helper decomposition (`fn` vs `inline fn`) separates `19/28` coders from `5/28` coders:** `qwen4-max` solved `aes128_gcm` cold-room in 581 lines by factoring **21 small contracted `fn`s** (`xtime8`, `gf_mul`, `gf_inv`, `sbox`, `bswap32`, `key_g`, `sr_col`, `mc_byte`, ...). By contrast, `claude-haiku-5.5` marked the whole GF(2^8) stack `inline fn`, triggering the 7.82 GB AST bomb. Adding the `MAX_INLINE_STMTS` compiler diagnostic directly teaches cOders this boundary on Round 1.
3. **Top non-grok friction points remain crisp and fixable:**
   - `arith_need_entail` (`109` rounds) + `spec_need_open` (`36` rounds): dominated by multi-round specs (`siphash24`, `poly1305_mac`, `aes128_gcm`) where unrolling >1 recursive spec step in one function asks the prover to bridge deep unfolding chains.
   - `reg_alloc_no_free_reg` (`53` rounds): expected on x86-64 (12 scalar regs) vs arm64 (22 scalar regs); strong models resolved it within 1 round using Ode's explicit `stack(x86_64)` recommendation.
   - Non-constant scalar `*` (`3` rounds) and `+=` instead of `:=` (`3` rounds): rare syntax slips quickly corrected on Round 2.
4. **Next panel recommendation:** Use `[openai/gpt-6.2-sol, qwen/qwen4-max, anthropic/claude-haiku-5.5]` (drop `x-ai/grok-4.7` for agentic non-emission; optionally drop `kimi-k3.1-pro` due to `$2.00/pass` cost), raise `api_timeout` to `540s` for `qwen/qwen4-max`, and pair `hl-default-v39-fast` against `hl-experienced-v3-fast` on the post-Commit-147/148 toolchain.
