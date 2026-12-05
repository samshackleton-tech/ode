# Post-Commit-152 Targeted Frontier Validation (`hl-experienced-v3-frontier3` vs `hl-experienced-v3-fast`)

This report compares the pre-registered 18-cell targeted validation run **`hl-experienced-v3-frontier3`** (`8a11f7c1`, post Commits 149–152) against the identical 3-task slice of **`hl-experienced-v3-fast`** (`380e9686`, post Commit 148). Every prompt, model, target ISA, and experience pack in `paper/EXPERIMENTS/experience/v3/` was held fixed; only the Ode toolchain changed (Commits 149–152).

---

## 1. Meta (Harness, Timing, Spend, Concurrency, Stragglers)

| Metric | `ev3` 3-task slice (`380e9686`) | `frontier3` (`8a11f7c1`, post-C152) | Delta |
|---|---:|---:|---:|
| Strict passes (`odeverify` + `ode-verify2` + native) | **1 / 18** (5.6%) | **4 / 18** (22.2%) | **+3 (+300%)** |
| Independent `ode-verify2` parity | 1 / 1 (100%) | **4 / 4 (100%)** | 100% |
| Real-silicon native harness pass | 1 / 1 (100%) | **4 / 4 (100%)** | 100% |
| ARM64 relay drops | 0 | **0** | 0 |
| Total spend | — | **`$4.31`** (`$0.24/cell`, `$1.08/pass`) | within `$10` cap |
| Wall-clock (18 cells, 79 rounds) | — | **`25.3 min`** (`10/18` in `7.2m`) | — |
| OpenRouter API errors | 0 | 2 (`qwen4-max` `chacha20_poly1305` R1 `540s` SSE) | +2 |

### Per-Task Strict Pass Comparison

| Task | `ev3` Baseline | `frontier3` (post-C152) | Delta | Newly Passing Cells |
|---|---:|---:|---:|---|
| **`poly1305_mac`** | 0 / 6 | **1 / 6** | **+1** | `gpt-6.2-sol` `arm64` R5 (`$0.43`, 12 fns, 1,369 insns, `NATIVE_PASS 69/69`) |
| **`verifier_arm64_decode`** | 1 / 6 | **3 / 6** | **+2** | `gpt-6.2-sol` `x86_64` R5 (`$0.30`), `qwen4-max` `arm64` R3 (`$0.22`), `claude-haiku-5.5` `arm64` R4 (`$0.03`) |
| **`chacha20_poly1305`** | 0 / 6 | 0 / 6 | 0 | Sole remaining `0/6` task of the 14-task frontier (13/14 solved!) |

### Per-Model Strict Pass Comparison

| Model | `ev3` 3-task | `frontier3` | Delta | Spend | API Errors |
|---|---:|---:|---:|---:|---:|
| **`openai/gpt-6.2-sol`** | 0 / 6 | **2 / 6** | **+2** | `$1.77` | 0 |
| **`qwen/qwen4-max`** | 1 / 6 | **1 / 6** | 0 | `$2.35` | 2 (`chacha20_poly1305` R1) |
| **`anthropic/claude-haiku-5.5`** | 0 / 6 | **1 / 6** | **+1** | **`$0.19`** | 0 |

- **Zero harness/relay issues:** All 9 `arm64` cells ran end-to-end with zero relay drops; both Apple Silicon `MAP_JIT` passes (`poly1305_mac` `69/69`, `verifier_arm64_decode` `1426/1426` ×2) and the Linux x86-64 pass (`verifier_arm64_decode` `1426/1426`) matched all native vectors.
- **Only API straggler:** `qwen/qwen4-max` hit `540s` OpenRouter SSE timeouts on Round 1 of `chacha20_poly1305` (both ISAs), where the prompt plus 20 KB experience pack and a ~450-line AEAD response pushed generation past 9 minutes.

---

## 2. Ode Toolchain Behavior (Commits 149–152 Causal Validation)

1. **Commit 149 (`9ea9615c`) — Tightened prover budgets eliminated >6 min stragglers:**
   - Across all 79 rounds on the three hardest tasks in the benchmark, median tool latency was **`5.3s`** and maximum tool latency was **`306.5s`** (down from `1,360.3s` in `ev3` and `4,696.8s` in `v39`), with only 2 rounds exceeding `60s`.
   - Zero compiler hangs, zero AST bombs, and 100% Lean-vs-Rust (`odeverify` / `ode-verify2`) verdict agreement across all 79 rounds.
2. **Commit 150 (`06ee8d7f`) — `symSplit` on spec `/` and `%` directly restored `verifier_arm64_decode`:**
   - `verifier_arm64_decode` rebounded from **`1/6 -> 3/6`**, with all three models solving it — including **`qwen/qwen4-max` `arm64` R3** (`4 fns`, `359 insns`, `1,452 B`, `$0.22`), the exact cell whose R5 failure (`need same: v274 >= v202`) motivated Commit 150.
3. **Commits 151–152 (`5aca1762`, `efb2cf8e`) — Committing proven `need held` matches directly unlocked `poly1305_mac`:**
   - `openai/gpt-6.2-sol` (`arm64` R5) cracked **RFC 8439 Poly1305** for the first time by a fast model using the exact `fn field_low` + `fn field_high` contracted-helper architecture (`returns spec.add_mod_p_w(...)`) that previously failed in `ev3` R2 due to `2^K` `need held` backtracking at `bud = 1`.
4. **Remaining failure categories across the 75 non-passing rounds:** `arith_need_entail` (23), `compile_or_parse_error` (13), `reg_alloc_no_free_reg` (11), `arith_need_compare` (7), `spec_need_open` (7), `place_error` (5), `concrete_counterexample` (3), `api_error` (2), `other` (2), `unsupported_spec_or_hl` (1), `word_vector_rule` (1).

---

## 3. Ode Language Learnings from the cOders

- **Contracted modular-field helpers work cleanly once `need held` stops backtracking:** In `poly1305_mac__gpt-6.2-sol__arm64__ode.r5.ode` (`367` lines, `12` functions, `1,369` AArch64 instructions, `5,540 B`), `gpt-6.2-sol` factored `carry44`, `carry42`, `field_low`, `field_high`, `mul_pass`, `mul_high`, `block_octet`, `block_low`, `block_high`, `product_low`, `product_high`, and `poly1305_mac`. Every helper carried a tight `returns`/`requires` contract and `trace depends on nothing`, keeping the outer message loop tiny and proof-friendly.
- **Cheap small model (`claude-haiku-5.5`) solved `verifier_arm64_decode` for `$0.03`:** Using `13` contracted helper functions (`776` AArch64 instructions, `3,192 B`), Haiku passed both verifiers and `1426/1426` Apple Silicon native vectors on Round 4.
- **13 of 14 frontier tasks are now solved by fast `$0.10–$2.00/M` models:** Only full combined AEAD (`chacha20_poly1305`, combining ChaCha20 keystream + Poly1305 authenticator in one file) remains at `0/6` — where `gpt-6.2-sol` already reached R4–R5 `spec_need_open` / `reg_alloc_no_free_reg` and `qwen4-max` needs a concise experience pack (~4 KB instead of ~20 KB) so R1 generation stays well below `540s`.
