# Pre-Registration: `hl-experienced-v4-chacha20-poly1305`

- **Date (UTC):** 2026-12-05
- **Toolchain commit:** `1d5cce168c973426959c852baf91406165473057` (post Commits 153–155)
- **Suite preset:** `paper/EXPERIMENTS/suites/hl-experienced-v4-chacha20-poly1305.json` (BLAKE3 prefix `4b7e8fcbb2fcdc83`)
- **Spend ceiling:** `$6.00` (`max_usd: 6.0`; expected `~$1.50–$2.50`)
- **Baseline comparison:** Exact `chacha20_poly1305` slice of `hl-experienced-v3-frontier3` (`8a11f7c1`), which scored **`0/6`** (`qwen4-max` hit R1 `540s` SSE timeouts on both ISAs; `gpt-6.2-sol` hit repeated `callB`-to-stack-`buf` and `spec_need_open` refusals; `claude-haiku-5.5` hit `reg_alloc_no_free_reg` / `arith_need_entail`).

## Hypothesis
Commits 153 and 155 remove two concrete blockers observed directly on `chacha20_poly1305` in `hl-experienced-v3-frontier3`:
1. **Concise `experience/v4/` packs** (`verified_examples: []`, retaining each model's distilled `field_notes` only) trim `qwen4-max.json` from `20.7 KB` to `6.6 KB` (`-68%`), `gpt-6.2-sol.json` from `18.0 KB` to `5.2 KB`, and `claude-haiku-5.5.json` from `22.2 KB` to `7.5 KB` — unblocking `qwen4-max` from R1 `540s` OpenRouter SSE timeouts while keeping zero leakage of any unseen test task.
2. **Commit 155 actionable `callB`-to-stack-`buf` diagnostic hint (`lang/ode_tool.py`)** directly explains the refusal `gpt-6.2-sol` hit four times when passing a local stack `buf` to a `bytes`-writing helper (`ensures dst = f(...)`), pointing straight to `u32` `bytes_of` outputs or scalar returns; **Commit 153 (`proof_cache.py`)** caches verified helper proofs across rounds.

We test whether these changes crack the 14th and final frontier task (`chacha20_poly1305`, raising strict passes above `0/6` on the exact unchanged task prompt and contract).

## Matrix & Protocol
- **Task (1):** `chacha20_poly1305` (exact unchanged `paper/EXPERIMENTS/tasks/chacha20_poly1305.json`)
- **Models (3):** `openai/gpt-6.2-sol`, `qwen/qwen4-max`, `anthropic/claude-haiku-5.5`
- **Targets (2):** `x86_64`, `arm64`
- **Cells:** `6` (`max_rounds = 5`, `opt_rounds = 0`, `api_timeout = 540`, `max_tokens = 65536` per model)
- **Strict pass gate:** `ode pack --c-abi --verifier both` (`odeverify` `shown` + independent Rust `ode-verify2` `shown`) + real-silicon native harness pass (`x86_64` on Linux x86-64, `arm64` on Apple Silicon via `MAP_JIT`). No retries, no cell dropping or adding after observing outcomes.

## Pinned Digests
- `proof-core/.lake/build/bin/odeverify`: `b0f579035b3b8523...`
- `proof-core/verify2-rs/target/release/ode-verify2`: `083ad4064033257a...`
- `docs/QUICKSTART.md`: `4018e02f6306b85c...`
- `paper/EXPERIMENTS/run_suite.py`: `f9266728ba3ae103...`
- `paper/EXPERIMENTS/suites/hl-experienced-v4-chacha20-poly1305.json`: `4b7e8fcbb2fcdc83...`
- `paper/EXPERIMENTS/experience/v4/gpt-6.2-sol.json`: `799543572feebe86...`
- `paper/EXPERIMENTS/experience/v4/qwen4-max.json`: `f9c2ada1639b1783...`
- `paper/EXPERIMENTS/experience/v4/claude-haiku-5.5.json`: `ec21f6549f5dc7ed...`
