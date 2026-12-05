# Pre-registration: `hl-experienced-warmup-v3` (Disjoint 4-Task Warmup for `gpt-6.2-sol` & `qwen4-max`)

- **Registered:** `2026-12-05 07:49 UTC` (before any paid OpenRouter API call for this suite).
- **Suite preset:** `paper/EXPERIMENTS/suites/hl-experienced-warmup-v3.json` (`SHA-256: 57878db79078c7832ae82eab5dbfd375d04a6bf5ffb72dd1994b984a5354de81`).
- **Purpose:** Phase-1 strictly disjoint warmup for the two new winners from `hl-default-v39-fast` (`openai/gpt-6.2-sol` and `qwen/qwen4-max`) so each model builds its own private self-distilled experience pack in `paper/EXPERIMENTS/experience/v3/` (paired with `anthropic/claude-haiku-5.5`'s existing pack from the same 4 warmup tasks in `experience/v2/`).
- **Models (2):** `openai/gpt-6.2-sol`, `qwen/qwen4-max`.
- **Warmup tasks (4 — strictly disjoint from all 14 held-out tasks in `hl-default-v39-fast` / `hl-experienced-v3-fast`):** `utf8_valid`, `der_valid`, `blake3_compress_4way`, `sha512`.
- **Targets (2):** `x86_64`, `arm64`.
- **Total cells:** `4 tasks x 2 models x 2 targets = 16 cells` (`max_rounds = 5`, `opt_rounds = 0`, `effort = "medium"`, `api_timeout = 540s`, `max_tokens = 65536`, `max_truncations = 2`, `hedge_after = 45s`).
- **Spend ceiling:** `$10.00` hard cap (`max_usd: 10.0`), expected `~$3.00–$4.50`.

## Pinned Artifacts & Verifier Binaries (post-Commit-148 SHA-256)
- `SYSTEM_PROMPT`: `cc56c06fdcd2b0adb724b5183068e60d42d676fdde1554405d3fe5f1e8251f93`
- `docs/QUICKSTART.md`: `074808040548d8a45c83337d1a7d8394d24e93108bad4bfbd6161579840e8571`
- `proof-core/.lake/build/bin/odeverify` (Commit 147): `dba6b47fb24dbfe4cf9b2828e2e2a7cefa7b824e07224815253a5b53d5c03785`
- `proof-core/verify2-rs/target/release/ode-verify2` (Commit 147): `dca9d30cdcf8044f468dbea8e7bef88458b3eafadd83e7d90d33493b3760a303`

## Reference Control & Pre-Run Checks
- `paper/EXPERIMENTS/test_run_suite.py`: `29/29` OK.
- `--dry-run` on `hl-experienced-warmup-v3`: all `8/8` reference controls passed (`odeverify` + `ode-verify2` `shown` + native pass).

## Analysis Plan
1. Verify `api_timeout = 540s` eliminates `qwen/qwen4-max` SSE timeouts while preserving zero-straggler post-Commit-147/148 tool latency.
2. Self-distill each model's passing warmup solutions and field notes into `paper/EXPERIMENTS/experience/v3/{gpt-6.2-sol,qwen4-max}.json` (alongside `claude-haiku-5.5.json` from `experience/v2/`), verified leakage-free against all 14 held-out tasks by `load_experience_packs`.
