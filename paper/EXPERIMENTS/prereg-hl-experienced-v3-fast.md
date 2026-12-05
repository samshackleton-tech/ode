# Pre-registration: `hl-experienced-v3-fast` (Paired Experienced 3-Model Fast Benchmark)

- **Registered:** `2026-12-05 08:26 UTC` (before any paid OpenRouter API call for this suite).
- **Suite preset:** `paper/EXPERIMENTS/suites/hl-experienced-v3-fast.json` (`SHA-256: f2ff20d672ff2feb855546700a826f2f928be81644e4f03b2aee4647bb066146`).
- **Arm:** Experienced (private per-model self-distilled experience packs in `paper/EXPERIMENTS/experience/v3/` from strictly disjoint 4-task warmups: `utf8_valid`, `der_valid`, `blake3_compress_4way`, `sha512`).
- **Paired Fresh Baseline:** `hl-default-v39-fast` (`8af6dbcc`) on the identical 3 models x 14 tasks x 2 targets = 84 cells (**43/84 Fresh passes**: `gpt-6.2-sol` 19/28, `qwen4-max` 19/28, `claude-haiku-5.5` 5/28; `$12.36` total for those 3 models).
- **Models (3):** `openai/gpt-6.2-sol`, `qwen/qwen4-max`, `anthropic/claude-haiku-5.5`.
- **Tasks (14 held-out frontier tasks incl. `siphash24`):**
  `aes_sbox16`, `aes128_encrypt`, `aes128_ctr64`, `aes128_gcm`, `poly1305_mac`, `chacha20_poly1305`, `siphash24`, `ct_base32_decode`, `ct_base64_decode`, `sha256_4way`, `ebpf`, `verifier_x86_decode`, `verifier_arm64_decode`, `verifier_farkas_arena`.
- **Targets (2):** `x86_64`, `arm64`.
- **Total cells:** `14 tasks x 3 models x 2 targets = 84 cells` (LPT-ordered, `max_rounds = 5`, `opt_rounds = 0`, `effort = "medium"`, `api_timeout = 540s`, `max_tokens = 65536`, `max_truncations = 2`, `hedge_after = 45s`).
- **Spend ceiling:** `$22.00` hard cap (`max_usd: 22.0`), expected `~$12–$15`.

## Pinned Artifacts, Experience Packs & Verifier Binaries (SHA-256)
- `SYSTEM_PROMPT`: `cc56c06fdcd2b0adb724b5183068e60d42d676fdde1554405d3fe5f1e8251f93`
- `docs/QUICKSTART.md`: `074808040548d8a45c83337d1a7d8394d24e93108bad4bfbd6161579840e8571`
- `paper/EXPERIMENTS/experience/v3/gpt-6.2-sol.json`: `d30e30de5dde6b87b55180c84b2c76b1eb56f843f4a45fed8d25b9541d5a4e06` (`17,630` prompt chars; leakage-checked)
- `paper/EXPERIMENTS/experience/v3/qwen4-max.json`: `d6c479ff17032e5a0619da3a3f5dab7cde5ff7def38ad572fb33d430447ed068` (`20,225` prompt chars; leakage-checked)
- `paper/EXPERIMENTS/experience/v3/claude-haiku-5.5.json`: `e4d46640331b2d981c222599fbe3e669cb99444460ead9fb134d35b12469213e` (`21,723` prompt chars; leakage-checked)
- `proof-core/.lake/build/bin/odeverify` (Commit 147): `dba6b47fb24dbfe4cf9b2828e2e2a7cefa7b824e07224815253a5b53d5c03785`
- `proof-core/verify2-rs/target/release/ode-verify2` (Commit 147): `dca9d30cdcf8044f468dbea8e7bef88458b3eafadd83e7d90d33493b3760a303`

## Analysis Plan (fixed before seeing outcomes)
1. **Meta:** Measure total wall-clock time, max tool round time (validating Commit 147 confluent XOR + Commit 148 8192-stmt inline/unroll cap eliminated the 4,696s & 2,442s stragglers), `qwen4-max` SSE timeout rate at `api_timeout = 540s`, spend, and ARM64 relay stability.
2. **Ode toolchain behavior:** Measure prover latency distribution, dual-verifier (`odeverify` + `ode-verify2`) agreement, and remaining failure categories across all 84 cells.
3. **Ode language & cOders learnings:** Compare Experienced (`hl-experienced-v3-fast`) vs Fresh (`hl-default-v39-fast` 3-model slice: `43/84`) per model, per task (including `siphash24`, `aes128_gcm`, `poly1305_mac`, `chacha20_poly1305`), and Round-1 pass rate.
