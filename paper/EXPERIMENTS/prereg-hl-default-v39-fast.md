# Pre-registration: `hl-default-v39-fast` (5-model fast panel + new `siphash24` challenge)

- **Registered:** `2026-12-05 06:07 UTC` (before any paid OpenRouter API call for this suite).
- **Suite preset:** `paper/EXPERIMENTS/suites/hl-default-v39-fast.json` (`SHA-256: f1cc50b4690882b78e5143677ddc9867d2ea45cbc0cb1a1796eef26c08fb1a6e`).
- **Arm:** Fresh (`cold-room` — `docs/QUICKSTART.md` only, zero prior experience pack).
- **Models (5-model `DEFAULT_FAST_MODELS` panel):**
  1. `openai/gpt-6.2-sol` (`$2/$10` per M tokens; new candidate)
  2. `x-ai/grok-4.7` (`$2/$6` per M tokens; new candidate)
  3. `qwen/qwen4-max` (`$1.42/$4.27` per M tokens; new candidate)
  4. `anthropic/claude-haiku-5.5` (`$0.10/$0.50` per M tokens; mainstay baseline)
  5. `moonshotai/kimi-k3.1-pro` (`$0.25/$8.80` per M tokens; mainstay baseline)
- **Tasks (14 held-out frontier tasks = 13 `v38` tasks + brand-new constant-time `siphash24`):**
  `aes_sbox16`, `aes128_encrypt`, `aes128_ctr64`, `aes128_gcm`, `poly1305_mac`, `chacha20_poly1305`, `siphash24`, `ct_base32_decode`, `ct_base64_decode`, `sha256_4way`, `ebpf`, `verifier_x86_decode`, `verifier_arm64_decode`, `verifier_farkas_arena`.
- **Targets (2):** `x86_64`, `arm64`.
- **Total cells:** `14 tasks x 5 models x 2 targets = 140 cells` (LPT-ordered, `max_rounds = 5`, `opt_rounds = 0`, `effort = "medium"`, `max_tokens = 65536` per model, `max_truncations = 2`, `hedge_after = 45s`).
- **Spend ceiling:** `$35.00` hard cap (`max_usd: 35.0`), expected `~$20–$26`.

## Pinned Artifacts & Verifier Binaries (pre-run SHA-256)
- `SYSTEM_PROMPT`: `cc56c06fdcd2b0adb724b5183068e60d42d676fdde1554405d3fe5f1e8251f93`
- `docs/QUICKSTART.md`: `074808040548d8a45c83337d1a7d8394d24e93108bad4bfbd6161579840e8571`
- `paper/EXPERIMENTS/tasks/siphash24_spec.ode`: `cd7fc3e37abf899e1f41d12b75859d9572b2af0373464cb74908f3d75d184a10` (BLAKE3 spec ID: `k45xhq2tdj4zxkynyiarsuza2awvor2ugaw743uajiuyqwbkszzq`)
- `paper/EXPERIMENTS/tasks/siphash24_reference.ode`: `97e1d42be3aa629b6da9575331f535e84f8088c658b2f68df7119c73dfce0450` (contract ID: `xrswjesm6xvo5z3wkwmqhi6pkafoiqgz4bjl2njebvi6i6glhzuq`)
- `paper/EXPERIMENTS/tasks/siphash24_native.c`: `a49ea0c41b2a7f0a85d7bca0289a7b2d9e0ca16d66e69a4396d7e7b6ea45a321`
- `proof-core/.lake/build/bin/odeverify` (Linux x86-64, Commit 146): `72e4b6ebdb02717f757f3d3cf2d6e67cc38aaefb6ef04618a73b70302979492a`
- `proof-core/verify2-rs/target/release/ode-verify2` (Linux x86-64, Commit 146): `30ac76000ca97e0e9c27e839eb7a43b59426719107c3df56ba6af5da241d3c68`

## Reference Control & Pre-Run Checks
- All `28/28` reference controls (`14 tasks x 2 targets`) passed `--dry-run` with dual verification (`odeverify` + `ode-verify2` `shown`) and native execution (`NATIVE_PASS 147/147` on both x86-64 and Apple Silicon for `siphash24`).
- `paper/EXPERIMENTS/test_run_suite.py`: `29/29` OK.

## Analysis Plan (fixed before seeing outcomes)
1. Measure per-model pass rate (`shown` by BOTH `odeverify` and `ode-verify2` + native test pass), Round-1 pass rate, median/mean API round latency, cost per cell, and cost per pass across all 5 models on the identical 14-task x 2-ISA matrix.
2. Evaluate brand-new `siphash24` across all 5 models and both ISAs (verifying whether 64-bit ARX rotates, fixed 16-byte key run, and constant-time tail padding discriminate models cleanly).
3. Compare `haiku-5.5` and `kimi-k3.1-pro` on the 13 shared `v38` tasks to measure post-Commit-145/146 toolchain impact (especially flat-XOR normalization and bounded secondary `_check_extra` latency).
4. Zero retries of failed proofs, zero case additions/removals after inspecting results; publish full JSON + Markdown results regardless of outcome.
