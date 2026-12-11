# Pre-Registration: `pilot-c311-ode2-struct-chain`

- **Date (UTC):** 2026-12-11
- **Base commit:** `f892943` (Commit 310 + Commit 311 `for` non-linear upper-bound diagnostic)
- **Kind:** Targeted 12-cell validation pilot (measuring live pass-rate lift from Commits 307–311: Crucible 22 postmortem fixes + strided `FrameRun` `&Struct` chaining + `openCallWith` `reach` propagation + `SPEC_FUEL = 64` Lean/Rust parity + `elem_wraps` unwrapping).
- **Matrix (12 cells):**
  - **Tasks (3):** `x25519`, `zstd_frame_decode`, `zstd_huffman_literals` (pure Ode 2.0)
  - **Models (2):** `openai/gpt-6.2-astra`, `openai/gpt-6.2-sol`
  - **Targets (2):** `arm64`, `x86_64`
  - **Arms (1):** `exp_selfload` (`paper/EXPERIMENTS/experience/v5-ode2/`)
  - **Max rounds:** 5
- **Strict pass gate:** `ode pack --c-abi` + `ode audit --expect-contract` (`odeverify` Lean 4) + `ode-verify2` (Rust) + native C harness (`x86_64` on Linux, `arm64` via Apple Silicon relay).
- **Budget:** Estimated `~$13`–`$15` from Standing Experiment Budget (`$489.50` remaining). Zero fresh-context postmortem spend (`$98.15 / $100.00` cap preserved).
- **Pre-registered hypotheses:**
  1. Strict passes increase from `1/12` on the matched Crucible 22 `(astra, sol) x 3 tasks x 2 targets x exp_selfload` slice (`zstd_frame_decode__gpt-6.2-astra__arm64__exp_selfload` was the sole pass in C22).
  2. `x25519` `decode` and Montgomery ladder `&Struct` pipelines no longer stall on `arith_need_compare` / `c 0` held facts.
  3. Zero `other` failures, zero truncations, 100% Lean-vs-Rust agreement.
