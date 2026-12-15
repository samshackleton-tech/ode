# Pre-Registration: `crucible23-ode2-huff-x25519-zfd-c642`

- **Run ID:** `crucible23-ode2-huff-x25519-zfd-c642`
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible23-ode2-huff-x25519-zfd-c642.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible22-ode2-huff-x25519-zfd-c306.json` (exact JSON counts: strict=`1/36`, verify2=`1/36`, native=`1/36`, rounds=`179`, cost=`$28.36`, wall=`1167.6s`)
- **Tasks:** `zstd_huffman_literals, x25519, zstd_frame_decode`
- **Models:** `openai/gpt-6.2-astra, openai/gpt-6.2-sol, anthropic/claude-haiku-5.5`
- **Targets:** `x86_64, arm64`
- **Experience:** dir=`paper/EXPERIMENTS/experience/v5-ode2`, mode=`both`
- **Parameters:** `max_rounds=5`, `max_tokens=32768`, `history_mode=latest`, `effort=medium`, `effort_by_model={"anthropic/claude-haiku-5.5": "low"}`, `hedge_after=0`, `workers=12`, `max_usd=45`

## Pinned Artifact Digests (BLAKE3-256 hex)
- `docs/QUICKSTART.md`: `4bb205541b832db9...`
- `paper/EXPERIMENTS/run_suite.py`: `308be413734478cb...`
- `paper/EXPERIMENTS/suites/crucible23-ode2-huff-x25519-zfd-c642.json`: `63b5c4354830ee8c...`
- `std/xxh64.ode`: `119617f139769a7e...`
- `std/vec.ode`: `4132b2de7406eb14...`
- `std/bytes.ode`: `290feafbc40bf78d...`
- `std/int.ode`: `301fbc2ab68cd841...`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals_spec.ode`: `241f2576477a436e...`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals_native.c`: `ac4d19ea49736cfc...`
- `paper/EXPERIMENTS/tasks/x25519_spec.ode`: `cbd452079d0e9459...`
- `paper/EXPERIMENTS/tasks/x25519_native.c`: `150b19b888d6e457...`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_spec.ode`: `589607d385ea0651...`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_native.c`: `0bde7c3fac0d5fd9...`
- `paper/EXPERIMENTS/experience/v5-ode2/claude-haiku-5.5.json`: `fe1004542423ddaf...`
- `paper/EXPERIMENTS/experience/v5-ode2/gpt-6.2-astra.json`: `dc9eed9e169ebb99...`
- `paper/EXPERIMENTS/experience/v5-ode2/gpt-6.2-sol.json`: `32550faca250bfcb...`
- `proof-core/.lake/build/bin/odeverify`: `350c82b1d439ddcc...`
- `proof-core/verify2-rs/target/release/ode-verify2`: `b5dda47fe92d117b...`

## Pre-Registered Hypotheses (Crucible 23 vs. Crucible 22 `1/36`)

1. **Primary metric (`strict_pass`):** With Commit 307 (`7c26e7f`, landing `spec fn` scalar `let` inlining, x86-64 >32-bit mask direct-dst materialization, pure Ode 2.0 `invariant out[0..j]` and `need compare` diagnostics, `stack` line numbers, and `buf[i]` / void-fn hints) plus the Crucible 23 Steps 1–2 fixes (`09c2d76`, fixing `ode2_ocl.py` non-word call-argument bit widths and `verify2-rs/src/exec.rs` `i128` stack-budget safety), pure Ode 2.0 should sustain or improve upon Crucible 22's `1/36` strict pass rate on `zstd_frame_decode`, reduce `reg_alloc_no_free_reg` and `place_error` failures on `x25519`, and give an exact paired measurement of the residual `arith_need_compare` / `arith_need_entail` frontier across all three tasks.
2. **Self-loaded experience (`exp_selfload` vs. `exp_prompt`):** Track matched-pair pass count, load compliance, and wall-clock latency across all 18 paired cells.
3. **Dual-verifier & native parity:** Zero `odeverify` vs. `ode-verify2` disagreements and 100% real-silicon native pass agreement on Linux x86-64 and Apple Silicon AArch64.
4. **Hard stopping rule:** Single pre-registered run capped at `max_usd=45`, `max_rounds=5`, `workers=12`, zero hand-editing of model outputs, zero retries of failed proofs, strict dual-verifier + real-silicon native-test scoring. Reference controls (`--dry-run --no-ref-cache`) must pass 6/6 before any paid model call.
