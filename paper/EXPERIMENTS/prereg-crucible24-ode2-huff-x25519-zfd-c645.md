# Pre-Registration: `crucible24-ode2-huff-x25519-zfd-c645`

- **Run ID:** `crucible24-ode2-huff-x25519-zfd-c645`
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible24-ode2-huff-x25519-zfd-c645.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible23-ode2-huff-x25519-zfd-c642.json` (exact JSON counts: strict=`5/36`, verify2=`5/36`, native=`5/36`, rounds=`175`, cost=`$25.95`, wall=`1171.0s`)
- **Tasks:** `zstd_huffman_literals, x25519, zstd_frame_decode`
- **Models:** `openai/gpt-6.2-astra, openai/gpt-6.2-sol, anthropic/claude-haiku-5.5`
- **Targets:** `x86_64, arm64`
- **Experience:** dir=`paper/EXPERIMENTS/experience/v5-ode2`, mode=`both`
- **Parameters:** `max_rounds=5`, `max_tokens=32768`, `history_mode=latest`, `effort=medium`, `effort_by_model={"anthropic/claude-haiku-5.5": "low"}`, `hedge_after=0`, `workers=12`, `max_usd=45`

## Pinned Artifact Digests (BLAKE3-256 hex)
- `docs/QUICKSTART.md`: `819048b7715396ae...`
- `paper/EXPERIMENTS/run_suite.py`: `029921426e59b1a2...`
- `paper/EXPERIMENTS/suites/crucible24-ode2-huff-x25519-zfd-c645.json`: `e31754f9244251b5...`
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
- `proof-core/.lake/build/bin/odeverify`: `21675df3ff9bb73b...`
- `proof-core/verify2-rs/target/release/ode-verify2`: `37a9ca1008258eaf...`

## Pre-Registered Hypotheses (Crucible 24 vs. Crucible 23 `5/36`)

1. **Primary metric (`strict_pass`):** With Crucible 23 Steps 4–9 fixes (`e8d4580`: redundant `join invariant` before loop coalescing, local-buffer prefix RHS check, upward `decreases` join diagnostic, contextual `fn mix`, `requires`/`trace` diagnostics & Quickstart, strict Rust `t carry` parity), zero-M2 prover fixes (`73fe056`: `opened == 0` in-goal `t same` filter + 2-phase `t same` unlocking multi-field struct `ensures` like `smallmul`/`a24`, plus half-bounded `need compare` proof-only return split unlocking branchless `select` dispatch like `dictionary_size`/`did_bytes`/`dict_width`), and Crucible 24 Steps 1–2 audit fixes (`f4f38da`), pure Ode 2.0 should improve upon Crucible 23's `5/36` strict pass rate (targeting >= 6–8/36 across `zstd_frame_decode` and `x25519` on both ISAs) while reducing `compile_or_parse_error` (`ff3fc2ab`), `arith_need_compare` (`e7edec24`), and `arith_need_entail` (`75a3b70d`).
2. **Wall-clock speedup (`LPT` scheduling):** Rebalancing `_LPT_TASK_WEIGHT`/`_LPT_MODEL_WEIGHT` so slow `x25519` Sol/Astra cells launch in Wave 1 instead of queuing behind fast Haiku cells should reduce total suite wall clock below Crucible 23's `1,171.0s` (targeting ~`800–950s`).
3. **Self-loaded experience (`exp_selfload` vs. `exp_prompt`):** Track matched-pair pass count, load compliance, and active wall-clock latency across all 18 paired cells.
4. **Dual-verifier & native parity:** Zero `odeverify` vs. `ode-verify2` disagreements (including under strict `expr.rs` parity with `direct_rows` removed) and 100% real-silicon native pass agreement on Linux x86-64 and Apple Silicon AArch64.
5. **Hard stopping rule:** Single pre-registered run capped at `max_usd=45`, `max_rounds=5`, `workers=12`, zero hand-editing of model outputs, zero retries of failed proofs, strict dual-verifier + real-silicon native-test scoring. Reference controls (`--dry-run --no-ref-cache`) must pass 6/6 before any paid model call.
