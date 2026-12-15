# Pre-Registration: `crucible26-ode2-huff-x25519-zfd-c647`

- **Run ID:** `crucible26-ode2-huff-x25519-zfd-c647`
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible26-ode2-huff-x25519-zfd-c647.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible25-ode2-huff-x25519-zfd-c646.json` (exact JSON counts: strict=`8/36`, verify2=`8/36`, native=`8/36`, rounds=`173`, cost=`$27.01`, wall=`1061.3s`)
- **Tasks:** `zstd_huffman_literals, x25519, zstd_frame_decode`
- **Models:** `openai/gpt-6.2-astra, openai/gpt-6.2-sol, anthropic/claude-haiku-5.5`
- **Targets:** `x86_64, arm64`
- **Experience:** dir=`paper/EXPERIMENTS/experience/v5-ode2`, mode=`both`
- **Parameters:** `max_rounds=5`, `max_tokens=32768`, `history_mode=latest`, `effort=medium`, `effort_by_model={"anthropic/claude-haiku-5.5": "low"}`, `hedge_after=0`, `workers=12`, `max_usd=45`

## Pinned Artifact Digests (BLAKE3-256 hex)
- `docs/QUICKSTART.md`: `e8c0326c01bd20b8...`
- `paper/EXPERIMENTS/run_suite.py`: `1f76b63094830d8d...`
- `paper/EXPERIMENTS/suites/crucible26-ode2-huff-x25519-zfd-c647.json`: `db8510f9eb33ed6a...`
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

## Pre-Registered Hypotheses (Crucible 26 vs. Crucible 25 `8/36`)

1. **Primary metric (`strict_pass`):** With Crucible 25 Steps 4–9 fixes (`ff18e65`: automatic `u8`/`u16`/`u32` bounds at `join invariant` that flipped Crucible 25's sole pass-to-fail `zstd_frame_decode` cell to `shown`, lowering-time `spec fn` arity check, named-return `ensures` diagnostic, accurate exact-`*` & C-ABI `&[T]` diagnostics, all 3 `other` classifiers), private comprehension `FrameRun` + `q.frq` preservation across `join` & `inline fn` call-contract diagnostics (`629cd89`), and Crucible 26 Steps 1–2 audit fixes (`4fd7b4d`), pure Ode 2.0 should sustain or exceed Crucible 25's record `8/36` strict passes (targeting >= 9–10/36, including our first `zstd_huffman_literals` strict pass and `7–8/8` Astra+Sol on `zstd_frame_decode`), reduce `other` (`3 -> 0`), and reduce `call_contract_args` (`4 -> <= 1`).
2. **Self-loaded experience (`exp_selfload` vs. `exp_prompt`):** Track matched-pair pass count, load compliance (18/18 in C25), and active wall-clock latency across all 18 paired cells.
3. **Dual-verifier & native parity:** Zero `odeverify` vs. `ode-verify2` disagreements and 100% real-silicon native pass agreement on Linux x86-64 and Apple Silicon AArch64.
4. **Hard stopping rule:** Single pre-registered run capped at `max_usd=45`, `max_rounds=5`, `workers=12`, zero hand-editing of model outputs, zero retries of failed proofs, strict dual-verifier + real-silicon native-test scoring. Reference controls (`--dry-run --no-ref-cache`) must pass 6/6 before any paid model call.
