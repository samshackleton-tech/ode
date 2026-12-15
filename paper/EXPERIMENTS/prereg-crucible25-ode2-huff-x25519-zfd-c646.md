# Pre-Registration: `crucible25-ode2-huff-x25519-zfd-c646`

- **Run ID:** `crucible25-ode2-huff-x25519-zfd-c646`
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible25-ode2-huff-x25519-zfd-c646.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible24-ode2-huff-x25519-zfd-c645.json` (exact JSON counts: strict=`5/36`, verify2=`5/36`, native=`5/36`, rounds=`173`, cost=`$25.76`, wall=`1220.8s`)
- **Tasks:** `zstd_huffman_literals, x25519, zstd_frame_decode`
- **Models:** `openai/gpt-6.2-astra, openai/gpt-6.2-sol, anthropic/claude-haiku-5.5`
- **Targets:** `x86_64, arm64`
- **Experience:** dir=`paper/EXPERIMENTS/experience/v5-ode2`, mode=`both`
- **Parameters:** `max_rounds=5`, `max_tokens=32768`, `history_mode=latest`, `effort=medium`, `effort_by_model={"anthropic/claude-haiku-5.5": "low"}`, `hedge_after=0`, `workers=12`, `max_usd=45`

## Pinned Artifact Digests (BLAKE3-256 hex)
- `docs/QUICKSTART.md`: `285b8d528e4b4eba...`
- `paper/EXPERIMENTS/run_suite.py`: `210da892c5789dc0...`
- `paper/EXPERIMENTS/suites/crucible25-ode2-huff-x25519-zfd-c646.json`: `d14ae8edafb08cb5...`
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

## Pre-Registered Hypotheses (Crucible 25 vs. Crucible 24 `5/36`)

1. **Primary metric (`strict_pass`):** With the 4 real compiler/prover bug fixes in `5e13778` (shared `tail_call_eligible` reserving `x30`/alignment on non-tail fallback, standalone void `inline fn` tail-call statement expansion, removal of the bogus x86-64 `.call` -> `rax` clobber override in `prove.py` that blocked Sol's complete x86-64 `x25519`, and `le_bytes(eb, [...])` byte-to-element prefix normalization that blocked Astra's Huffman `make_offsets`) plus Crucible 25 Steps 1–2 fixes (`87814d1`), pure Ode 2.0 should improve upon Crucible 24's `5/36` strict pass rate (targeting >= 6–8/36 across `zstd_frame_decode`, `x25519`, and `zstd_huffman_literals`), eliminate `kept_reg_refusal` (`1 -> 0`) and `other` (`1 -> 0`), and eliminate void-inline tail-call stalls (`4 -> 0`).
2. **Self-loaded experience (`exp_selfload` vs. `exp_prompt`):** Track matched-pair pass count, load compliance, and active wall-clock latency across all 18 paired cells.
3. **Dual-verifier & native parity:** Zero `odeverify` vs. `ode-verify2` disagreements and 100% real-silicon native pass agreement on Linux x86-64 and Apple Silicon AArch64.
4. **Hard stopping rule:** Single pre-registered run capped at `max_usd=45`, `max_rounds=5`, `workers=12`, zero hand-editing of model outputs, zero retries of failed proofs, strict dual-verifier + real-silicon native-test scoring. Reference controls (`--dry-run --no-ref-cache`) must pass 6/6 before any paid model call.
