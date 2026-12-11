# Pre-Registration: `crucible20-ode2-huff-x25519-zfd-c302`

- **Run ID:** `crucible20-ode2-huff-x25519-zfd-c302`
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible20-ode2-huff-x25519-zfd-c302.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible19-ode2-huff-x25519-zfd-c299.json` (exact JSON counts: strict=`0/36`, verify2=`0/36`, native=`0/36`, rounds=`180`, cost=`$25.28`, wall=`1135.8s`)
- **Tasks:** `zstd_huffman_literals, x25519, zstd_frame_decode`
- **Models:** `openai/gpt-6.2-astra, openai/gpt-6.2-sol, anthropic/claude-haiku-5.5`
- **Targets:** `x86_64, arm64`
- **Experience:** dir=`paper/EXPERIMENTS/experience/v5-ode2`, mode=`both`
- **Parameters:** `max_rounds=5`, `max_tokens=32768`, `history_mode=latest`, `effort=medium`, `effort_by_model={"anthropic/claude-haiku-5.5": "low"}`, `hedge_after=0`, `workers=12`, `max_usd=45`

## Pinned Artifact Digests (BLAKE3-256 hex)
- `docs/QUICKSTART.md`: `a45bd848568cfb98...`
- `paper/EXPERIMENTS/run_suite.py`: `0cca198c700b8675...`
- `paper/EXPERIMENTS/suites/crucible20-ode2-huff-x25519-zfd-c302.json`: `a3d1e4d855b7ba35...`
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
- `paper/EXPERIMENTS/experience/v5-ode2/claude-haiku-5.5.json`: `188eefa555b27cc7...`
- `paper/EXPERIMENTS/experience/v5-ode2/gpt-6.2-astra.json`: `df1274b1640e5d79...`
- `paper/EXPERIMENTS/experience/v5-ode2/gpt-6.2-sol.json`: `050c058a0e49468b...`
- `proof-core/.lake/build/bin/odeverify`: `bc3540d529ada9a5...`

## Pre-Flight Reference Control Verification (`--dry-run --no-ref-cache`)

All 6/6 `(task, target)` reference controls passed `ode pack`, `ode audit`, `ode-verify2` (`ODE_PROOF_CACHE=0`), and native tests (`50/50`, `26/26`, `56/56`) on Commit 301 (`a0f65ed`).

## Pre-Registered Hypotheses (Crucible 20 vs. Crucible 19 `0/36` & Crucible 18 `8/36`)

1. **Front-end wall collapse:** Eliminating the 10 Ode 2.0 front-end, diagnostic, and stale-hint bugs from Crucible 19 (Commit 301 `a0f65ed`) should sharply reduce early `compile_or_parse_error` (82), `unsupported_spec_or_hl` (38), and `trace_refusal` (16) rounds, moving candidates cleanly into proving.
2. **Primary metric (`strict_pass`):** With the front-end wall removed, pure Ode 2.0 should recover and exceed Crucible 18's `8/36` (`22.2%`) strict pass rate on `zstd_frame_decode` (native `*%` XXH64) and `x25519` (`struct Fe` + `&out Fe` + `inline fn` `&`/`&out` support), and test whether `zstd_huffman_literals` breaks above `0/12`.
3. **Haiku latency & truncation (`effort_by_model`):** Lowering `anthropic/claude-haiku-5.5` to `effort="low"` from R1 should eliminate the 6/12 R1 `output_token_limit` truncations (847s API time) observed in Crucible 19.
4. **Hard stopping rule:** Single run capped at `max_usd=45`, `max_rounds=5`, `workers=12`, zero hand-editing of model outputs, strict dual-verifier + real-silicon native-test scoring.

