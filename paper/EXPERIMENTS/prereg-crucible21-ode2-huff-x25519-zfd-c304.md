# Pre-Registration: `crucible21-ode2-huff-x25519-zfd-c304`

- **Run ID:** `crucible21-ode2-huff-x25519-zfd-c304`
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible21-ode2-huff-x25519-zfd-c304.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible20-ode2-huff-x25519-zfd-c302.json` (exact JSON counts: strict=`0/36`, verify2=`0/36`, native=`0/36`, rounds=`180`, cost=`$25.59`, wall=`1254.2s`)
- **Tasks:** `zstd_huffman_literals, x25519, zstd_frame_decode`
- **Models:** `openai/gpt-6.2-astra, openai/gpt-6.2-sol, anthropic/claude-haiku-5.5`
- **Targets:** `x86_64, arm64`
- **Experience:** dir=`paper/EXPERIMENTS/experience/v5-ode2`, mode=`both`
- **Parameters:** `max_rounds=5`, `max_tokens=32768`, `history_mode=latest`, `effort=medium`, `effort_by_model={"anthropic/claude-haiku-5.5": "low"}`, `hedge_after=0`, `workers=12`, `max_usd=45`

## Pinned Artifact Digests (BLAKE3-256 hex)
- `docs/QUICKSTART.md`: `4c961ebbbbc2bc84...`
- `paper/EXPERIMENTS/run_suite.py`: `bc48d505b83f05b7...`
- `paper/EXPERIMENTS/suites/crucible21-ode2-huff-x25519-zfd-c304.json`: `924168f744ffff1f...`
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
- `paper/EXPERIMENTS/experience/v5-ode2/claude-haiku-5.5.json`: `4d01548b0377707d...`
- `paper/EXPERIMENTS/experience/v5-ode2/gpt-6.2-astra.json`: `6e72c5f66d4a98e7...`
- `paper/EXPERIMENTS/experience/v5-ode2/gpt-6.2-sol.json`: `ca3b53bb78bd3583...`
- `proof-core/.lake/build/bin/odeverify`: `bc3540d529ada9a5...`

## Pre-Flight Reference Control Verification (`--dry-run --no-ref-cache`)

All 6/6 `(task, target)` reference controls passed `ode pack`, `ode audit`, `ode-verify2` (`ODE_PROOF_CACHE=0`), and native tests (`50/50`, `26/26`, `56/56`).

## Pre-Registered Hypotheses (Crucible 21 vs. Crucible 20 `0/36` & Crucible 18 `8/36`)

1. **Primary metric (`strict_pass`):** With Commit 303's `prove.py` leaf-preserving wrapper collapse (`walk_blocks` + `payload` now `shown`) and automatic heterogeneous `__ode2_elem_*` struct-field unwrapping (`length` with 5-field `Header` now `shown`), plus `callee_ret_specs`, boolean `ensures result == (A op B)`, value-position `Cmp`, stable scalar local capture in prefix comprehensions, and sharpened `experience/v5-ode2` guidance (exclusive `<0..B>` bounds, local `& MASK` limb unpacking, `<= 6`-arg x86-64 helpers), pure Ode 2.0 should break through to strong strict passes on `zstd_frame_decode` and `x25519` (targeting `>= 8/36` to match/beat Crucible 18) and advance `zstd_huffman_literals`.
2. **Funnel & efficiency:** Maintain zero Haiku R1 truncations (`0`) while converting Crucible 20's 96 prover rounds (`arith_need_compare`/`arith_need_entail`) into verified `shown` passes.
3. **Hard stopping rule:** Single run capped at `max_usd=45`, `max_rounds=5`, `workers=12`, zero hand-editing of model outputs, strict dual-verifier + real-silicon native-test scoring.

