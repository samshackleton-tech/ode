# Pre-Registration: `crucible19-ode2-huff-x25519-zfd-c299`

- **Run ID:** `crucible19-ode2-huff-x25519-zfd-c299`
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible19-ode2-huff-x25519-zfd-c299.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible18-huff-x25519-zfd-c286.json` (exact JSON counts: strict=`8/36`, verify2=`8/36`, native=`8/36`, rounds=`174`, cost=`$25.78`, wall=`1357.9s`)
- **Tasks:** `zstd_huffman_literals, x25519, zstd_frame_decode`
- **Models:** `openai/gpt-6.2-astra, openai/gpt-6.2-sol, anthropic/claude-haiku-5.5`
- **Targets:** `x86_64, arm64`
- **Experience:** dir=`paper/EXPERIMENTS/experience/v5-ode2`, mode=`both`
- **Parameters:** `max_rounds=5`, `max_tokens=32768`, `history_mode=latest`, `effort=medium`, `effort_by_model={}`, `hedge_after=0`, `workers=12`, `max_usd=45`

## Pinned Artifact Digests (BLAKE3-256 hex)
- `docs/QUICKSTART.md`: `4ee1abd0891684e0...`
- `paper/EXPERIMENTS/run_suite.py`: `c264e5f7b5485046...`
- `paper/EXPERIMENTS/suites/crucible19-ode2-huff-x25519-zfd-c299.json`: `6457a88cb3b074ff...`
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
- `paper/EXPERIMENTS/experience/v5-ode2/claude-haiku-5.5.json`: `1eb0ae2ba0aeb396...`
- `paper/EXPERIMENTS/experience/v5-ode2/gpt-6.2-astra.json`: `55656a65152dfc46...`
- `paper/EXPERIMENTS/experience/v5-ode2/gpt-6.2-sol.json`: `669b4d193ebf99ab...`
- `proof-core/.lake/build/bin/odeverify`: `73d1015ff7c6ebb8...`

## Pre-Flight Reference Control Verification (`--dry-run --no-ref-cache`)

All 6/6 `(task, target)` reference implementations verified with `ODE_PROOF_CACHE=0` in both Lean `odeverify` and Rust `ode-verify2`, with identical cross-ISA content-addressed contract IDs and native test passes on both Linux x86-64 and Apple Silicon (`MAP_JIT`):

| Task | Contract ID (x86-64 = arm64) | Fns | x86-64 (`odeverify`/`verify2`/native) | arm64 (`odeverify`/`verify2`/native) |
| :--- | :--- | :---: | :--- | :--- |
| `zstd_frame_decode` | `x2n7jqk6e45n5ftjauhqc7svo2erks3kkbqckddg2cojx6753u2a` | 19 | `shown` / `shown` / `NATIVE_PASS 50/50` | `shown` / `shown` / `NATIVE_PASS 50/50` |
| `x25519` | `o4n5hagpni5crat3xjqy4lnz5y3dkcafrxsvnwkjgth2bd7f2i6q` | 29 | `shown` / `shown` / `NATIVE_PASS 26/26` (3.02s) | `shown` / `shown` / `NATIVE_PASS 26/26` (3.02s) |
| `zstd_huffman_literals` | `lzierzml643b5wpyq3gupphgbi2ommitfpaumew2srjkexbui2qq` | 57 | `shown` / `shown` / `NATIVE_PASS 56/56` | `shown` / `shown` / `NATIVE_PASS 56/56` |

## Pre-Registered Hypotheses (Crucible 19 vs. Crucible 18 Baseline `8/36`)

1. **Primary metric (`strict_pass`):** Pure Ode 2.0 (typed capabilities, `struct` + `&out Struct` via strided `le_bytes`, native 1-instruction `*%`, combined `&out` + scalar return, pre-join `wrote`/range preservation, `frame(x86_64)` stack structs, `calling { preserves_all }`, and clean `=`/`:=`/`==` punctuation) improves strict pass rate above Crucible 18's `8/36` (`22.2%`), especially on `zstd_frame_decode` (native `*%` XXH64 removes the 64-step software multiply hurdle) and `x25519` (`struct Fe` + `&out Fe` replaces 4x per-limb recomputation).
2. **Hardest frontier (`zstd_huffman_literals`):** Tests whether Ode 2.0's cleaner syntax, slice `.len`, combined `&out` + scalar returns, and explicit `[trace u8; N]` buffers produce the first non-zero strict pass on `zstd_huffman_literals` (`0/12` in Crucibles 10–18).
3. **Diagnostic & language-surface exposure:** As the first live run on the new pure Ode 2.0 front end, Crucible 19 will reveal the real-world syntax, typechecking, lowering, and proof-composition friction points encountered by three independent frontier models (`gpt-6.2-astra`, `gpt-6.2-sol`, `claude-haiku-5.5`) across both `x86_64` and `arm64`, feeding Steps 4–10 of The Ode Crucible loop.
4. **Hard stopping rule:** Single run capped at `max_usd=45`, `max_rounds=5`, `workers=12`, zero hand-editing of model outputs, strict dual-verifier + native-test scoring (`odeverify`, `ode-verify2`, and real-silicon x86-64 + Apple Silicon native execution).

