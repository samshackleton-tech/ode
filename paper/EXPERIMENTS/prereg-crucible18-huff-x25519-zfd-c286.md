# Pre-Registration: `crucible18-huff-x25519-zfd-c286`

- **Run ID:** `crucible18-huff-x25519-zfd-c286`
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible18-huff-x25519-zfd-c286.json`
- **Code Commit:** `c4471649907a532c73dce69b177491b516d535db` (Commits 280–286; `Core.lean` 7,779 lines, +56 lines vs C17 `f5ae0ac` across 4 regularized composition rules + audit fixes, `lang/ode_hl.py` -45 net lines from deleting loop `writes` injection)
- **Baseline:** `paper/EXPERIMENTS/results-crucible17-huff-x25519-zfd-c278.json` (exact JSON counts: strict=`7/36` [`x25519` 4/12, `zstd_frame_decode` 3/12, `zstd_huffman_literals` 0/12], verify2=`7/36`, native=`7/36`, rounds=`170`, cost=`$24.61`)
- **Tasks:** `zstd_huffman_literals, x25519, zstd_frame_decode`
- **Models:** `openai/gpt-6.2-astra, openai/gpt-6.2-sol, anthropic/claude-haiku-5.5`
- **Targets:** `x86_64, arm64`
- **Experience:** dir=`paper/EXPERIMENTS/experience/v3`, mode=`both`
- **Parameters:** `max_rounds=5`, `max_tokens=32768`, `history_mode=latest`, `effort=medium`, `effort_by_model={}`, `hedge_after=0`, `workers=12`, `max_usd=45`

## Changes Under Test (vs Crucible 17 `f5ae0ac`)
1. **Commit 280 (`5033cd1`):** Closed Crucible 17 postmortem findings (`ode_hl` compile-time diagnostic on non-constant `while` upper bounds, `ode_tool` / `run_suite` error guidance and classifier coverage, `QUICKSTART.md` updates).
2. **Commit 282 (`1d03ce7`, Proposal Item 3):** Syntactic-first + `constOf`-fallback `wroteAtWith` in `Core.lean` and `verify2-rs`, resolving `ensures` / `writes` byte lookups whose offset is a constant modulo linear facts.
3. **Commit 283 (`9f56097`, Proposal Item 4):** Single canonical `DEEP`-fueled forwarding byte-list resolver (`isEachDef` + `resolveEachCall`, deleting `rangeFor` and `isEachCall`) in `Core.lean`, `ProveMain.lean`, and `verify2-rs`, allowing forwarding helper `def`s in `writes` and `ensures` without manual inlining.
4. **Commit 284 (`d9af8c1`, Proposal Item 1):** Symmetric `sameUse` (`bestSamePair` with Lean/Rust parity and `!seenF.contains m.f` bounce filter) plus newest-first `held_ks` in `proof-core/prove.py` matching LIFO `s.spec`. On frozen C17 replay, flipped Sol `zstd_huffman_literals` R5 `make_ranks` and `make_symbols` from FAIL to `shown` under both verifiers.
5. **Commit 285 (`14afea3`, Proposal Item 2 Option 3):** Flag-free framed output preservation across loops and joins without a `writes` clause (`Sym.general`, `arriveCommon`, `joinFirst`, mirrored 1-to-1 in `verify2-rs`), deleting synthetic loop `writes` injection (`lang/ode_hl.py` -45 net lines) while preserving soundness via `SoundLoop.lean` (`test_sound.py` 11/11 theorems).
6. **Commit 286 (`c447164`, Pre-Crucible 18 Step 1-2 Audit Fixes):** Fixed `symEnsure` / `retEnsures` / `verify.rs` output-buffer dispatch (`rg.w == w && rg.f == f'`) so a completed loop range on one output buffer does not block explicit byte stores on another output sharing the same leaf `each` `def`; added `Place.carriesOutput` and lexicographic `pairKey`/`pairBetter`; updated `docs/QUICKSTART.md` (3,484 words) and `paper/quickstart.typ` to reflect native read-only loop preservation.

## Pre-Registered Hypotheses
- **H1 (strict passes & zero regressions):** Strict dual-verified + native passes exceed Crucible 17 (`>= 9/36`, up from `7/36`), with `<= 1` `PASS -> FAIL` regression among the 7 C17 passing cells.
- **H2 (`zstd_huffman_literals` breakthrough):** At least `2/12` `zstd_huffman_literals` cells reach strict dual-verified + native `PASS` (up from `0/12` in C17), driven by symmetric `sameUse` + framed output preservation across read-only helper loops.
- **H3 (verifier parity & transport integrity):** Verifier divergences (`odeverify` vs `ode-verify2`) remain `0`, `arm64` native transport errors remain `0`, and `other` failure rounds remain `<= 2`.

## Pinned Artifact Digests (BLAKE3-256 hex)
- `docs/QUICKSTART.md`: `53f796805a4a424e...`
- `paper/EXPERIMENTS/run_suite.py`: `181eb83794fa89b3...`
- `paper/EXPERIMENTS/suites/crucible18-huff-x25519-zfd-c286.json`: `efa9b871f4316050...`
- `std/chacha20.ode`: `d7318774a9ce5bdc...`
- `std/poly1305.ode`: `77b71bf37fe8cb86...`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals_spec.ode`: `9524db926e2e3560...`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals_native.c`: `c23a2055aae57baa...`
- `paper/EXPERIMENTS/tasks/x25519_spec.ode`: `68a3d5d41c149aa6...`
- `paper/EXPERIMENTS/tasks/x25519_native.c`: `7ab97be5489db952...`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_spec.ode`: `3c1f466efbe99cf8...`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_native.c`: `1089d6bbd3af710f...`
- `paper/EXPERIMENTS/experience/v3/claude-haiku-5.5.json`: `60d1bb2612b4c916...`
- `paper/EXPERIMENTS/experience/v3/gpt-6.2-astra.json`: `3b06089988cb2e02...`
- `paper/EXPERIMENTS/experience/v3/gpt-6.2-sol.json`: `5acaf97c4b44e5ec...`
- `paper/EXPERIMENTS/experience/v3/qwen4-max.json`: `a23abef68bfb3be5...`
- `proof-core/.lake/build/bin/odeverify` (Linux build host): `62dbbd24416ab2f5...`

## Build-Host Linux Verifier Binaries (BLAKE3-256 base32)
- `proof-core/.lake/build/bin/odeverify`: `mln32jcbnkzpla2yffap5i4ykc6qqikdprvwgdqx7xc6lj53a7aa`
- `proof-core/.lake/build/bin/odeprove`: `o4xl3kgsip72tisepeqzil5hh5kqx5rv5j5e7fuembci6vh4tc6a`
- `proof-core/verify2-rs/target/release/ode-verify2`: `2yqjzyf7txs5wv7i4xo3iasbctb6756kedctifzyp5hyd2g32otq`

## Reference Control Preflight (`--dry-run --no-ref-cache`, `ODE_PROOF_CACHE=0`, 6/6 PASS)
- `zstd_frame_decode` (`x86_64` and `arm64`): `odeverify` + `verify2` `shown` (`22` functions), `NATIVE_PASS 50/50`
- `x25519` (`x86_64` and `arm64`): `odeverify` + `verify2` `shown` (`40` functions), `NATIVE_PASS 26/26`
- `zstd_huffman_literals` (`x86_64` and `arm64`): `odeverify` + `verify2` `shown` (`57` functions), `NATIVE_PASS 56/56`
