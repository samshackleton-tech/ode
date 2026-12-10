# Pre-Registration: `crucible17-huff-x25519-zfd-c278`

- **Run ID:** `crucible17-huff-x25519-zfd-c278`
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible17-huff-x25519-zfd-c278.json`
- **Code Commit:** `f5ae0ac97c99b70314082557b22fb5cd997be57d` (Commits 275–278; zero verifier changes vs Crucible 16: `Core.lean +0`, `Sound*.lean +0`, `verify2-rs +0`)
- **Baseline:** `paper/EXPERIMENTS/results-crucible16-huff-x25519-zfd-c273.json` (exact JSON counts: strict=`7/36`, verify2=`7/36`, native=`7/36`, rounds=`172`, cost=`$23.53`, wall=`15.6m`)
- **Tasks:** `zstd_huffman_literals, x25519, zstd_frame_decode`
- **Models:** `openai/gpt-6.2-astra, openai/gpt-6.2-sol, anthropic/claude-haiku-5.5`
- **Targets:** `x86_64, arm64`
- **Experience:** dir=`paper/EXPERIMENTS/experience/v3`, mode=`both`
- **Parameters:** `max_rounds=5`, `max_tokens=32768`, `history_mode=latest`, `effort=medium`, `effort_by_model={}`, `hedge_after=0`, `workers=12`, `max_usd=45`

## Changes Under Test (vs Crucible 16 `2bf5f3b`)
1. **Commit 275 (`0e87c64`):** Deleted the misleading `== 0`/`== 1` `"input is always valid"` loop-entry hint; added `writes` to back-edge headings and named later loops omitting `writes` on `ensures-return`; fixed symbolic vector-offset, multiple-of-8 callee extent, and spec `*` hints; fixed `merged_fns` dropping `ret_ty` on multi-module `use` files; listed available functions on missing entry in `ode_audit.py`; added `buf x[N]` and `.u32`/`.u64` in `maintains` hints; eliminated both C16 `other` clusters (`call_write_contract`, `word_vector_rule`); exempted optional `LOAD` turns in `SYSTEM_PROMPT` to resolve the C16 contradiction that drove `14/18` `exp_selfload` zero-load cells.
2. **Commit 277 (`fea40b6`):** Added exact failing-obligation phase and clause reporting in Alice's `odeprove --locate` (`ProveMain.lean` only; zero verifier changes), naming exact loop entry vs back-edge, join entry vs merge, `check`, `ensures-return`, and `returns` sites together with the exact failing `maintains`, `writes`, or `decreases` clause and constant vs symbolic byte offset.
3. **Commit 278 (`f5ae0ac`):** Closed Step 1-2 fresh-context audit findings over `2bf5f3b..fea40b6` (`join` `inst_line` lookup so `join` at line N followed by an instruction at line N+1 resolves to line N; run-aware loop ordering in `ensures-return` missing-`writes` hints; `contPhase` single source of truth; `dict(fn_rec, ...)` in `merged_fns`).

## Pre-Registered Hypotheses
- **H1 (strict passes & zero regressions):** Strict dual-verified + native passes meet or exceed Crucible 16 (`>= 7/36`), with `<= 1` `PASS -> FAIL` regression across the 7 C16 passing cells and improved repair convergence on `zstd_frame_decode` and `zstd_huffman_literals`.
- **H2 (`exp_selfload` `LOAD` recovery):** Exempting `LOAD` turns in `SYSTEM_PROMPT` reduces `exp_selfload` zero-load cells from `14/18` in C16 to `<= 8/18` in C17.
- **H3 (classifier coverage & parity):** `other` failure rounds remain `<= 2`, verifier divergences (`odeverify` vs `ode-verify2`) remain `0`, and `arm64` native transport errors remain `0`.

## Pinned Artifact Digests (BLAKE3-256 hex)
- `docs/QUICKSTART.md`: `ebdd08862847e37f...`
- `paper/EXPERIMENTS/run_suite.py`: `e289c76d0ce120d4...`
- `paper/EXPERIMENTS/suites/crucible17-huff-x25519-zfd-c278.json`: `aa4a4f92719b5fef...`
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
- `proof-core/.lake/build/bin/odeverify`: `3392a6d0e075d55e...`

## Build-Host Linux Verifier Binaries (BLAKE3-256 base32)
- `proof-core/.lake/build/bin/odeverify`: `gojknuhaoxkv5vtasbxz72kt4y3gtynlvyrizhhyj62pksr2zbiq`
- `proof-core/.lake/build/bin/odeprove`: `4ojgktbcqysbmjmsfcmhe55ywjlpd2mibss6kra4l3iwg4e5o6sa`
- `proof-core/verify2-rs/target/release/ode-verify2`: `2snziio36f27cpaiaoepcrs472i2npaw3re33rqc57n2zxfabovq`

## Reference Control Preflight (`--dry-run --no-ref-cache`, 6/6 PASS)
- `zstd_frame_decode` (`x86_64` and `arm64`): `odeverify` + `verify2` `shown` (`22` functions), `NATIVE_PASS 50/50`
- `x25519` (`x86_64` and `arm64`): `odeverify` + `verify2` `shown` (`40` functions), `NATIVE_PASS 26/26`
- `zstd_huffman_literals` (`x86_64` and `arm64`): `odeverify` + `verify2` `shown` (`57` functions), `NATIVE_PASS 56/56`
