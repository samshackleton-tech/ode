# Pre-Registration: `crucible16-huff-x25519-zfd-c273`

- **Run ID:** `crucible16-huff-x25519-zfd-c273`
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible16-huff-x25519-zfd-c273.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible15-huff-x25519-zfd-c268.json` (exact JSON counts: strict=`5/36`, verify2=`5/36`, native=`5/36`, rounds=`177`, cost=`$25.66`)
- **Tasks:** `zstd_huffman_literals, x25519, zstd_frame_decode`
- **Models:** `openai/gpt-6.2-astra, openai/gpt-6.2-sol, anthropic/claude-haiku-5.5`
- **Targets:** `x86_64, arm64`
- **Experience:** dir=`paper/EXPERIMENTS/experience/v3`, mode=`both`
- **Parameters:** `max_rounds=5`, `max_tokens=32768`, `history_mode=latest`, `effort=medium`, `effort_by_model={}`, `hedge_after=0`, `workers=12`, `max_usd=45`

## Pinned Artifact Digests (BLAKE3-256 hex)
- `docs/QUICKSTART.md`: `17b0f316af9f50f5...`
- `paper/EXPERIMENTS/run_suite.py`: `4328bf0b02ea5606...`
- `paper/EXPERIMENTS/suites/crucible16-huff-x25519-zfd-c273.json`: `ea674f4fc952238c...`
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
- `proof-core/.lake/build/bin/odeverify`: `95de6395df8e5d28...`

## Build-Host Linux Verifier Binaries (BLAKE3-256 base32)
- `proof-core/.lake/build/bin/odeverify`: `gojknuhaoxkv5vtasbxz72kt4y3gtynlvyrizhhyj62pksr2zbiq`
- `proof-core/.lake/build/bin/odeprove`: `x6vkcfibhq6dfkgdlgr5zs4o4w3gdf6tmzi3qfmrqvvlkj5pc3mq`
- `proof-core/verify2-rs/target/release/ode-verify2`: `2snziio36f27cpaiaoepcrs472i2npaw3re33rqc57n2zxfabovq`

## Reference Control Preflight (`--dry-run --no-ref-cache`, 6/6 PASS)
- `zstd_frame_decode` (`x86_64` and `arm64`): `odeverify` + `verify2` `shown` (`22` functions), `NATIVE_PASS 50/50`
- `x25519` (`x86_64` and `arm64`): `odeverify` + `verify2` `shown` (`40` functions), `NATIVE_PASS 26/26`
- `zstd_huffman_literals` (`x86_64` and `arm64`): `odeverify` + `verify2` `shown` (`57` functions), `NATIVE_PASS 56/56`

