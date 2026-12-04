# Pre-Registration: Cold-Room Suite `hl-experienced-warmup-v1`

Committed before any task API call begins.

## Frozen Configuration

- **Run ID:** `hl-experienced-warmup-v1`
- **UTC timestamp:** `2026-12-04T10:07:49Z`
- **Repository commit (HEAD before pre-registration):** `624a63bf249728fbc7b64c3ca89c934068c04fe9`
- **Tasks:** `utf8_valid`, `der_valid`, `blake3_compress_4way`, `sha512`
- **Models (3):** `openai/gpt-6.2-astra`, `anthropic/claude-haiku-5.5`, `moonshotai/kimi-k3.1-pro`
- **Targets (2):** `x86_64`, `arm64`
- **Experimental arms:** `ode` (`--opt-rounds 0` after first pass)
- **Total cells:** 24
- **Budget cap:** max `5` rounds per cell, no subprocess tool timeout (deterministic query cap `ODE_PROVE_MAX_ASKS`), `0s` wall-clock cap per cell (`0` = off), early stop after `2` consecutive `output_token_limit` replies, `48` concurrent local prover slots, provider sort `throughput`, temperature `0.2`, reasoning effort `medium`, max_tokens `32768`, cumulative suite cap `$20.00`.

## Frozen Input BLAKE3-256 Hashes

The table below lists the full 64-hex BLAKE3-256 hash of every frozen prompt input and verifier artifact.

| Artifact | BLAKE3-256 (64 hex) |
| --- | --- |
| `arm64/arm64.tab` | `f1daed0fb3ac5c3135fc41f341bbf76cc3bfb4cc71da7bd40db79a15035a2e0c` |
| `core/x86.tab` | `c74304e52ec1ebe80f57f25a6043384665b7424ce7930639845531da02c3e946` |
| `docs/QUICKSTART.md` | `92fc195cd720faa4d83e3f581a9c91ca6895b6773cb93c0eda5e373909bde335` |
| `paper/EXPERIMENTS/run_suite.py` | `bd290a77393c40aa4dbd7f708dc7f0a5fa5e20a7ed7de2741e5fa81828998b6b` |
| `paper/EXPERIMENTS/suites/hl-experienced-warmup-v1.json` | `9e288be04f8d9ea99ae4dc4bed8c8ea5fc825901522e8a88a0eb29cfe0689ec4` |
| `paper/EXPERIMENTS/tasks/blake3_compress_4way_native.c` | `0892dab2848f71b39da8ace7335c55c6f052c6940b35d9fce38a7e2e7cc26941` |
| `paper/EXPERIMENTS/tasks/blake3_compress_4way_spec.ode` | `53397aea78e4ad801aefa0b5f10710e897db3aa0bb6888fd84ebe5512aa25128` |
| `paper/EXPERIMENTS/tasks/der_valid_native.c` | `e3731241543b5c160e2436f5022f9eea887d2561765389d175f17da52fe0ce9b` |
| `paper/EXPERIMENTS/tasks/der_valid_spec.ode` | `9b712495e0104aa09f4e64b8c23ee5c366fa51bc5b7941b574e5abc002b20ce9` |
| `paper/EXPERIMENTS/tasks/sha512_native.c` | `03ccb63d9e9596201b6488c2bc59b5b9786628288caa94d919983d1c7f4c66b5` |
| `paper/EXPERIMENTS/tasks/sha512_spec.ode` | `bde5026913dee01dd7907106d248509b7d1b183dc3be09f207b4ed0e93f8c084` |
| `paper/EXPERIMENTS/tasks/utf8_valid_native.c` | `fbdaec3406fd4c3e989ce61162452f059352ac22b8ccbc3bb393308fc8e02ed3` |
| `paper/EXPERIMENTS/tasks/utf8_valid_spec.ode` | `2680bccdf2434a2439326cc18d825ac01a7463ef78585d5ce140c379d5ad082a` |
| `proof-core/.lake/build/bin/odeverify` | `730f55606ee729e75406bf189ab2977ece510ad8c407cabf3c67e874d854bb91` |
| `proof-core/verify2-rs/Cargo.lock` | `a5bc8d3914e471135f2789436f487b0056c88b18e73ba41891c3a55b99a17e8f` |
| `proof-core/verify2-rs/src/arith.rs` | `798387fabeaf49436f05ff4bc16770ecd1fa3f15f7400aa266d01ff34435c0de` |
| `proof-core/verify2-rs/src/calls.rs` | `dc290f86128f57de3bd2053f5ea6a555c7722f44bd056a0fc649c451a1f34d00` |
| `proof-core/verify2-rs/src/expr.rs` | `3381b5b205b199ad315eb7b7e8d87375a82ad40a3e4bb3af81d37982ec2815b4` |
| `proof-core/verify2-rs/src/main.rs` | `f46c8bd1671766b8a6caba7ce8fed12c4ee986a0538209ac84960c13fcdca7c3` |
| `proof-core/verify2-rs/src/parser.rs` | `6b5cf90948fd045fcc0eab7210700ad1178ca3329d71ed3647794698694e8446` |
| `proof-core/verify2-rs/src/state.rs` | `e420c8f35803555e424de5bb2d2855e87945bb83da97a2d45ecfefb923501039` |
| `proof-core/verify2-rs/src/step.rs` | `f2b7798af8736640c52aac58cca7c4bd514559463c39c2133b493c6fb4dd8e14` |
| `proof-core/verify2-rs/src/table.rs` | `ad9155b4495df3dc637e1dae9b45563e2f749f22b9c171acd4d5d8c5d260c2bb` |
| `proof-core/verify2-rs/src/verify.rs` | `0978ed43b0ec0b81692c11783fab9c12e5aad7962080b6109077ae5430596ad8` |
| `proof-core/verify2-rs/src/word.rs` | `03e67170ee106dae2c581b37d6a82e02935ebe9f028667bec5873c193786b857` |
| `proof-core/verify2-rs/target/release/ode-verify2` | `d47bc4ef18682d4de480be195eb1808bb19728089421b691c439c757d33a4960` |
| `std/bytes.ode` | `764ca47f8e33075a668194d106c89dbacfa350166cc1d1b0f16020e559fb1960` |
| `std/int.ode` | `880980bc60a819fa3d1940153c98f45d4a6af891ef1e26fae93221fa51c2f2ab` |
| `std/vec.ode` | `fe5e2cbf31f4e47cc7c4b70ad3ae8053f759721bbd38f68ce55b333afa237c22` |

## Expected Canonical Contract IDs

The table below lists each task's required 52-character base-32 contract identifier.

| Task | Entry function | Expected contract ID |
| --- | --- | --- |
| `utf8_valid` | `utf8_valid` | `ykps3cug73fjveiyq2i3t55756kxodpe5l6x4gexcdnvjmyhcrna` |
| `der_valid` | `der_valid` | `pyqksm2d6u3quuwvpwjwr4j4kgmgy7zlqjixoqobp2gr24sggfma` |
| `blake3_compress_4way` | `blake3_compress_4way` | arm64: `w3bjtxybspszjgk5m3ceajpxhu3gsmd6kwvnrvjw5sajxqblatsa`, x86_64: `b2bvxkznk5wxvtyzsqqgp56pduul7u5vkhqtow2fuwyt4a36rz6q` |
| `sha512` | `sha512_hash` | `kkbh2tbjil6zucsdb5h7i3lv2jeyi5i3obinmcu46urupgot2h7a` |

## Strict Pass Criteria

A cell counts as a **strict pass** if and only if, within the round limit and with no manual intervention:
1. `ode pack` produces an ELF64 object file and `.proof` file matching the task's exact expected contract ID.
2. `ode audit --expect-contract <ID>` returns `VERDICT: shown` with 100% executable coverage and 0 hooks.
3. Secondary automated checks recorded on every passing cell: independent Rust second verifier (`proof-core/verify2-rs` / `ode-verify2`) and real-silicon native execution against the task harness.
