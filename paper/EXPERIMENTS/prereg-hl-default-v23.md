# Pre-Registration: Cold-Room Suite `hl-default-v23`

Committed before any task API call begins.

## Frozen Configuration

- **Run ID:** `hl-default-v23`
- **UTC timestamp:** `2026-12-01T13:24:53Z`
- **Repository commit (HEAD before pre-registration):** `1eef4706aa15e337d63bbbca3f7dad07ec47b47f`
- **Tasks:** `ct_base64_decode`, `der_valid`, `ipv4_valid`, `ebpf`, `sha256_4way`, `blake3_compress_4way`, `verifier_farkas_arena`, `verifier_arm64_decode`
- **Models (3):** `moonshotai/kimi-k3.1-pro`, `meta/muse-spark-open`, `anthropic/claude-haiku-5.5`
- **Targets (2):** `x86_64`, `arm64`
- **Experimental arms:** `ode` (`--opt-rounds 0` after first pass)
- **Total cells:** 48
- **Budget cap:** max `7` rounds per cell, no subprocess tool timeout (deterministic query cap `ODE_PROVE_MAX_ASKS`), `0s` wall-clock cap per cell (`0` = off), early stop after `2` consecutive `output_token_limit` replies, `48` concurrent local prover slots, provider sort `throughput`, temperature `0.2`, reasoning effort `medium`, max_tokens `32768`, cumulative suite cap `$15.00`.

## Frozen Input BLAKE3-256 Hashes

The table below lists the full 64-hex BLAKE3-256 hash of every frozen prompt input and verifier artifact.

| Artifact | BLAKE3-256 (64 hex) |
| --- | --- |
| `arm64/arm64.tab` | `5fdf39d20c3224801e4b756a691bf697dd09699aa1010c54e3c2497ec44d7e6f` |
| `core/x86.tab` | `bfe285ce8825992e5a2fd7eb8e9786436f00f89c6cbab99cbb3257db6f81d322` |
| `docs/QUICKSTART.md` | `d7848bb154f545a3ebabf0c304175e0b30990e7265b9650335a9fd03082fc31b` |
| `paper/EXPERIMENTS/run_suite.py` | `1a9d818c4c0f06d540ec3006333d4666f6caa74a26add0ac737019efe27e8639` |
| `paper/EXPERIMENTS/suites/hl-default-v23.json` | `9e6d6620bffd9d4f263430f1e2d4c69e74f3f3b5d291ce3e20814833d64e81cc` |
| `paper/EXPERIMENTS/tasks/blake3_compress_4way_native.c` | `0892dab2848f71b39da8ace7335c55c6f052c6940b35d9fce38a7e2e7cc26941` |
| `paper/EXPERIMENTS/tasks/blake3_compress_4way_spec.ode` | `53397aea78e4ad801aefa0b5f10710e897db3aa0bb6888fd84ebe5512aa25128` |
| `paper/EXPERIMENTS/tasks/ct_base64_decode_native.c` | `2c89e10b7665f3b2088e4891664d39d81ed871ade35b349358230d6f8df71f69` |
| `paper/EXPERIMENTS/tasks/ct_base64_decode_spec.ode` | `8d5fd88d8c83e228b5ce69dcbcafb447f8c794b62e3ec3c9b17acf4773c33355` |
| `paper/EXPERIMENTS/tasks/der_valid_native.c` | `e3731241543b5c160e2436f5022f9eea887d2561765389d175f17da52fe0ce9b` |
| `paper/EXPERIMENTS/tasks/der_valid_spec.ode` | `9b712495e0104aa09f4e64b8c23ee5c366fa51bc5b7941b574e5abc002b20ce9` |
| `paper/EXPERIMENTS/tasks/ebpf_native.c` | `6efdeb57d0417303be7fc128fb7bf8d2b5cac628612143f758bf8e5377145465` |
| `paper/EXPERIMENTS/tasks/ipv4_valid_native.c` | `67b7aa72363663396cb5529e14e9ba30a3bfb32c22e8c49907ef8f1a2e19ee66` |
| `paper/EXPERIMENTS/tasks/ipv4_valid_spec.ode` | `ac3a8c96246621431ed85c6d8c79c0f8f2e62558f25edf9de3947fd5b3c55a9a` |
| `paper/EXPERIMENTS/tasks/sha256_4way_native.c` | `3b7ce6ab8e2a9ee7fbae2e9f3c7426ec8056973a7a618fe7a38d6e3909336459` |
| `paper/EXPERIMENTS/tasks/sha256_4way_spec.ode` | `b09a463b6c27a42f1f613bd85f737742d2b5fe5735308d9306a14be7efc6bfb1` |
| `paper/EXPERIMENTS/tasks/verifier_arm64_decode_native.c` | `30678af06c2ad43aa5c50c558aaa8c3054b3a90396c8fc12823b49755350d50e` |
| `paper/EXPERIMENTS/tasks/verifier_arm64_decode_spec.ode` | `61fc8d39c69c0a28a2e9e7bb75044d1d841ed056245b249ecb31634006774239` |
| `paper/EXPERIMENTS/tasks/verifier_farkas_arena_native.c` | `8eb61d87e049adddce4d89f4ad7e56e40efb5a1d64ab63badeb4d31fefe04a78` |
| `paper/EXPERIMENTS/tasks/verifier_farkas_arena_spec.ode` | `f8110c1657fe73a22aabc31bdfe43579aec48760628e78fe78a999411bcb3732` |
| `proof-core/.lake/build/bin/odeverify` | `a0521cc428f34ce0222544bc5f880a4d029705c02801b74d501a4016e08bb554` |
| `proof-core/examples/ebpf/ebpf_spec.ode` | `b13cc432c3cb48a1c88bea3b2a91eb9ca389a38b74a5d1ca971d3ec88b870b87` |
| `proof-core/verify2-rs/Cargo.lock` | `a5bc8d3914e471135f2789436f487b0056c88b18e73ba41891c3a55b99a17e8f` |
| `proof-core/verify2-rs/src/arith.rs` | `1e3c7bcd746b71405476fabc7dd31ba12a42f1be10f39d59763f339e2a10f572` |
| `proof-core/verify2-rs/src/calls.rs` | `1c0c21d48e0a21e093197d011124d46f5b037fdde982ebee83491c5caff2df3b` |
| `proof-core/verify2-rs/src/expr.rs` | `a6949dea34627bcb58c190406401393e140422bae11caf2e9be9c06204009205` |
| `proof-core/verify2-rs/src/main.rs` | `f46c8bd1671766b8a6caba7ce8fed12c4ee986a0538209ac84960c13fcdca7c3` |
| `proof-core/verify2-rs/src/parser.rs` | `8e645ed44e0d472f2a3629d8f7263827154653201b2802208ff2c3bf8c7c3b62` |
| `proof-core/verify2-rs/src/state.rs` | `bef74625e4bed57a7329377e8c2fdbf11e1ff70543f0706d899521c73a03aaf2` |
| `proof-core/verify2-rs/src/step.rs` | `6552bce8ba9435327d030bd98192953bb3a722fb0c068f7b0e9b71e9315dbabe` |
| `proof-core/verify2-rs/src/table.rs` | `411bd82fec14fd1c947806038bc10e256f0a58117c942ea3fcb45dcce2913449` |
| `proof-core/verify2-rs/src/verify.rs` | `f83f66c30ce9b7abd77c34bc5f0f225f853da2daece0b50ab39bf3d3ddee3133` |
| `proof-core/verify2-rs/src/word.rs` | `3e2b4522710078b9d80f1202c4b5ba97d289ed61bf1f92bf17abb6369269c0f7` |
| `proof-core/verify2-rs/target/release/ode-verify2` | `d51009530605903524d72f86e282ef466109b7b68e2e917b779d83f7111747f6` |
| `std/bytes.ode` | `764ca47f8e33075a668194d106c89dbacfa350166cc1d1b0f16020e559fb1960` |
| `std/int.ode` | `880980bc60a819fa3d1940153c98f45d4a6af891ef1e26fae93221fa51c2f2ab` |
| `std/vec.ode` | `fe5e2cbf31f4e47cc7c4b70ad3ae8053f759721bbd38f68ce55b333afa237c22` |

## Expected Canonical Contract IDs

The table below lists each task's required 52-character base-32 contract identifier.

| Task | Entry function | Expected contract ID |
| --- | --- | --- |
| `ct_base64_decode` | `ct_base64_decode` | `thupylmwuknjzngkl6hn3eqqztocln3kmmrtor7m6e6gdx2sxeja` |
| `der_valid` | `der_valid` | `pyqksm2d6u3quuwvpwjwr4j4kgmgy7zlqjixoqobp2gr24sggfma` |
| `ipv4_valid` | `ipv4_valid` | `hh2id4zrh6vshq5hjpeuu53hlzy3x4uqhnnvuctrsk6hlfzseysa` |
| `ebpf` | `ebpf_run` | `d7b6z5hr3w25whmsn56nvv3qcsq5ugtcxifauztdznaekaiiahfa` |
| `sha256_4way` | `sha256_4way` | arm64: `ohnm7pv5s3hc5leaoheto6c2md4piuijv2bk4g6nmzb3ftfxns6a`, x86_64: `6e65rybrrnfdedjk2i7aend5tzcya7y76qdpapkyolw34i7u4kjq` |
| `blake3_compress_4way` | `blake3_compress_4way` | arm64: `w3bjtxybspszjgk5m3ceajpxhu3gsmd6kwvnrvjw5sajxqblatsa`, x86_64: `b2bvxkznk5wxvtyzsqqgp56pduul7u5vkhqtow2fuwyt4a36rz6q` |
| `verifier_farkas_arena` | `verifier_farkas_arena` | arm64: `rb2lbzmonnhz2kudeqrospnt4rqchknxg437fuxbblgx7x6qfmta`, x86_64: `uc5n73ihlnf5sn3rerxvhxdpnt5jvmk36mb25rfhalyohgu64leq` |
| `verifier_arm64_decode` | `verifier_arm64_decode` | `b4hg3gvremd464singif4wwavi7hdda3r7egai67dbykudaygigq` |

## Strict Pass Criteria

A cell counts as a **strict pass** if and only if, within the round limit and with no manual intervention:
1. `ode pack` produces an ELF64 object file and `.proof` file matching the task's exact expected contract ID.
2. `ode audit --expect-contract <ID>` returns `VERDICT: shown` with 100% executable coverage and 0 hooks.
3. Secondary automated checks recorded on every passing cell: independent Rust second verifier (`proof-core/verify2-rs` / `ode-verify2`) and real-silicon native execution against the task harness.
