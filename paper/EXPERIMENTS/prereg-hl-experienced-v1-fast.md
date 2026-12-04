# Pre-Registration: Cold-Room Suite `hl-experienced-v1-fast`

Committed before any task API call begins.

## Frozen Configuration

- **Run ID:** `hl-experienced-v1-fast`
- **UTC timestamp:** `2026-12-04T10:20:58Z`
- **Repository commit (HEAD before pre-registration):** `7a90da2ee11e1f7502eec280a5a457cf3e6aabae`
- **Tasks:** `chacha20_poly1305`, `aes128_gcm`, `poly1305_mac`, `aes128_ctr64`, `aes128_encrypt`, `verifier_x86_decode`, `aes_sbox16`, `verifier_arm64_decode`, `ct_base32_decode`, `ebpf`, `verifier_farkas_arena`, `ct_base64_decode`, `sha256_4way`
- **Models (3):** `openai/gpt-6.2-astra`, `anthropic/claude-haiku-5.5`, `moonshotai/kimi-k3.1-pro`
- **Targets (2):** `x86_64`, `arm64`
- **Experimental arms:** `ode` (`--opt-rounds 0` after first pass)
- **Total cells:** 78
- **Budget cap:** max `5` rounds per cell, no subprocess tool timeout (deterministic query cap `ODE_PROVE_MAX_ASKS`), `0s` wall-clock cap per cell (`0` = off), early stop after `2` consecutive `output_token_limit` replies, `48` concurrent local prover slots, provider sort `throughput`, temperature `0.2`, reasoning effort `medium`, max_tokens `32768`, cumulative suite cap `$45.00`.

## Frozen Input BLAKE3-256 Hashes

The table below lists the full 64-hex BLAKE3-256 hash of every frozen prompt input and verifier artifact.

| Artifact | BLAKE3-256 (64 hex) |
| --- | --- |
| `arm64/arm64.tab` | `f1daed0fb3ac5c3135fc41f341bbf76cc3bfb4cc71da7bd40db79a15035a2e0c` |
| `core/x86.tab` | `c74304e52ec1ebe80f57f25a6043384665b7424ce7930639845531da02c3e946` |
| `docs/QUICKSTART.md` | `92fc195cd720faa4d83e3f581a9c91ca6895b6773cb93c0eda5e373909bde335` |
| `paper/EXPERIMENTS/experience/v1/claude-haiku-5.5.json` | `e9fcc58528a6835742bfa964f2bc0e9bce3b66c3de9426125c62155c6cf2ec14` |
| `paper/EXPERIMENTS/experience/v1/gpt-6.2-astra.json` | `970ff7c4534d63c1a1fbeb75c44173c90b2c076149fe35c963147c81959c8125` |
| `paper/EXPERIMENTS/experience/v1/kimi-k3.1-pro.json` | `f6480eca82ad3c46b9a17b89d92a75df4f3e7250385251a0f1e541607199c068` |
| `paper/EXPERIMENTS/run_suite.py` | `bd290a77393c40aa4dbd7f708dc7f0a5fa5e20a7ed7de2741e5fa81828998b6b` |
| `paper/EXPERIMENTS/suites/hl-experienced-v1-fast.json` | `170a3028ed31af7ed90ee54aec83a79ecc74f26e21588fd70abdfc5316301a2b` |
| `paper/EXPERIMENTS/tasks/aes128_ctr64_native.c` | `4defcdb1e655c2eb57d604f7fd0b3ece73d50150da7284b1ad1bdec88e5e11c9` |
| `paper/EXPERIMENTS/tasks/aes128_ctr64_spec.ode` | `f1360bde721596955d36915d5c35b4aa7d9f432c8e5fd8fb3c3dbc4a7c47ef89` |
| `paper/EXPERIMENTS/tasks/aes128_encrypt_native.c` | `5f923777f8cbf5c519fd8679a9c80008080c50b506b0f766492cb5417f00f9f3` |
| `paper/EXPERIMENTS/tasks/aes128_encrypt_spec.ode` | `88a0474526c7c8daade2b6346ea759f090c5404b9cc752e1f8cb55267bcb03ae` |
| `paper/EXPERIMENTS/tasks/aes128_gcm_native.c` | `9ae0f4fd3d5206ccc4eb0b29a9672ed5b6d354cbee2567a08fedbe6392f817a6` |
| `paper/EXPERIMENTS/tasks/aes128_gcm_spec.ode` | `212dc7cf6bda3e7783a7319c8157b73827d39777d922824908c81f55ac010003` |
| `paper/EXPERIMENTS/tasks/aes_sbox16_native.c` | `c7e242be2913dc380b0bf3622b015cd4559b8ef5b4bfa195ac4159b39bd1c974` |
| `paper/EXPERIMENTS/tasks/aes_sbox16_spec.ode` | `cb563a346e5b92e28848d2fcaa9e01187a33f083deabf93096f12ac49dfafb18` |
| `paper/EXPERIMENTS/tasks/chacha20_poly1305_native.c` | `0703074c4341cffed83cdf756c1ddd97a4bd18017fdc0abc8cb1ec6258613f34` |
| `paper/EXPERIMENTS/tasks/chacha20_poly1305_spec.ode` | `c27df21e69505495803fd5a7d4956b611b2a9feec2dfa7e6a0e2368909719dd5` |
| `paper/EXPERIMENTS/tasks/ct_base32_decode_native.c` | `69a81afdb9126a9ff2cbc34ec7f7aa8501034414845454a508e5192a0d28a749` |
| `paper/EXPERIMENTS/tasks/ct_base32_decode_spec.ode` | `5b893f6525de416ac6351b630d2e573a6d445d7d33df86888b06591352c11a97` |
| `paper/EXPERIMENTS/tasks/ct_base64_decode_native.c` | `62549084b70cfa52b9042111f8bc55eddd0b04cbd9d6349ca2fa03b2f86f97ab` |
| `paper/EXPERIMENTS/tasks/ct_base64_decode_spec.ode` | `8d5fd88d8c83e228b5ce69dcbcafb447f8c794b62e3ec3c9b17acf4773c33355` |
| `paper/EXPERIMENTS/tasks/ebpf_native.c` | `6efdeb57d0417303be7fc128fb7bf8d2b5cac628612143f758bf8e5377145465` |
| `paper/EXPERIMENTS/tasks/poly1305_mac_native.c` | `2365d9fdfa0eb2cef76f70838175f98b3f967a232c58202585081c100a5b86c6` |
| `paper/EXPERIMENTS/tasks/poly1305_mac_spec.ode` | `e64d4a58865ea528efa7a54e6fddad857930d3362952449e24a67887d6b72164` |
| `paper/EXPERIMENTS/tasks/sha256_4way_native.c` | `3b7ce6ab8e2a9ee7fbae2e9f3c7426ec8056973a7a618fe7a38d6e3909336459` |
| `paper/EXPERIMENTS/tasks/sha256_4way_spec.ode` | `b09a463b6c27a42f1f613bd85f737742d2b5fe5735308d9306a14be7efc6bfb1` |
| `paper/EXPERIMENTS/tasks/verifier_arm64_decode_native.c` | `30678af06c2ad43aa5c50c558aaa8c3054b3a90396c8fc12823b49755350d50e` |
| `paper/EXPERIMENTS/tasks/verifier_arm64_decode_spec.ode` | `61fc8d39c69c0a28a2e9e7bb75044d1d841ed056245b249ecb31634006774239` |
| `paper/EXPERIMENTS/tasks/verifier_farkas_arena_native.c` | `8eb61d87e049adddce4d89f4ad7e56e40efb5a1d64ab63badeb4d31fefe04a78` |
| `paper/EXPERIMENTS/tasks/verifier_farkas_arena_spec.ode` | `f8110c1657fe73a22aabc31bdfe43579aec48760628e78fe78a999411bcb3732` |
| `paper/EXPERIMENTS/tasks/verifier_x86_decode_native.c` | `3e64d3180ffab97f903749440c487772895a980d87f874175b4d2f4b3374cfeb` |
| `paper/EXPERIMENTS/tasks/verifier_x86_decode_spec.ode` | `1ae70351d1dab61d4e025993f12ad8da9dcb827aa5758692ac3995bd45adf0f9` |
| `proof-core/.lake/build/bin/odeverify` | `730f55606ee729e75406bf189ab2977ece510ad8c407cabf3c67e874d854bb91` |
| `proof-core/examples/ebpf/ebpf_spec.ode` | `b13cc432c3cb48a1c88bea3b2a91eb9ca389a38b74a5d1ca971d3ec88b870b87` |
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
| `chacha20_poly1305` | `chacha20_poly1305_seal` | `ieesgafm626ueshdssk7gob2flkw7agbb6ay3hvfogjbp5ckau4q` |
| `aes128_gcm` | `aes128_gcm` | `ihr4vvkqncv7x2fagbzncqnvicwk3tog3iaglkxibju2g4jj5n6a` |
| `poly1305_mac` | `poly1305_mac` | `zr4nje3clq3bhsm5sr74zh5hnhbpifsoiunvtachxo7amiinwhkq` |
| `aes128_ctr64` | `aes128_ctr64` | `lmb4wi67pavbdlfp4buoulzluadwnysckpcjd33cozxr6fea2v6a` |
| `aes128_encrypt` | `aes128_encrypt` | `ne7wrwn5nsub7xjm6nvutp3jrwb6x5u3p343rwmtr7mci4ux2byq` |
| `verifier_x86_decode` | `verifier_x86_decode` | `z74xjc4lqrzekgn5yikozjgtl5urlqasjamy3vm2r4la7avk3mla` |
| `aes_sbox16` | `aes_sbox16` | `oibdhx7go7ny7toxk3elnvhm644j6desox4vm7wdioep2qtpo2oa` |
| `verifier_arm64_decode` | `verifier_arm64_decode` | `b4hg3gvremd464singif4wwavi7hdda3r7egai67dbykudaygigq` |
| `ct_base32_decode` | `ct_base32_decode` | `grcxet6ff7ld26fzbd7x2ckl3hfcn4bqp3piwsu4rbhatbzklr2a` |
| `ebpf` | `ebpf_run` | `d7b6z5hr3w25whmsn56nvv3qcsq5ugtcxifauztdznaekaiiahfa` |
| `verifier_farkas_arena` | `verifier_farkas_arena` | arm64: `rb2lbzmonnhz2kudeqrospnt4rqchknxg437fuxbblgx7x6qfmta`, x86_64: `uc5n73ihlnf5sn3rerxvhxdpnt5jvmk36mb25rfhalyohgu64leq` |
| `ct_base64_decode` | `ct_base64_decode` | `p7imubcjipmu2ia4jclax4546fmorygfww2irf6yppjf333gyjmq` |
| `sha256_4way` | `sha256_4way` | arm64: `ohnm7pv5s3hc5leaoheto6c2md4piuijv2bk4g6nmzb3ftfxns6a`, x86_64: `6e65rybrrnfdedjk2i7aend5tzcya7y76qdpapkyolw34i7u4kjq` |

## Strict Pass Criteria

A cell counts as a **strict pass** if and only if, within the round limit and with no manual intervention:
1. `ode pack` produces an ELF64 object file and `.proof` file matching the task's exact expected contract ID.
2. `ode audit --expect-contract <ID>` returns `VERDICT: shown` with 100% executable coverage and 0 hooks.
3. Secondary automated checks recorded on every passing cell: independent Rust second verifier (`proof-core/verify2-rs` / `ode-verify2`) and real-silicon native execution against the task harness.
