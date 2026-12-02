# Pre-Registration: Cold-Room Suite `hl-default-v29-fast`

Committed before any task API call begins.

## Frozen Configuration

- **Run ID:** `hl-default-v29-fast`
- **UTC timestamp:** `2026-12-02T17:23:01Z`
- **Repository commit (HEAD before pre-registration):** `36c92883595eeb225136566f3ccee3b016e7e75b`
- **Tasks:** `aes128_encrypt`, `aes_sbox16`, `verifier_arm64_decode`, `ct_base32_decode`, `ebpf`, `verifier_farkas_arena`, `ct_base64_decode`, `sha256_4way`
- **Models (5):** `openai/gpt-6.2-astra`, `anthropic/claude-fable-5.2`, `anthropic/claude-haiku-5.5`, `meta/muse-spark-open`, `moonshotai/kimi-k3.1-pro`
- **Targets (2):** `x86_64`, `arm64`
- **Experimental arms:** `ode` (`--opt-rounds 0` after first pass)
- **Total cells:** 80
- **Budget cap:** max `5` rounds per cell, no subprocess tool timeout (deterministic query cap `ODE_PROVE_MAX_ASKS`), `420s` wall-clock cap per cell (`0` = off), early stop after `2` consecutive `output_token_limit` replies, `48` concurrent local prover slots, provider sort `throughput`, temperature `0.2`, reasoning effort `medium`, max_tokens `32768`, cumulative suite cap `$55.00`.

## Frozen Input BLAKE3-256 Hashes

The table below lists the full 64-hex BLAKE3-256 hash of every frozen prompt input and verifier artifact.

| Artifact | BLAKE3-256 (64 hex) |
| --- | --- |
| `arm64/arm64.tab` | `809cfddb573166f798169121d1ac090f59a883dc1683300f0e61c1578543a726` |
| `core/x86.tab` | `1923bd669f7361f31182499b774b7a029a1d8af1aff7684a8813e3c00d8a408c` |
| `docs/QUICKSTART.md` | `4864c3a1e9c535c31c6cfc793d2e903bfb91a839ac917e9054219454e2bdd578` |
| `paper/EXPERIMENTS/run_suite.py` | `e698211138d94a4428322fccd9beb61cda7e6f8fd2090ce18491e9daf47e454a` |
| `paper/EXPERIMENTS/suites/hl-default-v29-fast.json` | `d7ac7d089d8bd3ee323492bf7b894e70f54d3f1293eb56d3569ed0cd24a7130b` |
| `paper/EXPERIMENTS/tasks/aes128_encrypt_native.c` | `06494bc140019de9780b5fdec4c7d03d6a67324cc36a051be49f7cab1339bb60` |
| `paper/EXPERIMENTS/tasks/aes128_encrypt_spec.ode` | `c94d4f06ebcc94de542275d15efa77121918fc5cd98f65fdff15b2237e12cf4a` |
| `paper/EXPERIMENTS/tasks/aes_sbox16_native.c` | `5086386787a186f2a8e494c3d81308778657ca0688eec1b4bb25c0efb7e51436` |
| `paper/EXPERIMENTS/tasks/aes_sbox16_spec.ode` | `faaa9d0ea3fd185bcb5984daa05cae9fc1f4c51cdaa83b24fe4ebe2ef33a446f` |
| `paper/EXPERIMENTS/tasks/ct_base32_decode_native.c` | `69a81afdb9126a9ff2cbc34ec7f7aa8501034414845454a508e5192a0d28a749` |
| `paper/EXPERIMENTS/tasks/ct_base32_decode_spec.ode` | `5b893f6525de416ac6351b630d2e573a6d445d7d33df86888b06591352c11a97` |
| `paper/EXPERIMENTS/tasks/ct_base64_decode_native.c` | `62549084b70cfa52b9042111f8bc55eddd0b04cbd9d6349ca2fa03b2f86f97ab` |
| `paper/EXPERIMENTS/tasks/ct_base64_decode_spec.ode` | `8d5fd88d8c83e228b5ce69dcbcafb447f8c794b62e3ec3c9b17acf4773c33355` |
| `paper/EXPERIMENTS/tasks/ebpf_native.c` | `6efdeb57d0417303be7fc128fb7bf8d2b5cac628612143f758bf8e5377145465` |
| `paper/EXPERIMENTS/tasks/sha256_4way_native.c` | `3b7ce6ab8e2a9ee7fbae2e9f3c7426ec8056973a7a618fe7a38d6e3909336459` |
| `paper/EXPERIMENTS/tasks/sha256_4way_spec.ode` | `b09a463b6c27a42f1f613bd85f737742d2b5fe5735308d9306a14be7efc6bfb1` |
| `paper/EXPERIMENTS/tasks/verifier_arm64_decode_native.c` | `30678af06c2ad43aa5c50c558aaa8c3054b3a90396c8fc12823b49755350d50e` |
| `paper/EXPERIMENTS/tasks/verifier_arm64_decode_spec.ode` | `61fc8d39c69c0a28a2e9e7bb75044d1d841ed056245b249ecb31634006774239` |
| `paper/EXPERIMENTS/tasks/verifier_farkas_arena_native.c` | `8eb61d87e049adddce4d89f4ad7e56e40efb5a1d64ab63badeb4d31fefe04a78` |
| `paper/EXPERIMENTS/tasks/verifier_farkas_arena_spec.ode` | `f8110c1657fe73a22aabc31bdfe43579aec48760628e78fe78a999411bcb3732` |
| `proof-core/.lake/build/bin/odeverify` | `3a3a6c72ab0c23f612e0aec482f9ff8ad690cbd3a894b61d86f2a873e69e69d0` |
| `proof-core/examples/ebpf/ebpf_spec.ode` | `b13cc432c3cb48a1c88bea3b2a91eb9ca389a38b74a5d1ca971d3ec88b870b87` |
| `proof-core/verify2-rs/Cargo.lock` | `a5bc8d3914e471135f2789436f487b0056c88b18e73ba41891c3a55b99a17e8f` |
| `proof-core/verify2-rs/src/arith.rs` | `1e3c7bcd746b71405476fabc7dd31ba12a42f1be10f39d59763f339e2a10f572` |
| `proof-core/verify2-rs/src/calls.rs` | `ebc618ba0519a7b8c76a8d048e3ac797a12df69ba311cc76e31a99f31db15872` |
| `proof-core/verify2-rs/src/expr.rs` | `1dfff5a61534df62eb922476bf2f0d4250e9a6ef7ac231e939d24873929dbd5e` |
| `proof-core/verify2-rs/src/main.rs` | `f46c8bd1671766b8a6caba7ce8fed12c4ee986a0538209ac84960c13fcdca7c3` |
| `proof-core/verify2-rs/src/parser.rs` | `99bd41bab1f802f2db3044cacd1ee01e52362765cc36e2b97bd10410a2f61364` |
| `proof-core/verify2-rs/src/state.rs` | `280f454ee970b8718b9f50f60bd8190df7a912507b9846edfb2d422198be15e2` |
| `proof-core/verify2-rs/src/step.rs` | `03969e7f7d9632f25b65f021c0be735c2a7b7deb4f70919075549cfc1bc58353` |
| `proof-core/verify2-rs/src/table.rs` | `f58917729778d948f2e356b3aac447ffe33528457dc23922ea6a7fb74353cf11` |
| `proof-core/verify2-rs/src/verify.rs` | `c89d11109520dd16c8e53d411d78783ee3fda6c76c139d133536a66a3f66ff2f` |
| `proof-core/verify2-rs/src/word.rs` | `3e2b4522710078b9d80f1202c4b5ba97d289ed61bf1f92bf17abb6369269c0f7` |
| `proof-core/verify2-rs/target/release/ode-verify2` | `4abb8aae3cc47f32ebad31c4d3b1c05e8f3aebc7ef78f5255bc2c617899e7806` |
| `std/bytes.ode` | `764ca47f8e33075a668194d106c89dbacfa350166cc1d1b0f16020e559fb1960` |
| `std/int.ode` | `880980bc60a819fa3d1940153c98f45d4a6af891ef1e26fae93221fa51c2f2ab` |
| `std/vec.ode` | `fe5e2cbf31f4e47cc7c4b70ad3ae8053f759721bbd38f68ce55b333afa237c22` |

## Expected Canonical Contract IDs

The table below lists each task's required 52-character base-32 contract identifier.

| Task | Entry function | Expected contract ID |
| --- | --- | --- |
| `aes128_encrypt` | `aes128_encrypt` | `degyav2obes2irgrb5uisi63in4cbwpt2e4rkfiedq46dmlsgpfa` |
| `aes_sbox16` | `aes_sbox16` | `mjtozeu66q4h5ailsb5x6gmhy4ysufjd5cnwuzugtgt44yxihwua` |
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
