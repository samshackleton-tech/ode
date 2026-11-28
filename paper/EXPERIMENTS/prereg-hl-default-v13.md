# Pre-Registration: Cold-Room Suite `hl-default-v13`

Committed before any task API call begins.

## Frozen Configuration

- **Run ID:** `hl-default-v13`
- **UTC timestamp:** `2026-11-28T22:14:15Z`
- **Repository commit (HEAD before pre-registration):** `be5c29bc09a1c042dfb4056c1cfccbec3b3255e7`
- **Tasks:** `ct_base64_decode`, `der_valid`, `ipv4_valid`, `ebpf`, `chacha20_4way`, `sha256_4way`, `blake3_compress1`, `blake3_compress_4way`, `verifier_farkas_arena`
- **Models (4):** `moonshotai/kimi-k3.1-pro`, `meta/muse-spark-open`, `z-ai/glm-5.3-prime`, `anthropic/claude-haiku-5.5`
- **Targets (2):** `x86_64`, `arm64`
- **Experimental arms:** `ode` (`--opt-rounds 0` after first pass)
- **Total cells:** 72
- **Budget cap:** max `7` rounds per cell, no subprocess tool timeout (deterministic query cap `ODE_PROVE_MAX_ASKS`), `0s` wall-clock cap per cell (`0` = off), early stop after `2` consecutive `output_token_limit` replies, `48` concurrent local prover slots, provider sort `throughput`, temperature `0.2`, reasoning effort `medium`, max_tokens `16384`, cumulative suite cap `$35.00`.

## Frozen Input BLAKE3-256 Hashes

The table below lists the full 64-hex BLAKE3-256 hash of every frozen prompt input and verifier artifact.

| Artifact | BLAKE3-256 (64 hex) |
| --- | --- |
| `arm64/arm64.tab` | `e0838a0626d6a19daba65ad842d9017df4328e947002c19f791924da66b0639c` |
| `core/x86.tab` | `4d2aedff47ef5142379145f041b90f5b257c2e1996ce35e66f6312753b706803` |
| `docs/QUICKSTART.md` | `d9cde5a02f0811a28aaf72900081a8ee875bd26224e17400ce4213ab37a66451` |
| `paper/EXPERIMENTS/run_suite.py` | `99a447b30554f50d61a02f533a3d6350cc63046215596b36427597a684ccd66c` |
| `paper/EXPERIMENTS/suites/hl-default-v13.json` | `517c4ccb26e00b4493205a1f4c9d5cdff6718f33fcbb3d487d55dfd6ac299799` |
| `paper/EXPERIMENTS/tasks/blake3_compress1_native.c` | `2999623b9238d1debea1a26f6869c2cd66bdb5bb76d5db8a3dd377db52b50de2` |
| `paper/EXPERIMENTS/tasks/blake3_compress1_spec.ode` | `d3826addddc784dd7c59f99bc65d04a0da1e08e7748075d26020296618a7cc2d` |
| `paper/EXPERIMENTS/tasks/blake3_compress_4way_native.c` | `0892dab2848f71b39da8ace7335c55c6f052c6940b35d9fce38a7e2e7cc26941` |
| `paper/EXPERIMENTS/tasks/blake3_compress_4way_spec.ode` | `53397aea78e4ad801aefa0b5f10710e897db3aa0bb6888fd84ebe5512aa25128` |
| `paper/EXPERIMENTS/tasks/chacha20_4way_native.c` | `686eec351b635bd7b7534d4283ffc779b3000e87dabe95f664ae9a685be2a7ed` |
| `paper/EXPERIMENTS/tasks/chacha20_4way_spec.ode` | `8fb1af4c4a1fb9816a38a949e2287e9888fcc52c548742a210bfaec855c8bea6` |
| `paper/EXPERIMENTS/tasks/ct_base64_decode_native.c` | `2c89e10b7665f3b2088e4891664d39d81ed871ade35b349358230d6f8df71f69` |
| `paper/EXPERIMENTS/tasks/ct_base64_decode_spec.ode` | `8d5fd88d8c83e228b5ce69dcbcafb447f8c794b62e3ec3c9b17acf4773c33355` |
| `paper/EXPERIMENTS/tasks/der_valid_native.c` | `e3731241543b5c160e2436f5022f9eea887d2561765389d175f17da52fe0ce9b` |
| `paper/EXPERIMENTS/tasks/der_valid_spec.ode` | `9b712495e0104aa09f4e64b8c23ee5c366fa51bc5b7941b574e5abc002b20ce9` |
| `paper/EXPERIMENTS/tasks/ebpf_native.c` | `6efdeb57d0417303be7fc128fb7bf8d2b5cac628612143f758bf8e5377145465` |
| `paper/EXPERIMENTS/tasks/ipv4_valid_native.c` | `67b7aa72363663396cb5529e14e9ba30a3bfb32c22e8c49907ef8f1a2e19ee66` |
| `paper/EXPERIMENTS/tasks/ipv4_valid_spec.ode` | `ac3a8c96246621431ed85c6d8c79c0f8f2e62558f25edf9de3947fd5b3c55a9a` |
| `paper/EXPERIMENTS/tasks/sha256_4way_native.c` | `e1a0a09cbbe8d6a45edc40add51e81166aa91ed7d927e29a44b7a456bacc34a9` |
| `paper/EXPERIMENTS/tasks/sha256_4way_spec.ode` | `b09a463b6c27a42f1f613bd85f737742d2b5fe5735308d9306a14be7efc6bfb1` |
| `paper/EXPERIMENTS/tasks/verifier_farkas_arena_native.c` | `8eb61d87e049adddce4d89f4ad7e56e40efb5a1d64ab63badeb4d31fefe04a78` |
| `paper/EXPERIMENTS/tasks/verifier_farkas_arena_spec.ode` | `f8110c1657fe73a22aabc31bdfe43579aec48760628e78fe78a999411bcb3732` |
| `proof-core/.lake/build/bin/odeverify` | `161a51f10bcabe8a4f5ca55452a9e92014616cd66d750baa7ade7809840b7883` |
| `proof-core/examples/ebpf/ebpf_spec.ode` | `b13cc432c3cb48a1c88bea3b2a91eb9ca389a38b74a5d1ca971d3ec88b870b87` |
| `proof-core/verify2.py` | `6d53786c61e49921178d0c9279905e4c7fed2ebeebd022de1750082e120052fd` |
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
| `chacha20_4way` | `chacha20_4way` | arm64: `o3rdhdtbpefcat7vhah5ueexnjrgj4zq6t3ezenmd3e4ql3df76a`, x86_64: `7n55vsi2oyuw2mmi77ei4konru6y5lv676dai52ho4l5ttxbnfbq` |
| `sha256_4way` | `sha256_4way` | arm64: `mwxbzkf3dvhzdg4isy7cttshoaflbayezdns776ahnzwa4om6f2a`, x86_64: `g63dhgh3uypygtqovqbgzn7w23vt5vx7dtq32h366yebpjj54nhq` |
| `blake3_compress1` | `blake3_compress1` | arm64: `hrkwcvntlvmkxwxqewdgzcy6hm45yeaqk7lacxryukx5ok4jtv4a`, x86_64: `35upsbabw4p5yke7rdxjdzeovkhjsqptc7qzip7rwyt3f3fifhaa` |
| `blake3_compress_4way` | `blake3_compress_4way` | arm64: `w3bjtxybspszjgk5m3ceajpxhu3gsmd6kwvnrvjw5sajxqblatsa`, x86_64: `b2bvxkznk5wxvtyzsqqgp56pduul7u5vkhqtow2fuwyt4a36rz6q` |
| `verifier_farkas_arena` | `verifier_farkas_arena` | arm64: `rb2lbzmonnhz2kudeqrospnt4rqchknxg437fuxbblgx7x6qfmta`, x86_64: `uc5n73ihlnf5sn3rerxvhxdpnt5jvmk36mb25rfhalyohgu64leq` |

## Strict Pass Criteria

A cell counts as a **strict pass** if and only if, within the round limit and with no manual intervention:
1. `ode pack` produces an ELF64 object file and `.proof` file matching the task's exact expected contract ID.
2. `ode audit --expect-contract <ID>` returns `VERDICT: shown` with 100% executable coverage and 0 hooks.
3. Secondary automated checks recorded on every passing cell: independent pure-Python second verifier (`proof-core/verify2.py`) and real-silicon native execution against the task harness.
