# Pre-Registration: `crucible10-huff-x25519-zfd-c221` (Ode Crucible Run 10)

- **Date (UTC):** 2026-12-08 06:22 UTC
- **Run ID:** `crucible10-huff-x25519-zfd-c221`
- **Preset:** `paper/EXPERIMENTS/suites/crucible10-huff-x25519-zfd-c221.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible9-zstd-x25519-c214.json` (Crucible 9: 6/36 strict passes = 16.7%, `$25.56`; paired tasks: `x25519` 0/12, `zstd_frame_decode` 1/12)
- **Toolchain revision under test:** `ffa0185cf631f0365e0215b73baf5c04f0425cce` (Commit 221) + this pre-registration commit (zero verifier, compiler, prover, or doc edits after Commit 221)
- **Process:** Steps 1–11 of `paper/EXPERIMENTS/CRUCIBLE-LOOP.md` (Steps 1–2 completed via 6-job zero-history fresh-context bug + Two-Way Wirth 2A/2B audits for `$0.4048` and shipped in Commit 221)

## 1. Purpose and Pre-Registered Hypotheses

Crucible Run 10 rotates off saturated `zstd_compressed_block` (swept 4/4 by `openai/gpt-6.2-astra` in Crucible 9) and replaces the `0/56` model `qwen/qwen4-max (effort="none")` with `anthropic/claude-haiku-5.5 (effort="medium")`, testing three hypotheses in one 36-cell design:

1. **H1 (`x25519` causal improvement from Commits 216, 219, and 221):**
   Commits 216 (`33de0bbc`), 219 (`70573814`), and 221 (`ffa0185c`) fixed the exact blockers surfaced by Crucible 9's `x25519` cells:
   - `prove.py` preserves the deepest `need`/`refused` proof across `GaveUp` (fixing empty-proof misattribution to line 1), counts semantic step decisions (`_step_depth`) rather than Farkas witness rows in `goal_churn`, and answers `samebyte` inside `t open` lookahead (and on contradictory paths) backed by `Advice.lean`'s `samebyte` unification.
   - `hl_ast.py` stops misclassifying comparison lines (`b == ...`, `b < ...`) inside multi-line `join maintains` as AArch64 `b` branches.
   - `ode_tool.py` emits direct diagnostics for void-only `ensures out = ...` callees and `spec.def` inequalities in `maintains`.
   **Prediction:** `x25519` strict passes rise from Crucible 9's `0/12` to `>= 2/12` (`>= 16.7%`), and every surviving failure produces an exact site-level proof diagnostic rather than a line-1 bogus report.

2. **H2 (`zstd_frame_decode` causal improvement from Commits 216, 219, and 221):**
   Commit 219 fixed `zstd_frame_decode.json`'s stale `stack` guidance and misleading `pl_xxh_low32` prompt note (and Commit 219's `samebyte` + decision-depth churn fixes directly help multi-block header/checksum proofs).
   **Prediction:** `zstd_frame_decode` strict passes rise from Crucible 9's `1/12` (`8.3%`) to `>= 3/12` (`>= 25.0%`).

3. **H3 (`zstd_huffman_literals` first-ever Crucible evaluation on RFC 8878 Huffman decoding):**
   First live Crucible run of `zstd_huffman_literals(out, src, sn)` — RFC 8878 §3.1.1.3.1/§4.2.1/§4.2.2 Huffman Compressed Literals Sections across all four `Size_Format` encodings (`sf = 0, 1, 2, 3`), both Direct 4-bit and FSE-compressed Huffman weights (with only reverse-bitstream primitives and the §4.2.1.2 FSE weight helper supplied in `zstd_huff_lib.ode`), canonical Huffman table construction (`max_bits` in `1..11` with Kraft power-of-2 implied last weight), and 1-stream & 4-stream (6-byte jump table) backward decoding with exact trailing-bit checks, validated natively against 26 real `/usr/bin/zstd` v1.5.7 sections + 30 malformed inputs (`56/56`).
   **Prediction:** `zstd_huffman_literals` proves nontrivial and informative (neither 0/12 nor 12/12, targeting `1/12..8/12` strict passes across the 3-model panel), and any failure transcripts identify concrete language, prover, or spec bottlenecks on canonical table construction and multi-stream decoding.

## 2. Experimental Matrix and Budget Ceiling

| Dimension | Value |
|---|---|
| Models (3) | `openai/gpt-6.2-astra` (`effort="medium"`), `openai/gpt-6.2-sol` (`effort="medium"`), `anthropic/claude-haiku-5.5` (`effort="medium"`) |
| Tasks (3) | `zstd_huffman_literals`, `x25519`, `zstd_frame_decode` |
| Targets (2) | `x86_64` (Linux ELF64), `arm64` (Apple Silicon `MAP_JIT`) |
| Experience arms (2) | `exp_prompt` (self-distilled `experience/v3/` injected in prompt), `exp_selfload` (`experience/v3/` loaded on demand via `read_file`) |
| Total cells | `3 × 3 × 2 × 2 = 36` |
| Rounds & limits | `max_rounds = 5`, `max_tokens = 32768`, `max_truncations = 2`, `api_timeout = 540 s`, `workers = 12`, `hedge_after = 0` |
| Strict pass gate | Exact 52-char canonical contract ID + `odeverify` (Lean 4) `shown` + `ode-verify2` (Rust) `shown` + native real-silicon test harness `NATIVE_PASS` |
| Spend ceiling | `max_usd = $45.00` (estimated `~$25–$35`; `$830.75` remaining in standing `$1,600.00` experiment budget) |

**Trial execution policy:** Every cell runs once under `run_suite.py` in deterministic suite order (`tasks × models × targets × arms`). No cell is retried after seeing outcomes, no task or model is dropped or added after launch, and fetched `results-crucible10-huff-x25519-zfd-c221.{json,md}` files are committed with zero edits. Experience packs in `paper/EXPERIMENTS/experience/v3/` contain only warmup tasks (`utf8_valid`, `der_valid`, `blake3_compress_4way`, `sha512`), guaranteeing zero leakage onto `zstd_huffman_literals`, `x25519`, or `zstd_frame_decode`.

## 3. Reference Control Verification (`--dry-run --no-ref-cache` on Both Architectures)

All 6 reference controls (`3 tasks × 2 targets`) passed dual verification and native execution with `ODE_PROOF_CACHE=0` before any paid API call:

| Task | Target | Canonical Contract ID | Functions | `odeverify` (Lean 4) | `ode-verify2` (Rust) | Native Silicon |
|---|---|---|---|---|---|---|
| `zstd_huffman_literals` | `x86_64` | `piqtpnmnala7k6cp4xutzxfuehykjryxhogi75fqabktoo3cpkiq` | 57 | `shown` | `shown` | `NATIVE_PASS 56/56` (Linux x86-64) |
| `zstd_huffman_literals` | `arm64` | `piqtpnmnala7k6cp4xutzxfuehykjryxhogi75fqabktoo3cpkiq` | 57 | `shown` | `shown` | `NATIVE_PASS 56/56` (Apple Silicon `MAP_JIT`) |
| `x25519` | `x86_64` | `nmkgiu2lasplc7ef2l545emhcen6qejkku4zbm4phzh32wweto5q` | 40 | `shown` | `shown` | `NATIVE_PASS 26/26` (Linux x86-64) |
| `x25519` | `arm64` | `nmkgiu2lasplc7ef2l545emhcen6qejkku4zbm4phzh32wweto5q` | 40 | `shown` | `shown` | `NATIVE_PASS 26/26` (Apple Silicon `MAP_JIT`) |
| `zstd_frame_decode` | `x86_64` | `iuieauv65bc56w73vtmdy7wup2um5p46t2yszzu66z3ivzghmpdq` | 22 | `shown` | `shown` | `NATIVE_PASS 50/50` (Linux x86-64) |
| `zstd_frame_decode` | `arm64` | `iuieauv65bc56w73vtmdy7wup2um5p46t2yszzu66z3ivzghmpdq` | 22 | `shown` | `shown` | `NATIVE_PASS 50/50` (Apple Silicon `MAP_JIT`) |

## 4. Pinned BLAKE3-256 Digests

```
45951ca465f71ff5c317634bc33fbbf0dc372ebced207a8909015deb4950174f  docs/QUICKSTART.md
8c6955baca6ab798284b6a99507db9fafa69c32a4c53eed84143205617c4e5db  paper/EXPERIMENTS/run_suite.py
5c83c9a456a20e16d1a7c8e693638deb4c7171f338e064eafce2741127e5de10  paper/EXPERIMENTS/suites/crucible10-huff-x25519-zfd-c221.json
3b06089988cb2e02be8d409dc4e5f778c01d3294380156ece7a4b926d01e8e28  paper/EXPERIMENTS/experience/v3/gpt-6.2-astra.json
5acaf97c4b44e5ec4302e03b425c124d6c23b1f7f3706eb8e530c7472f2b8541  paper/EXPERIMENTS/experience/v3/gpt-6.2-sol.json
60d1bb2612b4c916dfe7ca0fb5af15146f99bb215743fbb7ea0d328ebc98bdb6  paper/EXPERIMENTS/experience/v3/claude-haiku-5.5.json
63750b6ac0c4fbf089167c637e14b87f2c41fb0767c9233d6aba26213b88340c  paper/EXPERIMENTS/tasks/zstd_huffman_literals.json
9524db926e2e3560eb906312b4022f8bebb915c21e83dc0467d5e43e50220209  paper/EXPERIMENTS/tasks/zstd_huffman_literals_spec.ode
5ee03191c4a7a3dd46351ccd2d42838bb61ed79271dac2748e4cf01e56e18a9a  paper/EXPERIMENTS/tasks/zstd_huffman_literals_reference.ode
c23a2055aae57baa2030002180d82bd8f07313267fa45d71364d8b5160febfa4  paper/EXPERIMENTS/tasks/zstd_huffman_literals_native.c
da8816fab5a136d0ef2a2d299c764bc0cb8316871885c04b7257d416ec4b7692  paper/EXPERIMENTS/tasks/zstd_huff_lib_spec.ode
ee0343c31c5c052e00295516fe473b95250071478d16c8c65008a5bfaa232726  paper/EXPERIMENTS/tasks/zstd_huff_lib.ode
2d2be811cbff7985f9f512fcb99dc99002f036d9260b21ca530b988f8cde6a00  paper/EXPERIMENTS/tasks/x25519.json
68a3d5d41c149aa613fe0a15f2544139235eda8d57cc582f8b05d590cb930d0a  paper/EXPERIMENTS/tasks/x25519_spec.ode
5b63854a55c0eb2d90e863860cc7c32414a2275d49c94357348a4b257fb05ba7  paper/EXPERIMENTS/tasks/x25519_reference.ode
7ab97be5489db95279a2881bfbde2aa46cf94f32c2fb3399b5391474de65d130  paper/EXPERIMENTS/tasks/x25519_native.c
afc5f2e5d4698987b8b0aec746035d12668294e0894faa0d72fc452150251868  paper/EXPERIMENTS/tasks/zstd_frame_decode.json
3c1f466efbe99cf815db3fc0b3be032f029e8ef190f8dcad388709e4ac3dce51  paper/EXPERIMENTS/tasks/zstd_frame_decode_spec.ode
6e871c1fc3579a868f0948d34d3042f5cddfae6d5b69a4584a6c8e3318de9c05  paper/EXPERIMENTS/tasks/zstd_frame_decode_reference.ode
1089d6bbd3af710f8be77a8584b0adb24cb988e3dd37d7ca72b917efac2cd81c  paper/EXPERIMENTS/tasks/zstd_frame_decode_native.c
2479c775f15a9702fc3f157cd2ed6837f614587c11a18754f665133287c2cbba  paper/EXPERIMENTS/tasks/zstd_xxh64_spec.ode
2014d9de96732ae8075bc4eb21919183e6797f5ade91c3412eebda7a2f4ecf31  paper/EXPERIMENTS/tasks/zstd_xxh64_256.ode
deb2b3cb7e8702781b084da2db02bc49e453f189847311487cb352cf3d35dab4  proof-core/.lake/build/bin/odeverify (Linux x86-64)
b32fe0bcf696a0854892766149fd7bf89c9114b8a1ef82936a382326fe8ec7d7  proof-core/.lake/build/bin/odeprove (Linux x86-64)
e56a0f4e7ab58fcacadec053ec2acb606b90af07c9728fd2a66ef118efbc6a5c  proof-core/verify2-rs/target/release/ode-verify2 (Linux x86-64)
d5c0cd1d1f630d573845d989bec60650f940df4af9e0da4b2c31005c8311b345  proof-core/.lake/build/bin/odeverify (macOS arm64)
033b51fcad1d2a2c80f1df25c26e9a4b047377e8255df1735f433c04c7193966  proof-core/.lake/build/bin/odeprove (macOS arm64)
75d7f8382ec9738ff194fc6dcdbf5a42458aef4e9b27f3cf7d69a0fc1af66cf6  proof-core/verify2-rs/target/release/ode-verify2 (macOS arm64)
```
