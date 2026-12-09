# Pre-Registration: `crucible11-huff-x25519-zfd-c239` (Ode Crucible Run 11)

- **Date (UTC):** 2026-12-09 02:43 UTC
- **Run ID:** `crucible11-huff-x25519-zfd-c239`
- **Preset:** `paper/EXPERIMENTS/suites/crucible11-huff-x25519-zfd-c239.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible10-huff-x25519-zfd-c221.json` (Crucible 10: 5/36 strict passes = 13.9%, `$27.21`; `x25519` 3/12, `zstd_frame_decode` 2/12, `zstd_huffman_literals` 0/12)
- **Toolchain revision under test:** `9d9c1c2704a861dc9b62720aedf4efec9370ad37` (Commit 239) + this pre-registration commit (zero verifier, compiler, prover, or doc edits after Commit 239)
- **Process:** Steps 1–11 of `paper/EXPERIMENTS/CRUCIBLE-LOOP.md` (Crucible 10 learning-closure gate passed `POSTMORTEM_GATE_OK`, 51/51 resolved in Commit 234; Steps 1–2 completed via 6-job zero-history fresh-context bug + Two-Way Wirth 2A/2B audits over `ffa0185c..0249ef3c` for `$0.7919` and shipped in Commit 239)

## 1. Purpose and Pre-Registered Hypotheses

Crucible Run 11 holds the 36-cell matrix constant against Crucible 10 (`zstd_huffman_literals`, `x25519`, `zstd_frame_decode` × 3 models × 2 targets × 2 experience arms; zero saturated rows in Crucible 10) to perform a paired causal evaluation of the entire Crucible 10 learning-loop closure (Commits 229–233), the cold-room rendered-page Quickstart/Report polish (Commit 236), the standalone Rust verifier factoring pass (Commit 238), and the Steps 1–2 fresh-context audit fixes (Commit 239):

1. **H1 (`zstd_huffman_literals` breakthrough from Commits 230–233):**
   Commits 230–233 landed the exact three toolchain fixes that blocked `zstd_huffman_literals` (`0/12`) in Crucible 10:
   - `88371c0` (Commit 231): unfolds held constant-selector forwarding `def` wrappers in the prover (`prove.py`).
   - `2025284` (Commit 232): preserves spine definedness in `openCallWith` for known-defined calls (Lean 4 `Core.lean` + Rust `verify2-rs` parity).
   - `f202cd5` (Commit 233): composable byte-output range equivalence (`outRangeOf` + `symEnsureRangeEquiv` in Lean 4 + Rust) so multi-stage table-building / decoding loops can compose without giant inline specs.
   - `5687b75` (Commit 230): Step 8 compiler/diagnostic/Quickstart improvements (early `requires` validation, `writes` prefix diagnostics, explicit AArch64 frame-limit diagnostics, clearer local-buffer & `select` guidance).
   **Prediction:** `zstd_huffman_literals` rises from Crucible 10's `0/12` to `>= 2/12` strict passes (`>= 16.7%`).

2. **H2 (`zstd_frame_decode` and `x25519` paired uplift):**
   Commits 230–233, 236, and 239 remove `requires`/multiline-clause parser friction, tighten `ode_tool` diagnostics, improve `QUICKSTART.md` clarity, and enable composable byte-output range proofs and held wrapper unfolding across both `x86_64` and `arm64`.
   **Prediction:** Overall strict passes across all 36 cells rise from Crucible 10's `5/36` (`13.9%`) to `>= 9/36` (`>= 25.0%`), with `x25519` `>= 3/12` and `zstd_frame_decode` `>= 3/12`.

3. **H3 (Harness stability & speedup from Commits 229 and 239):**
   Commit 229 (`12079db`) eliminated redundant `advise` calls on correctness-only arms, hardened the Apple Silicon native relay against transient drops, and decoupled generation concurrency from remote native execution; Commit 239 tightened `gen_sem` ownership on audit refusal and `dual_ok = (v2_ok is True)`.
   **Prediction:** Zero `native_transport_error` stops, zero Lean-vs-Rust `odeverify`/`ode-verify2` verdict divergences, and lower wall-clock time per completed suite than Crucible 10 (`29.0 min`).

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
| Spend ceiling | `max_usd = $45.00` (estimated `~$25–$35`; `$803.54` remaining in standing `$1,600.00` experiment budget) |

**Trial execution policy:** Every cell runs once under `run_suite.py` in deterministic suite order (`tasks × models × targets × arms`). No cell is retried after seeing outcomes, no task or model is dropped or added after launch, and fetched `results-crucible11-huff-x25519-zfd-c239.{json,md}` files are committed with zero edits. Experience packs in `paper/EXPERIMENTS/experience/v3/` contain only warmup tasks (`utf8_valid`, `der_valid`, `blake3_compress_4way`, `sha512`), ensuring zero leakage onto `zstd_huffman_literals`, `x25519`, or `zstd_frame_decode`.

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
a9c09f9ccdec043645bde82d55582589773e715918148512f824393df20d7e62  docs/QUICKSTART.md
da09f2e889144c6b8751fb860805b5e8f50f29abd9f39dc899af89f5d93eed8c  paper/EXPERIMENTS/run_suite.py
0ff5e0a0aeb4a924e71a6de4ef149cd6d1b6810eb55b9baf8586bd2ccca4a2a8  paper/EXPERIMENTS/suites/crucible11-huff-x25519-zfd-c239.json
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
2014d9de967d3ae8075bc4eb21919183e6797f5ade91c3412eebda7a2f4ecf31  paper/EXPERIMENTS/tasks/zstd_xxh64_256.ode
e52c526c6324ab889be5aed7bb379aaf507740fd59b7b596a6b92d5fb8f7c4d1  proof-core/.lake/build/bin/odeverify (Linux x86-64)
7d18f32ad9d16b430f367ad2dd304e5b23e1c9b1661699e97c0755e7a32d9090  proof-core/.lake/build/bin/odeprove (Linux x86-64)
16c75bcccd744b94c99f02662b0b306e1f42dd5df775f72173073294c41c2f15  proof-core/verify2-rs/target/release/ode-verify2 (Linux x86-64)
6b44c90c244c14a8a11752af7e56028670c97c8be504aca4690c43b70a5f1606  proof-core/.lake/build/bin/odeverify (macOS arm64)
1502ce1bf55ff7497d5f770855d49a26c26217755ba293c817a93901e453c7f4  proof-core/.lake/build/bin/odeprove (macOS arm64)
489ca9c48619e82f615133e24dda88d6bf367daa866207dccc6b27642798fe3a  proof-core/verify2-rs/target/release/ode-verify2 (macOS arm64)
```
