# Pre-Registration: `crucible9-zstd-x25519-c214` (Ode Crucible Run 9)

- **Date (UTC):** 2026-12-07 22:43 UTC
- **Run ID:** `crucible9-zstd-x25519-c214`
- **Preset:** `paper/EXPERIMENTS/suites/crucible9-zstd-x25519-c214.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible8-chacha20-zstd-c209.json` (Crucible 8: 11/36 strict passes = 30.6%, `$23.45`; paired tasks: `zstd_compressed_block` 6/12, `zstd_frame_decode` 2/12)
- **Toolchain revision under test:** `c433c83893e9ffd60d7cd53f2e39fd4a2f16004f` (Commit 214) + this pre-registration commit (zero verifier, compiler, prover, or doc edits after Commit 214)
- **Process:** Steps 1–11 of `paper/EXPERIMENTS/CRUCIBLE-LOOP.md` (Steps 1–2 completed via 6-job zero-history fresh-context bug + Two-Way Wirth 2A/2B audits and shipped in Commit 214)

## 1. Purpose and Pre-Registered Hypotheses

Crucible Run 9 tests three hypotheses in one paired 36-cell design:

1. **H1 (`zstd_compressed_block` causal improvement from Commits 211 & 214):**
   Commits 211 (`a6507c23`) and 214 (`c433c838`) resolved the exact blockers that stopped `gpt-6.2-sol` and `gpt-6.2-astra` on `x86_64` `exp_selfload` in Crucible 8 Round 5:
   - Prover preserves the primary inner `below`/`compare` blocker over dead-end entry-call churn (`first_inner_arith_fail`), restores `open_first_hold = False` after consuming it on `t open`, guards `t open_eq` against cycles, and keeps `spec_fuel_hit` propagation intact.
   - `_matching_spec_comparisons` demotes dense single-line FSE lookup tables behind normal control-flow branches and keeps matched comparisons visible inside 110-char windows.
   **Prediction:** `zstd_compressed_block` strict passes rise from Crucible 8's `6/12` (`50.0%`) to `>= 7/12` (`>= 58.3%`), with `gpt-6.2-*` reaching `>= 7/8`.

2. **H2 (`zstd_frame_decode` causal improvement from Commits 211 & 214):**
   Commits 211 and 214 added explicit 0/1 flag guidance (`== 0` / `>= 1`) to `maintains !=` errors (plus documenting `maintains` comparison operators in `docs/QUICKSTART.md`), added a concrete `const k: u64` example to `inline fn` parameter errors, scoped `_local_wrapper_def_hint` and `_local_buf_unroll_hint` to the failing site, and added early-return branch-order hints on `need compare`/`need below`.
   **Prediction:** `zstd_frame_decode` strict passes rise from Crucible 8's `2/12` (`16.7%`) to `>= 4/12` (`>= 33.3%`).

3. **H3 (`x25519` first-ever Crucible evaluation on constant-time RFC 7748 elliptic-curve cryptography):**
   First live Crucible run of `x25519` (`x25519_scalarmult(out, scalar, sn, u_in, un)` — 255-step Montgomery ladder mod `p = 2^255 - 19`, 5x51-bit prime-field arithmetic, Fermat prime-field inversion `z^(2^255 - 21)`, full trace exclusion `trace depends on sn, un`, validated natively against 26 RFC 7748 Section 5.2/6.1 test vectors, DH key agreement, low-order points, and bit-255 clearing).
   **Prediction:** at least one fast model achieves a dual-verified + real-silicon strict pass (`>= 1/12`) on `x25519`, and surviving failure transcripts identify the concrete next language, prover, or library bottleneck on large constant-time public-key arithmetic.

## 2. Experimental Matrix and Budget Ceiling

| Dimension | Value |
|---|---|
| Models (3) | `openai/gpt-6.2-astra` (`effort="medium"`), `openai/gpt-6.2-sol` (`effort="medium"`), `qwen/qwen4-max` (`effort="none"`) |
| Tasks (3) | `zstd_compressed_block`, `zstd_frame_decode`, `x25519` |
| Targets (2) | `x86_64` (Linux ELF64), `arm64` (Apple Silicon `MAP_JIT`) |
| Experience arms (2) | `exp_prompt` (self-distilled `experience/v3/` injected in prompt), `exp_selfload` (`experience/v3/` loaded by model via `read_file`) |
| Total cells | `3 × 3 × 2 × 2 = 36` |
| Rounds & limits | `max_rounds = 5`, `max_tokens = 32768`, `max_truncations = 2`, `api_timeout = 540 s`, `workers = 12`, `hedge_after = 0` |
| Strict pass gate | Exact 52-char canonical contract ID + `odeverify` (Lean 4) `shown` + `ode-verify2` (Rust) `shown` + native real-silicon test harness `NATIVE_PASS` |
| Spend ceiling | `max_usd = $35.00` (estimated `~$22–$26`; `$56.31` remaining in standing `$800.00` experiment budget) |

**Trial execution policy:** Every cell runs once under `run_suite.py` in deterministic suite order (`tasks × models × targets × arms`). No cell is retried after seeing outcomes, no task or model is dropped or added after launch, and fetched `results-crucible9-zstd-x25519-c214.{json,md}` files are committed with zero edits. Experience packs in `paper/EXPERIMENTS/experience/v3/` contain only warmup tasks (`utf8_valid`, `der_valid`, `blake3_compress_4way`, `sha512`), guaranteeing zero leakage onto `zstd_compressed_block`, `zstd_frame_decode`, or `x25519`.

## 3. Reference Control Verification (`--dry-run` on Both Architectures)

All 6 reference controls (`3 tasks × 2 targets`) passed dual verification and native execution with `ODE_PROOF_CACHE=0` before any paid API call:

| Task | Target | Canonical Contract ID | Functions | `odeverify` (Lean 4) | `ode-verify2` (Rust) | Native Silicon |
|---|---|---|---|---|---|---|
| `zstd_compressed_block` | `x86_64` | `vay2j6pm455dnflzmkzrf7eyzkgpoyes7nhuivbkp65s4qjnplwq` | 50 | `shown` | `shown` | `NATIVE_PASS 53/53` (Linux x86-64) |
| `zstd_compressed_block` | `arm64` | `vay2j6pm455dnflzmkzrf7eyzkgpoyes7nhuivbkp65s4qjnplwq` | 50 | `shown` | `shown` | `NATIVE_PASS 53/53` (Apple Silicon `MAP_JIT`) |
| `zstd_frame_decode` | `x86_64` | `iuieauv65bc56w73vtmdy7wup2um5p46t2yszzu66z3ivzghmpdq` | 22 | `shown` | `shown` | `NATIVE_PASS 50/50` (Linux x86-64) |
| `zstd_frame_decode` | `arm64` | `iuieauv65bc56w73vtmdy7wup2um5p46t2yszzu66z3ivzghmpdq` | 22 | `shown` | `shown` | `NATIVE_PASS 50/50` (Apple Silicon `MAP_JIT`) |
| `x25519` | `x86_64` | `nmkgiu2lasplc7ef2l545emhcen6qejkku4zbm4phzh32wweto5q` | 40 | `shown` | `shown` | `NATIVE_PASS 26/26` (Linux x86-64) |
| `x25519` | `arm64` | `nmkgiu2lasplc7ef2l545emhcen6qejkku4zbm4phzh32wweto5q` | 40 | `shown` | `shown` | `NATIVE_PASS 26/26` (Apple Silicon `MAP_JIT`) |

## 4. Pinned BLAKE3-256 Digests

```
45951ca465f71ff5c317634bc33fbbf0dc372ebced207a8909015deb4950174f  docs/QUICKSTART.md
8c6955baca6ab798284b6a99507db9fafa69c32a4c53eed84143205617c4e5db  paper/EXPERIMENTS/run_suite.py
4fd92539c6595f560b62a9e610b341aaadf21aa138a3799d9e5b523889f6545d  paper/EXPERIMENTS/suites/crucible9-zstd-x25519-c214.json
3b06089988cb2e02be8d409dc4e5f778c01d3294380156ece7a4b926d01e8e28  paper/EXPERIMENTS/experience/v3/gpt-6.2-astra.json
5acaf97c4b44e5ec4302e03b425c124d6c23b1f7f3706eb8e530c7472f2b8541  paper/EXPERIMENTS/experience/v3/gpt-6.2-sol.json
a23abef68bfb3be57c24d3392a78e7007beb8b47c61bc26b794a0528b3438b01  paper/EXPERIMENTS/experience/v3/qwen4-max.json
3a97f0c740d6e053f897be54ce4cf2cd5a85dbf428677df3cbe9d26b9d55c12e  paper/EXPERIMENTS/tasks/zstd_compressed_block.json
c333f4011081d884304901fa6cb2336182218c3ed5c4d4c8d040fefe7610048c  paper/EXPERIMENTS/tasks/zstd_compressed_block_spec.ode
8ae865e8893827dd313750c8e893c1f11a8896025e65289ac527adc8c51ebc96  paper/EXPERIMENTS/tasks/zstd_compressed_block_reference.ode
d0a3ba97167325f3911a318ff829ecd38cab873adde763de18cd9e27acfd724e  paper/EXPERIMENTS/tasks/zstd_compressed_block_native.c
6313a6efce98cfaa98873c6496e8674a105c6b80cdc351411d37414b7b7e81d5  paper/EXPERIMENTS/tasks/zstd_seq_tables_spec.ode
1889896f94cdf090626409eec918ae79dfd802f4f4ed88063f5a9d8fa704cec1  paper/EXPERIMENTS/tasks/zstd_seq_tables.ode
5ba13967d6980a5c662648a6a2244b892db360b7bdef4e96fb53fbaf30dfac11  paper/EXPERIMENTS/tasks/zstd_frame_decode.json
3c1f466efbe99cf815db3fc0b3be032f029e8ef190f8dcad388709e4ac3dce51  paper/EXPERIMENTS/tasks/zstd_frame_decode_spec.ode
1089d6bbd3af710f8be77a8584b0adb24cb988e3dd37d7ca72b917efac2cd81c  paper/EXPERIMENTS/tasks/zstd_frame_decode_native.c
2479c775f15a9702fc3f157cd2ed6837f614587c11a18754f665133287c2cbba  paper/EXPERIMENTS/tasks/zstd_xxh64_spec.ode
2014d9de96732ae8075bc4eb21919183e6797f5ade91c3412eebda7a2f4ecf31  paper/EXPERIMENTS/tasks/zstd_xxh64_256.ode
2d2be811cbff7985f9f512fcb99dc99002f036d9260b21ca530b988f8cde6a00  paper/EXPERIMENTS/tasks/x25519.json
68a3d5d41c149aa613fe0a15f2544139235eda8d57cc582f8b05d590cb930d0a  paper/EXPERIMENTS/tasks/x25519_spec.ode
5b63854a55c0eb2d90e863860cc7c32414a2275d49c94357348a4b257fb05ba7  paper/EXPERIMENTS/tasks/x25519_reference.ode
7ab97be5489db95279a2881bfbde2aa46cf94f32c2fb3399b5391474de65d130  paper/EXPERIMENTS/tasks/x25519_native.c
deb2b3cb7e8702781b084da2db02bc49e453f189847311487cb352cf3d35dab4  proof-core/.lake/build/bin/odeverify (Linux x86-64)
e56a0f4e7ab58fcacadec053ec2acb606b90af07c9728fd2a66ef118efbc6a5c  proof-core/verify2-rs/target/release/ode-verify2 (Linux x86-64)
d5c0cd1d1f630d573845d989bec60650f940df4af9e0da4b2c31005c8311b345  proof-core/.lake/build/bin/odeverify (macOS arm64)
75d7f8382ec9738ff194fc6dcdbf5a42458aef4e9b27f3cf7d69a0fc1af66cf6  proof-core/verify2-rs/target/release/ode-verify2 (macOS arm64)
```
