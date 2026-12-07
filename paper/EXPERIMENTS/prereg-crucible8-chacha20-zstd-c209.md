# Pre-Registration: `crucible8-chacha20-zstd-c209` (Ode Crucible Run 8)

- **Date (UTC):** 2026-12-07 18:55 UTC
- **Run ID:** `crucible8-chacha20-zstd-c209`
- **Preset:** `paper/EXPERIMENTS/suites/crucible8-chacha20-zstd-c209.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible7-chacha20-zstd-selfload-c203.json` (Crucible 7: 13/24 strict passes = 54.2%, `$15.13`; `chacha20_poly1305` 1/12, `zstd_frame_decode` 12/12)
- **Toolchain revision under test:** `633b6cd0194b7b8cb6793e92c17867eab88efc1a` (Commit 209) + this commit (Commit 210: `zstd_compressed_block` task & Crucible 8 pre-registration; zero verifier/compiler/prover edits after Commit 209)
- **Process:** Steps 1–11 of `paper/EXPERIMENTS/CRUCIBLE-LOOP.md` (Steps 1–2 completed via 6-job zero-history fresh-context bug + Two-Way Wirth audit and fixed in Commit 209)

## 1. Purpose and Pre-Registered Hypotheses

Crucible Run 8 evaluates three things in a single paired design:

1. **H1 (`chacha20_poly1305` causal improvement from Commits 208–209):**
   Commits 208 (`dc8b68ae`) and 209 (`633b6cd0`) implemented all three verifier/prover changes from `paper/PROPOSALS/framerun-join-and-multibyte.md`:
   - Change A: `join` preserves scope-bounded `FrameRun` entries and `q.frq` trace marks across control-flow merges.
   - Change B: `FrameRun` loads support widths `1, 2, 4, 8` bytes with full-span `[off, off + size)` trace checks and width-aware dispatch (`coversFrameRun`/`pickFrameRun`).
   - Change C: `t open_eq K` opens `SFact.same`-reachable calls in `heldForWith` (unified with `t open`), enabling `writes out[.. i]` verification after loop exits.
   Offline replay on Crucible 7 artifacts already turned 3/4 `gpt-6.2-astra` `chacha20_poly1305` Round-5 refusals into dual-verified `shown`. **Prediction:** `chacha20_poly1305` strict pass rate rises from Crucible 7's `1/12` (`8.3%`) to `>= 4/12` (`>= 33%`), with `gpt-6.2-astra` converting `chacha20_poly1305` on both ISAs.

2. **H2 (`zstd_frame_decode` non-regression):**
   Crucible 7 achieved `12/12` (`100%`) strict passes on `zstd_frame_decode` across all 3 models, both ISAs, and both arms. **Prediction:** `zstd_frame_decode` stays `>= 11/12` (`>= 91.7%`).

3. **H3 (`zstd_compressed_block` frontier evaluation on real-world RFC 8878 compressed blocks):**
   New task `zstd_compressed_block` specifies RFC 8878 Compressed Block decoding (Raw/RLE literals, Predefined/RLE FSE sequences, backward bitstream, `Repeat_Offset_1/2/3` including `ll == 0` rotation and `rep1 - 1`, and overlapping LZ77 match execution with dictionary history `hist`), validated natively against 15 genuine `/usr/bin/zstd` (`-1`, `-3`, and `-1 -D` raw dictionary) compressed blocks plus 15 handcrafted edge cases and 23 malformed error cases (53/53 native tests on both Linux x86-64 and Apple Silicon `MAP_JIT`). Models may compose the hash-pinned verified sequence-tables library `zstd_seq_tables.ode`. **Prediction:** at least one fast model achieves a dual-verified + native strict pass (`>= 1/12`) on `zstd_compressed_block`, and failure modes directly identify the next language/verifier bottleneck on real-world compression code.

## 2. Experimental Matrix and Budget Ceiling

| Dimension | Value |
|---|---|
| Models (3) | `openai/gpt-6.2-astra` (`effort="medium"`), `openai/gpt-6.2-sol` (`effort="medium"`), `qwen/qwen4-max` (`effort="none"`) |
| Tasks (3) | `chacha20_poly1305`, `zstd_frame_decode`, `zstd_compressed_block` |
| Targets (2) | `x86_64` (Linux ELF64), `arm64` (Apple Silicon `MAP_JIT`) |
| Experience arms (2) | `exp_prompt` (self-distilled `experience/v3/` injected in prompt), `exp_selfload` (`experience/v3/` loaded by model via `read_file`) |
| Total cells | `3 × 3 × 2 × 2 = 36` |
| Rounds & limits | `max_rounds = 5`, `max_tokens = 32768`, `max_truncations = 2`, `api_timeout = 540 s`, `workers = 12`, `hedge_after = 0` |
| Strict pass gate | Exact 52-char canonical contract ID + `odeverify` (Lean 4) `shown` + `ode-verify2` (Rust) `shown` + native real-silicon test harness `NATIVE_PASS` |
| Spend ceiling | `max_usd = $35.00` (estimated `~$22–$26`; `$79.76` remaining in standing `$800.00` experiment budget) |

**Trial execution policy:** Every cell runs once under `run_suite.py` in deterministic suite order (`tasks × models × targets × arms`). No cell is retried after seeing outcomes, no task or model is dropped or added after launch, and fetched `results-crucible8-chacha20-zstd-c209.{json,md}` files are committed with zero edits.

## 3. Reference Control Verification (`--dry-run` on Both Architectures)

All 6 reference controls (`3 tasks × 2 targets`) passed dual verification and native execution before any paid API call:

| Task | Target | Canonical Contract ID | Functions | `odeverify` (Lean 4) | `ode-verify2` (Rust) | Native Silicon |
|---|---|---|---|---|---|---|
| `chacha20_poly1305` | `x86_64` | `ieesgafm626ueshdssk7gob2flkw7agbb6ay3hvfogjbp5ckau4q` | 52 | `shown` | `shown` | `NATIVE_PASS 54/54` (Linux x86-64) |
| `chacha20_poly1305` | `arm64` | `ieesgafm626ueshdssk7gob2flkw7agbb6ay3hvfogjbp5ckau4q` | 52 | `shown` | `shown` | `NATIVE_PASS 54/54` (Apple Silicon `MAP_JIT`) |
| `zstd_frame_decode` | `x86_64` | `iuieauv65bc56w73vtmdy7wup2um5p46t2yszzu66z3ivzghmpdq` | 22 | `shown` | `shown` | `NATIVE_PASS 50/50` (Linux x86-64) |
| `zstd_frame_decode` | `arm64` | `iuieauv65bc56w73vtmdy7wup2um5p46t2yszzu66z3ivzghmpdq` | 22 | `shown` | `shown` | `NATIVE_PASS 50/50` (Apple Silicon `MAP_JIT`) |
| `zstd_compressed_block` | `x86_64` | `vay2j6pm455dnflzmkzrf7eyzkgpoyes7nhuivbkp65s4qjnplwq` | 50 | `shown` | `shown` | `NATIVE_PASS 53/53` (Linux x86-64) |
| `zstd_compressed_block` | `arm64` | `vay2j6pm455dnflzmkzrf7eyzkgpoyes7nhuivbkp65s4qjnplwq` | 50 | `shown` | `shown` | `NATIVE_PASS 53/53` (Apple Silicon `MAP_JIT`) |

## 4. Pinned BLAKE3-256 Digests

```
efb0e1d4fad2c6d4d51a3cfd4db61cbed0c97206b3b32c2219f9f46275cf0b99  docs/QUICKSTART.md
8c6955baca6ab798284b6a99507db9fafa69c32a4c53eed84143205617c4e5db  paper/EXPERIMENTS/run_suite.py
876157361452e59df1d282608eade3d4bf84d7c4a96ad2f6aa4d8320518d9702  paper/EXPERIMENTS/suites/crucible8-chacha20-zstd-c209.json
3b06089988cb2e02be8d409dc4e5f778c01d3294380156ece7a4b926d01e8e28  paper/EXPERIMENTS/experience/v3/gpt-6.2-astra.json
5acaf97c4b44e5ec4302e03b425c124d6c23b1f7f3706eb8e530c7472f2b8541  paper/EXPERIMENTS/experience/v3/gpt-6.2-sol.json
a23abef68bfb3be57c24d3392a78e7007beb8b47c61bc26b794a0528b3438b01  paper/EXPERIMENTS/experience/v3/qwen4-max.json
16b53a231f32f506278e066912d9ad03424c244d91fcf6916d72a687fe2b2e11  paper/EXPERIMENTS/tasks/chacha20_poly1305.json
c27df21e69505495803fd5a7d4956b611b2a9feec2dfa7e6a0e2368909719dd5  paper/EXPERIMENTS/tasks/chacha20_poly1305_spec.ode
0703074c4341cffed83cdf756c1ddd97a4bd18017fdc0abc8cb1ec6258613f34  paper/EXPERIMENTS/tasks/chacha20_poly1305_native.c
5ba13967d6980a5c662648a6a2244b892db360b7bdef4e96fb53fbaf30dfac11  paper/EXPERIMENTS/tasks/zstd_frame_decode.json
3c1f466efbe99cf815db3fc0b3be032f029e8ef190f8dcad388709e4ac3dce51  paper/EXPERIMENTS/tasks/zstd_frame_decode_spec.ode
1089d6bbd3af710f8be77a8584b0adb24cb988e3dd37d7ca72b917efac2cd81c  paper/EXPERIMENTS/tasks/zstd_frame_decode_native.c
3a97f0c740d6e053f897be54ce4cf2cd5a85dbf428677df3cbe9d26b9d55c12e  paper/EXPERIMENTS/tasks/zstd_compressed_block.json
c333f4011081d884304901fa6cb2336182218c3ed5c4d4c8d040fefe7610048c  paper/EXPERIMENTS/tasks/zstd_compressed_block_spec.ode
8ae865e8893827dd313750c8e893c1f11a8896025e65289ac527adc8c51ebc96  paper/EXPERIMENTS/tasks/zstd_compressed_block_reference.ode
d0a3ba97167325f3911a318ff829ecd38cab873adde763de18cd9e27acfd724e  paper/EXPERIMENTS/tasks/zstd_compressed_block_native.c
6313a6efce98cfaa98873c6496e8674a105c6b80cdc351411d37414b7b7e81d5  paper/EXPERIMENTS/tasks/zstd_seq_tables_spec.ode
1889896f94cdf090626409eec918ae79dfd802f4f4ed88063f5a9d8fa704cec1  paper/EXPERIMENTS/tasks/zstd_seq_tables.ode
deb2b3cb7e8702781b084da2db02bc49e453f189847311487cb352cf3d35dab4  proof-core/.lake/build/bin/odeverify (Linux x86-64)
e56a0f4e7ab58fcacadec053ec2acb606b90af07c9728fd2a66ef118efbc6a5c  proof-core/verify2-rs/target/release/ode-verify2 (Linux x86-64)
d5c0cd1d1f630d573845d989bec60650f940df4af9e0da4b2c31005c8311b345  proof-core/.lake/build/bin/odeverify (macOS arm64)
75d7f8382ec9738ff194fc6dcdbf5a42458aef4e9b27f3cf7d69a0fc1af66cf6  proof-core/verify2-rs/target/release/ode-verify2 (macOS arm64)
```
