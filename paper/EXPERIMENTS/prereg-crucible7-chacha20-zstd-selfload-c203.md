# Pre-Registration: `crucible7-chacha20-zstd-selfload-c203` (Ode Crucible Run 7)

- **Run ID:** `crucible7-chacha20-zstd-selfload-c203`
- **Protocol:** Step 3 of *The Ode Crucible* (`paper/EXPERIMENTS/CRUCIBLE-LOOP.md`), following Crucible Run 6 (`crucible6-chacha20-poly1305-selfload-c196`, `0/12`, `$9.17`), Run 6 Step 4–8 fixes (Commit `3c35c10d`: `StackDeclStmt` inside `inline fn`, `inline fn` comma-split & `disjoint` diagnostics, `requires buf = spec` diagnostic, expanded `too_many_deep` & `writes` alignment hints), Commit `e1873c70` (`SMarks.frq` trace-clean local stack buffers), Commit `9e9ac2cb` (`2.48x` faster `odeverify` + Meter 2 `Core.lean` shrink), Commit `36a9ef89` (Stage 19 Ode-in-Ode Verifier), and Step 1–2 zero-history fresh-context audits across `3c35c10d..36a9ef89` (`6` parallel audits, `$0.9403`, zero soundness or Lean-vs-Rust parity bugs) + Commit `394dd427` (isolated per-call `Spec` in `lang/refute_conc.py`, explicit `FuelExhausted` skip handling, and Table 5 / `QUICKSTART.md` alignment).
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible7-chacha20-zstd-selfload-c203.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible6-chacha20-poly1305-selfload-c196.json` (`0/12` strict passes on `chacha20_poly1305`)
- **Hypotheses:**
  1. **Paired causal test on `chacha20_poly1305` (Commits `3c35c10d`, `e1873c70`, `9e9ac2cb`, `394dd427`):** Supporting `StackDeclStmt` inside `inline fn`, eliminating silent comma-dropped `inline fn` preconditions, adding trace-clean local `buf` tracking (`SMarks.frq`), and improving `requires buf = spec` / `writes` alignment diagnostics remove the primary Run 6 failure modes (`inline fn` buffer rejections and trace-clean local-scratch friction), raising strict dual-verified + native-passing solutions on `chacha20_poly1305` above `0/12` and reducing repeated diagnostic stalls.
  2. **First live Crucible benchmark on RFC 8878 Zstandard frame decoding (`zstd_frame_decode`):** A realistic non-cryptographic data-dependent parser/decoder (`trace depends on src, sn`, skippable frames, variable-length frame header, multi-block Raw/RLE loop, optional 32-bit XXH64 checksum via imported `zstd_xxh64_256.ode`, 256-byte zero-padded output or `257` error sentinel) tests fast models on a new problem family (framing, error paths, multi-block loops, and module reuse by BLAKE3 hash), establishing a fresh baseline (`>= 2/12` strict passes expected across both ISAs).
  3. **Faster verification + prompt-vs-self-load comparison:** Commit `9e9ac2cb`'s `2.48x` `odeverify` speedup keeps total verification overhead low even on multi-function parsers and AEAD pipelines while preserving exact parity between `odeverify` and `ode-verify2` (`0` mismatches) across both `exp_prompt` and `exp_selfload` arms.
- **Matrix (24 cells total):**
  - **Tasks (2):**
    1. `chacha20_poly1305` (RFC 8439 AEAD seal, constant-time `trace depends on mn, an, knn`, CID `q4k5s32h34cph25g54m6bmsf6o2x3vnhu2b462j4xnqyvq4pqrra`)
    2. `zstd_frame_decode` (RFC 8878 Zstandard frame decoder, `trace depends on src, sn`, CID `iuieauv65bc56w73vtmdy7wup2um5p46t2yszzu66z3ivzghmpdq`, importing `zstd_xxh64_256.ode` by BLAKE3 hash `eakntxuwpu5oqb23ytvsdemrqpths72232i4gqjo5pnhul2oz4yq`)
  - **Models (3):** `openai/gpt-6.2-astra` (`effort=medium`), `openai/gpt-6.2-sol` (`effort=medium`), `qwen/qwen4-max` (`effort=none`)
  - **Targets (2):** `x86_64`, `arm64`
  - **Experience arms (2, zero-leakage `experience/v3/` packs):** `exp_prompt`, `exp_selfload`
- **Fixed parameters:** `max_rounds = 5`, `max_truncations = 2`, `max_tokens = 32768`, `effort = medium` (`effort_by_model = {"qwen/qwen4-max": "none"}`), `temperature = 0.2`, `api_timeout = 540`, `hedge_after = 0`, `workers = 12`, `max_usd = 22.00`.
- **Dry-run reference controls (passed on BOTH architectures prior to any paid API call):**
  - `chacha20_poly1305` `x86_64` (Linux x86-64): `ode pack` + `ode audit` `shown`, `verify2`: `shown (52 functions, verify2)`, native: `NATIVE_PASS 54/54`.
  - `chacha20_poly1305` `arm64` (Apple Silicon `MAP_JIT`): `ode pack` + `ode audit` `shown`, `verify2`: `shown (52 functions, verify2)`, native: `NATIVE_PASS 54/54`.
  - `zstd_frame_decode` `x86_64` (Linux x86-64): `ode pack` + `ode audit` `shown`, `verify2`: `shown (22 functions, verify2)`, native: `NATIVE_PASS 50/50`.
  - `zstd_frame_decode` `arm64` (Apple Silicon `MAP_JIT`): `ode pack` + `ode audit` `shown`, `verify2`: `shown (22 functions, verify2)`, native: `NATIVE_PASS 50/50`.
- **Rules:** No retries of failed proofs; no dropping or adding cells after seeing outcomes; dual verification (`odeverify` + `ode-verify2`) + real-silicon native execution on the matching ISA (`x86_64` local on Linux + `arm64` via Apple Silicon relay) required for every strict pass.

## Pinned Artifact Digests (BLAKE3-256 hex, captured from `--dry-run`)
- `arm64/arm64.tab`: `f1daed0fb3ac5c31...`
- `core/x86.tab`: `c74304e52ec1ebe8...`
- `docs/QUICKSTART.md`: `a7f47cc154e1a47f...`
- `paper/EXPERIMENTS/run_suite.py`: `8c6955baca6ab798...`
- `paper/EXPERIMENTS/suites/crucible7-chacha20-zstd-selfload-c203.json`: `294f102a9ac7d521...`
- `paper/EXPERIMENTS/tasks/chacha20_poly1305_spec.ode`: `c27df21e69505495...`
- `paper/EXPERIMENTS/tasks/chacha20_poly1305_native.c`: `0703074c4341cffe...`
- `paper/EXPERIMENTS/tasks/zstd_xxh64_spec.ode`: `2479c775f15a9702...`
- `paper/EXPERIMENTS/tasks/zstd_xxh64_256.ode`: `2014d9de967d3ae8...`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_spec.ode`: `3c1f466efbe99cf8...`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_reference.ode`: `6e871c1fc3579a86...`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_native.c`: `1089d6bbd3af710f...`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode.json`: `abe935a0751ca4a3...`
- `paper/EXPERIMENTS/experience/v3/gpt-6.2-astra.json`: `3b06089988cb2e02...`
- `paper/EXPERIMENTS/experience/v3/gpt-6.2-sol.json`: `5acaf97c4b44e5ec...`
- `paper/EXPERIMENTS/experience/v3/qwen4-max.json`: `a23abef68bfb3be5...`
- `proof-core/.lake/build/bin/odeverify` (Linux x86-64): `6c4d35ef28fd9675...`
- `proof-core/verify2-rs/target/release/ode-verify2` (Linux x86-64): `a173fad5bc5e632d...`
- `proof-core/.lake/build/bin/odeverify` (Apple Silicon arm64): `4d0071cb19a1146e...`
- `proof-core/verify2-rs/target/release/ode-verify2` (Apple Silicon arm64): `4e238e7a04fb1d84...`
- `std/bytes.ode`: `764ca47f8e33075a...`
- `std/chacha20.ode`: `d7318774a9ce5bdc...`
- `std/int.ode`: `ba41efc41e9437b5...`
- `std/poly1305.ode`: `77b71bf37fe8cb86...`
- `std/vec.ode`: `fe5e2cbf31f4e47c...`
