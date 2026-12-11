# Pre-Registration: `pilot-c335-ode2-x25519-unlock`

- **Date (UTC):** 2026-12-11
- **Codebase commit:** Commit 335 `34aafc825198a66499588add8a8c12df3e9d6f18` (`main`, pure Ode 2.0)
- **Baseline:** `pilot-c330-ode2-struct-bounds` (`c6a80d0`, `2/12` live strict: `zstd_frame_decode` `gpt-6.2-astra` `arm64` R4 and `x86_64` R5, `$12.60`, `0` truncations, `0` `other`)

## Experimental Design
- **Tasks (3):** `x25519`, `zstd_frame_decode`, `zstd_huffman_literals` (pure Ode 2.0 specs & references)
- **Models (2):** `openai/gpt-6.2-astra`, `openai/gpt-6.2-sol`
- **Targets (2):** `x86_64`, `arm64`
- **Arm (1):** `exp_selfload` (`paper/EXPERIMENTS/experience/v5-ode2/`, live dual-verified `utf8_valid` + `tlv_valid` warmups and field notes)
- **Cells / Rounds:** `3 x 2 x 2 x 1 = 12` cells, `max_rounds = 5`, `--verifier both`, live native execution on Linux x86-64 and Apple Silicon `MAP_JIT`.
- **Expected spend:** `~$12.50` from Standing Experiment Budget (`$427.53` remaining); `$0.03` Fresh-Context Bug Audit on `89e10e9..34aafc8` already completed (`$100.99` remaining in Audit Budget).

## Intervention Since Pilot C330 (Commits 333–335)
1. **Commit 333 (`4ab1d0a`):** Added `goal_elem_fwd` to `proof-core/prove.py` collapsing compiler-generated 1-call goal wrappers (`__ode2_elem_*` / `f1`) under the strict zero-branching `is_fwd` guard (dropping Astra's C330 `x25519 arm64` `z2ae` + `nz` from 804 queries / 40M solver steps / failed to 25 queries / 1.0 s `shown` in both verifiers), and fixed `lang/ode_tool.py` not to double-count the x86-64 8-byte `call` return-address slot when `hl_meta["local_stack"]` already includes it (eliminating false `call/bl stack budget exhausted` diagnostics on x86-64 auto-stack `requires` failures).
2. **Commit 334 (`a5de31e`):** Short-circuited `assumeEq` and `assumeNeq` in Lean (`Core.lean`, `SoundTop.lean`, 55/55 targets, 11/11 verbatim soundness theorems) and Rust (`verify2-rs/src/verify.rs`, 32/32 tests) whenever `a == b` is already plain in `facts` or `a != b` is already recorded in `spec.neq`, eliminating exponential `2^k` path splits on repeated `select(bit == 1, ...)` operations (e.g., `choose` in `x25519` `ladder`).
3. **Commit 335 (`34aafc8`):** Generalized `hasSeqHeld` / `has_seq_held` in Lean (`Core.lean`) and Rust (`verify2-rs/src/expr.rs`) to enter `specGoal` in `symEnsureFilled` whenever any held specification call value is in `s.spec` (not only `.seq`-carrying calls), and fixed `proof-core/prove.py` not to discard opened `spec` states with non-empty `carry_ks`, unlocking Astra's C330 `x25519 x86_64` `mul` and all 12 field-arithmetic helpers verbatim in both verifiers (`203` pytest passed, `3,948` subtests, `6/6` reference controls green).

## Pre-Registered Hypothesis & Falsification Criterion
- **Primary metric:** Strict dual-verified (`odeverify` + `ode-verify2`) + `NATIVE_PASS` cells out of 12.
- **Hypothesis:** Strict passes increase from `2/12` (Pilot C330) to `>= 4/12` (specifically unlocking at least one strict `x25519` pass alongside `zstd_frame_decode`), with `0` `other` categories, `0` output-token truncations, and `0` Lean-vs-Rust parity divergences.
- **Falsification criterion:** If strict passes remain `<= 3/12`, pause live runs and inspect every remaining failure offline before deciding whether to run a full 36-cell Crucible 23.
- **Preflight gate:** Require `6/6` reference controls (`--dry-run --no-ref-cache`) passing both verifiers and real-silicon native execution on both x86-64 and Apple Silicon before spending any live model API dollars.
