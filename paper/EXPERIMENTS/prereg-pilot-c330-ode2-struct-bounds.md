# Pre-Registration: `pilot-c330-ode2-struct-bounds`

- **Date (UTC):** 2026-12-11
- **Codebase commit:** Commit 330 `78b2f4027aab3276f2f2545c7ab3463a0684a07f` (`main`, pure Ode 2.0)
- **Baseline:** `pilot-c325-ode2-tighten-diag` (`17f32c1`, `0/12` live strict, `$11.96`, `550.2 s`, `0` truncations, `0` `other`; prior best Ode 2.0 pilot `pilot-c318`: `1/12` strict)

## Experimental Design
- **Tasks (3):** `x25519`, `zstd_frame_decode`, `zstd_huffman_literals` (pure Ode 2.0 specs & references)
- **Models (2):** `openai/gpt-6.2-astra`, `openai/gpt-6.2-sol`
- **Targets (2):** `x86_64`, `arm64`
- **Arm (1):** `exp_selfload` (`paper/EXPERIMENTS/experience/v5-ode2/`, live dual-verified `utf8_valid` + `tlv_valid` warmups and updated field notes covering refined `&out Struct` / `&Struct` field bounds)
- **Cells / Rounds:** `3 x 2 x 2 x 1 = 12` cells, `max_rounds = 5`, `--verifier both`, live native execution on Linux x86-64 and Apple Silicon `MAP_JIT`.
- **Expected spend:** `~$12` from Standing Experiment Budget (`$440.13` remaining); `$0.00` additional Fresh-Context Audit Budget spend (fresh-context audit of `9a8e1e4..679acb2` already completed for `$0.83`; `$101.02` remaining).

## Intervention Since Pilot C325 (Commits 328–330)
1. **Commit 328 (`b50053a`):** Symmetric `outBounds` (`outbelow`) and `regBounds` (`rbelow`) across Lean 4 (`Contract.lean`, `Reader.lean`, `Core.lean`, `ProveMain.lean`, `Sound*.lean` — all 55 targets built and all 11 top-level theorems in `test_sound.py` strictly verbatim under standard axioms only), Rust `verify2-rs`, `statement.py`, `ode2_ocl.py`, `ode2_lower.py`, and `refute_conc.py`. Preserves `<0..B>` field refinements and explicit `out.f < B` / `p.f < B` bounds across both `&out Struct` and `&Struct` call boundaries (including indexed `struct Fe[B: nat]`), directly fixing the three C325 failure boundaries (`Astra x25519 arm64` R5 line 89, `Astra zstd_frame_decode arm64` R5 line 389, `Sol x25519 arm64` R5 line 196).
2. **Commit 329 (`679acb2`):** Fixed `prove.py:derive_divmod` quotient-explosion bug (raised Step 1 bound-propagation iteration cap `16 -> 32` and selected minimum `other_mult` in Step 2 unit-coefficient substitution so 5-limb 51-bit carry chains storing `&out Five` with `w4: u64<0..=B>` prove cleanly in 2 Farkas steps and cut full pytest time `-28%` from `17.95 s -> 12.98 s`), and updated `docs/QUICKSTART.md` (`3,402 / 3,481` words) and `v5-ode2` field notes.
3. **Commit 330 (`78b2f40`):** Landed all four defects caught by the fresh-context bug + Wirth audit (`9a8e1e4..679acb2`, `$0.83`): refuse unknown run names and past-end offsets on `outbelow`/`rbelow` in both Lean and Rust, guard all Rust offset arithmetic with `usize::try_from` + `checked_add`, collapse duplicated bound lowering into shared helpers, scale typed array indexing `p[idx]` by element width, and reject out-of-range or non-positive bounds at lowering/OCL time (`32/32` Rust tests, `200` pytest passed, `3,948` subtests).

## Pre-Registered Hypothesis & Falsification Criterion
- **Primary metric:** Strict dual-verified (`odeverify` + `ode-verify2`) + `NATIVE_PASS` cells out of 12.
- **Hypothesis:** Strict passes increase from `0/12` (Pilot C325) / `1/12` (Pilot C318) to `>= 3/12`, with `0` `other` categories, `0` output-token truncations, and `0` Lean-vs-Rust parity divergences.
- **Falsification criterion:** If strict passes remain `<= 2/12`, pause live runs and perform zero-API-spend offline RCA on every remaining near-miss before launching a full 36-cell Crucible 23.
- **Preflight gate:** Require `6/6` reference controls (`--dry-run --no-ref-cache`) passing both verifiers and real-silicon native execution before spending any live model API dollars.
