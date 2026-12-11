# Pre-Registration: `pilot-c325-ode2-tighten-diag`

- **Date (UTC):** 2026-12-11
- **Codebase commit:** Commit 325 `0ea948c8294b7dc1a2d5d7f5bc9e44d035f45af7` (`main`, pure Ode 2.0)
- **Baseline:** `pilot-c318-ode2-v5-verified-warmup` (`eb6f6ec`, `1/12` live strict: `zstd_frame_decode` `gpt-6.2-astra` `arm64`, `$12.02`, `542.4 s`, `0` truncations, `3` `other`)

## Experimental Design
- **Tasks (3):** `x25519`, `zstd_frame_decode`, `zstd_huffman_literals` (pure Ode 2.0 specs & references)
- **Models (2):** `openai/gpt-6.2-astra`, `openai/gpt-6.2-sol`
- **Targets (2):** `x86_64`, `arm64`
- **Arm (1):** `exp_selfload` (`paper/EXPERIMENTS/experience/v5-ode2/`, live dual-verified `utf8_valid` + `tlv_valid` warmups and updated field notes)
- **Cells / Rounds:** `3 x 2 x 2 x 1 = 12` cells, `max_rounds = 5`, `--verifier both`, live native execution on Linux x86-64 and Apple Silicon `MAP_JIT`.
- **Expected spend:** `~$12` from Standing Experiment Budget (`$452.09` remaining); `$0.00` Fresh-Context Audit Budget spend.

## Intervention Since Pilot C318 (Commits 321–325)
1. **Commit 321 (`86f62bf`):** Spec `x.u64`/`x.u32`/`x.u16` rewriting, inline `le_bytes(eb, [e0, ...])` list-literal lifting, bare struct capability `addr_taken` tracking, and `run_suite.py` classification eliminating all 3 `other` categories from C318.
2. **Commit 322 (`60df35c`):** Evaluate compound `BinOp` RHS before stack-slot `Var`/`Num` LHS on commutative scalar ops (fixing x86-64 3-register scratch pressure on `frame(x86_64)` struct expressions), plus early compile-time diagnostics for `>1 &out` parameters on callable `fn`s and non-scalarized local buffers/structs named in `invariant`.
3. **Commit 323 (`401f967`):** Machine-checked `ArmAgree.agree_mul_rrr` (`76/76` AArch64 table agreement in Lean 4; real silicon cross-checks on both ISAs).
4. **Commit 324 (`0c19678`):** Integer-GCD branch tightening (`tightenRow` / `primNeqRow`) across Lean 4 (`Core.lean` + `Sound*.lean`, all 11 theorems verbatim), Rust `verify2-rs` (`31/31`), and `prove.py`, making shifted bitmask branches (`if (d & 8) != 0`, `if (d & 4) == 0`, `if (d & 240) >= 32`) resolve with zero `t carry` overhead (verified offline on Sol's 6-fn C318 `parse_header`).
5. **Commit 325 (`0ea948c`):** Fixed `prove.py` `best_last` clobbering across `need spec` backtracking so downstream arithmetic failures are never masked by shallower inner spec dead ends (verified offline on Astra's C318 `zstd_huffman_literals` `ranks`), plus refreshed `v5-ode2` field notes.

## Pre-Registered Hypothesis & Falsification Criterion
- **Primary metric:** Strict dual-verified (`odeverify` + `ode-verify2`) + `NATIVE_PASS` cells out of 12.
- **Hypothesis:** Strict passes increase from `1/12` (Pilot C318) to `>= 3/12`, with `0` `other` categories, `0` output-token truncations, and `0` Lean-vs-Rust parity divergences.
- **Falsification criterion:** If strict passes remain `<= 2/12`, pause live runs and perform zero-API-spend offline RCA on every remaining near-miss before launching a full 36-cell Crucible 23.
- **Preflight gate:** Require `6/6` reference controls (`--dry-run --no-ref-cache`) passing both verifiers and real-silicon native execution before spending any live model API dollars.
