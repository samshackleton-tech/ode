# Proposal: Checked Projection Bounds and Fixed-Layout Proof Reuse

**Status:** Option A implemented in prover & advice (`M1 = 0, M2 = 0`; zero changes to `Core.lean` or `verify2-rs`). Option B remains deferred pending need for scalar-only return projections.
**Target modules (Option A):** `proof-core/Advice.lean` (`specMetaFor`), `proof-core/prove.py` (`derive_divmod`, `Prover.solve`), `lang/test_buf_word_reuse.py`.

## Motivation

Crucible 11 surfaced two closely related contract-boundary friction patterns across real-world crypto and codec tasks:

1. **Packed-return projection bounds (`arith_need_entail_5bc0dff8`):** In `zstd_frame_decode` (Astra `arm64` prompt R5), a helper returned a bit-packed scalar `pos * 512 + n` (`below ...`) where the low field `n = ret % 512` was bounded by `n <= 256` inside the helper, yet the caller only received the coarse width bound `n < 512` from `% 512` and failed its `returns ... below 258` obligation. Because a helper contract has only one `below K` bound on the full return scalar, callers had to run a separate `walk_length` pass just to recover the tight bound `n < 258`.
2. **Multi-word result recomputation:** Both Crucible 11 passing solutions repeated whole traversals to obtain multiple scalar outputs from a single logical computation:
   - `x25519` (Astra `arm64` prompt R5) invoked the full 255-step Montgomery ladder 32 times and field inversion 16 times per scalar multiplication because each `result_word(i)` helper returned one scalar limb at a time.
   - `zstd_frame_decode` (Astra `x86_64` prompt R5) walked the block chain separately for length bounds, byte materialization, and XXH64 checksum lanes.

## Proposed Options (Ranked by Meter Cost)

### Option A — Same-Language Pilot First (Meter 1: 0, Meter 2: 0)
Before extending the verifier, test whether existing fixed-size local stack buffer contracts (`out: 32 bytes` / `out: 256 bytes` with `ensures out = f(...)` and `buf[i]` / `buf.u64(i)` read-back) already eliminate recomputation in `x25519` (one ladder writing a 40-byte limb state buffer, one inversion writing 32 bytes) and `zstd_frame_decode` (one block-materialization pass feeding both output and checksum lanes). Measure native call counts, instruction counts, proof size, and dual verification time.

### Option B — Checked Return Postcondition Clause (If Option A Needs Scalar Projections)
Allow a helper contract to attach one checked linear postcondition on its return value `result` (e.g. `ensures result % M < B` or a named projection `returns packed(a, b) with b < 258`):
- **Producer obligation:** proved at every `ret` path of the callee via existing `entail`.
- **Caller import:** injected as one linear fact into `s.facts` after `symCallPlain` (matching existing `ret_below` soundness in `Core.lean` and `verify2-rs`).
- **Meter cost:** small (Meter 1: 1 optional contract clause; Meter 2: ~30 lines each in `Core.lean`/`Sound.lean` and `verify2-rs/src/calls.rs`, zero new axioms).

## Recommendation

Execute Option A first on `x25519` and `zstd_frame_decode` to establish a zero-Meter baseline. Only open a formal `Core.lean` PR for Option B if Option A exposes a concrete missing buffer-view or projection rule that cannot be expressed cleanly via existing fixed-size `buf` contracts.

## Option A Empirical Outcome (Zero Verifier Changes: M1 = 0, M2 = 0)

Piloting fixed-size local stack-buffer reuse (`buf tmp[N] align 8` passed to a byte-ensuring helper `ensures out[0..N] = words_bytes(...)` and read back via native `tmp.u64(...)` / `tmp.u32(...)` loads) revealed that `Core.lean` and `verify2-rs` **already** support full multi-word proof reuse without a single verifier change. Three prover-side bottlenecks blocked automatic proof discovery and were fixed solely in `proof-core/Advice.lean` (prover advice, outside Bob's reliance set) and `proof-core/prove.py`:

1. **Goal-relevant wrapper filtering (`Advice.lean` + `prove.py`):** On `need spec`, `odeprove` now emits a 7th column (`nearGoal`, 1 if a held wrapper's value shares a symbolic variable with the current goal row or within one linear-fact hop). `Prover.solve` prioritizes `nearGoal == 1` wrappers, steps through `need held` matches, and tracks opened wrappers by reverse index so a 64-byte (`8`-limb) buffer only opens the exact 8 byte facts relevant to the active word goal.
2. **Nested Euclidean division equivalence (`prove.py` `derive_divmod` Step 1.5):** Matches nested divisions `X = d*q1 + r1`, `X = (k*d)*q2 + r2`, and `q1 = k*q1' + r1'` (`0 <= r1 < d`, `0 <= r2 < k*d`, `0 <= r1' < k`) and emits two standard GCD floor cuts proving `q1' == q2`. Chaining across `2^56 -> 2^48 -> ... -> 2^8` proves `sum(256^j * byte_j) == X` for 32-bit and 64-bit words in milliseconds using existing verifier cut rules.
3. **Matching-linear-form quotient cuts (`prove.py` `derive_divmod` Step 2.5):** Pairs opposite-sign bounds `+S - D*q1 + k1 >= 0` and `-S + D*q2 + k2 >= 0` directly to derive `q2 >= q1` without expanding multi-byte linear forms `S`, closing multi-word modular arithmetic (`w0 +% w1 == (rec_w(10) + rec_w(11)) % 2^64`).

**Verified pattern (`lang/test_buf_word_reuse.py`):**
- Define the byte extractor as a direct 1-level `def` whose top byte omits redundant `% 256` (e.g. `v / 72057594037927936` for `u64`, `v / 16777216` for `u32`).
- Write the words into `out[0..N]` in one helper call (`ensures out[0..N] = bytes_fn(...)`).
- Read back `w0 := tmp.u64(0)`, `w1 := tmp.u64(8)`, ...; for 3+ words, bind each limb once via `place { w0 == f(0); w1 == f(1); ... }` so every limb uses at most 8 of the 32 per-fact spec opens.
- Tested across `x86_64` and `arm64` and verified by both `odeverify` (Lean) and `ode-verify2` (Rust): 2-word direct sum (`0.77 s`), 4-word `u32` reuse (`0.22 s`), full 8-limb (64-byte) `u64` reuse (`3.07 s`), multi-`place` loop reuse (`122` verifier queries), plus negative refusal when claiming a wrong limb index.

### Multi-`place` Prover Speedups and RFC 7748 X25519 Native Benchmark

Applying Option A across a full 255-step RFC 7748 X25519 scalar multiplication (`ladder_out_buf` writing 64 bytes once plus `fe_inv_buf` writing 32 bytes once, eliminating 8x ladder and 4x Fermat inversion recomputation) exposed four general search-order inefficiencies in `proof-core/prove.py` (`Core.lean = +0`, `verify2-rs = +0`):

1. **`_spec_open_order` on `place`-duplicated loop invariants:** Keep connected recursive calls in the goal component (`in_goal == 1, deg >= 2, is_rec == 1`) ahead of isolated `deg == 0` back-edge calls and off-goal `p2`, while keeping interior non-recursive calls (`deg >= 2, is_rec == 0`) after frontier `p1`.
2. **Off-goal pre-collapse guard (`opened == 0`):** Skip off-goal recursive invariants (`is_rec == 1`) in `hyps` (cutting multi-invariant loop queries by 3.5x–14x) and skip non-near-goal `other_wraps` when the active goal already has an openable recursive call.
3. **Newest-first `t carry` without duplicate asks:** Try `carry_ks` newest-first and continue directly via `_solve_from(trial, rep_c, ...)` instead of issuing a second identical `ask(trial)`.
4. **Restart prefix reuse (`seed_proof`):** Preserve `p.last_proof` across `Unkept` / `UnkeptFrame` / `UnkeptVec` restarts (falling back cleanly to an empty proof if the seeded attempt returns `None`, and clearing on `Marked*`), turning quadratic `O(P^2)` multi-`place` restarts into linear `O(P)`.

The table below compares the verified baseline (`paper/EXPERIMENTS/tasks/x25519_reference.ode`) against the Option A stack-buffer implementation on both architectures for the exact same nameless contract (`ode_nmkgiu2lasplc7ef2l545emhcen6qejkku4zbm4phzh32wweto5q`); each row reports single-operation wall time, native RFC 7748 test-vector count (`x25519_native.c`), and both independent verifiers' verdicts (`odeverify` and `ode-verify2`).

| Target | Baseline | Option A (`buf` + `place`) | Speedup | Native RFC 7748 | Verifiers (`odeverify` / `ode-verify2`) |
|---|---|---|---|---|---|
| Linux `x86_64` | `588.726 ms/op` | `18.846 ms/op` | `31.24x` | `NATIVE_PASS 26/26` | `shown` / `shown` (`1.27 s`) |
| macOS `arm64` | `360.051 ms/op` | `11.470 ms/op` | `31.39x` | `NATIVE_PASS 26/26` | `shown` / `shown` (`0.94 s`) |

