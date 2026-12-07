# Proposal: Preserving Local `FrameRun` Across `join`, Multi-Byte `FrameRun` Loads, and Equated-Call Opening in `heldForWith`

## 1. Motivation & Empirical Evidence

Three verifier limitations surfaced independently across multiple coders during RFC 8878 Zstandard development (`proof-core/examples/zstd/zstd_decompress.ode`, `paper/EXPERIMENTS/tasks/zstd_frame_decode_reference.ode`) and Ode Crucible Run 7 (`crucible7-chacha20-zstd-selfload-c203`):

1. **`joinFirst` wipes out local `FrameRun`s (`proof-core/Core.lean:7284`):**
   `joinFirst` currently computes:
   ```lean
   frameRuns := base.frameRuns.filter fun r => s.frameRuns.contains r && !p.isDroppedFrameRun r
   frq := base.q.frq.filter fun r => s.q.frq.contains r && !p.isDroppedRun r.1 r.2
   ```
   Because `base` at function top level is the function's entry state (`base.frameRuns = []` and `base.q.frq = []`), **every** top-level `join` after a callee fills a local stack `buf` (`FrameRun`) silently drops that `FrameRun` and its trace-clean entry from `q.frq`. Six independent implementations hit this limitation: `zstd_decompress.ode` (forced to use a dummy `while _j2 < 1` instead of `join`), `zstd_frame_decode_reference.ode`, and four `gpt-6.2` cells in Crucible Run 7 (`zstd_frame_decode` R3–R5). Removing `join` made `gpt-6.2-astra` `arm64` `exp_prompt` R5's `payload_checksum` verify immediately.

2. **Variable-offset `FrameRun` loads allow only 1-byte reads (`proof-core/Core.lean:1342`):**
   `symLoad` supports `size in {1, 2, 4, 8}` on contract input regions (`.region r o`), but restricts `FrameRun` reads (`symLoadFrameRun`) to `size = 1` (`buf[p]`). Natural `.u16(p)` / `.u32(p)` / `.u64(p)` loads from a callee-filled local `buf` (e.g. `XXH64` reading 8-byte lanes and 4-byte tails from a decoded `buf tmp[256]`) are refused with `"a read that is neither of the frame nor of a run given"`, forcing manual byte-by-byte assembly.

3. **`heldForWith` cannot open a `SFact.same`-equated call (`proof-core/Core.lean:3137`):**
   When `writes out[.. i] = spec.aead_seal(...)` checks a loop body via `seval` -> `heldForWith` (`need held`), `aead_seal_byte` unfolds to `aead_acc_ct(...)`. Even when `s.spec` already holds `SFact.same (aead_acc_ct(...)) (poly_ct_from(..., off, a0, a1, a2, ...))` and `s.facts` holds `off >= mn - an` (so `poly_ct_from(..., off, ...)` immediately evaluates to `a0`), `heldForWith` only permits `t open` on `c` (`aead_acc_ct`) itself, which unfolds to `poly_ct_from(..., 0, ...)` and stalls on `0 >= mn - an`. This blocked both `gpt-6.2-astra` `arm64` `exp_prompt` R5 (line 224) and `x86_64` `exp_prompt` R5 (line 238) on the final `for i in 0..208` output loop of `chacha20_poly1305_seal`.

## 2. Proposed Changes (Lean 4 `Core.lean`, Soundness Proofs, and Rust `verify2-rs`)

### Change A: Scope-bounded `frameRuns` and `q.frq` in `joinFirst`
- Add `svalScoped (nvars : Nat) : SVal → Bool` and `frameRunScoped (nvars : Nat) (fr : FrameRun) : Bool` checking that every linear argument in `fr.args` satisfies `row.coeff.length ≤ nvars` (matching `keptFrameOk` for `s.frame` cells at `Core.lean:7265`).
- In `joinFirst`:
  ```lean
  let frRuns := s.frameRuns.filter fun r => !p.isDroppedFrameRun r && frameRunScoped base.nvars r
  let frq := (placeQuietFrq p s.q.frq).filter fun r => frRuns.any fun fr => fr.off == r.1 && fr.len == r.2
  ```
- Soundness invariant: `arriveCommon` already enforces `first.frameRuns.all (fun fr => s.frameRuns.contains fr)` and `first.q.frq.all s.q.frq.contains` on every arriving path, and `frameRunScoped base.nvars` guarantees no branch-local symbolic variable from the first arriving path escapes into `first`.
- Mirror identically in `proof-core/verify2-rs/src/verify.rs` (`join_first`) and update `proof-core/SoundVerify.lean` (`joinFirst_ok` / trace preservation).

### Change B: Multi-byte (`size in {2, 4, 8}`) loads in `symLoadFrameRun`
- Generalize `symLoadFrameRun (s : Sym) (addr : Row) (size : Nat)` to accept `size ∈ {1, 2, 4, 8}` (matching `readBytes` on `.region`):
  - Check `idx >= 0` and `idx + size - 1 < fr.len` via `entail s.facts`.
  - For each byte offset `k ∈ 0..size-1`, obtain `(b_k, s)` via `holdCallRow s (fr.callAt (idx + k)) (some 256)` and assemble the little-endian sum `∑_{k=0}^{size-1} 2^(8k) * b_k`.
  - Note `q.frq` trace-clean check in `symLoad` (`SoundTrace.lean`): check that the full `[off, off + size)` byte span lies inside a clean interval `(fr_off, fr_len) ∈ s.q.frq` (exact same `entail` check as single-byte `size = 1` with `idx + size <= fr_len`).
- Update `proof-core/Core.lean:1342`, `proof-core/SoundStep.lean`, `proof-core/SoundTrace.lean`, and `proof-core/verify2-rs/src/step.rs`.

### Change C: Opening a `SFact.same`-reachable call in `heldForWith`
- Extend `heldForWith` with one proof tag `open_eq K`:
  - Look up the `K`-th call `c'` in `reach s.spec (s.spec.length + 1) [c]`.
  - Call `deeper s c'`; if `knownValue s'.spec c'` yields `some v`, return `(v, s')` (valid because `c` and `c'` are provably equal via `SFact.same` reachability in `s.spec`, proven in `SoundSpec.lean` via `reach_spec_eq`).
- Teach `proof-core/prove.py` to try `t open_eq K` only when `reach` contains an open call whose guard collapses immediately to a scalar value.
- Mirror identically in `proof-core/verify2-rs/src/expr.rs` (`held_for_with`).

## 3. Meter Impact & Verification Plan
- **Meter 1 (`paper/ODE.pdf`):** No new user-facing syntax; removes three implicit restrictions (shrinking caveats in `docs/QUICKSTART.md` and `lang/ode_tool.py`).
- **Meter 2 (`Core.lean`):** Estimated `+35` lines across `Core.lean`, standard axioms only (`[propext, Classical.choice, Quot.sound]`), zero proof gaps or heartbeat overrides, all 11 top-level theorems in `proof-core/test_sound.py` preserved verbatim, full Rust `verify2-rs` parity, and causal fault-kill tests across `x86_64` and `arm64`.
- **Status:** Implemented (`dc8b68ae`, with Wirth and audit refinements in the follow-up commit).
