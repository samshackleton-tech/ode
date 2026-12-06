# Proposal: Local Stack Buffers as Read-Only Fixed-Size `bytes` Call Arguments

## 1. Motivation

Commit `25ca1f69` (`paper/PROPOSALS/frame-callb-byte-runs.md`) enabled passing a local stack buffer (`buf scratch[64] align 16`) as the writable output of a byte-ensuring call (`cc.chacha20_block(scratch, kn, knn, ctr)`). Word-ensuring calls (`symCallW`, `symCallL`) already allow passing a local stack buffer as a read-only fixed-size byte argument (`.fixed n` via `frameRun`).

However, two call forms still reject a local stack buffer passed as a read-only fixed-size `bytes` argument (`ks: 64 bytes`, `.bytesConst cnt`):

1. **Byte-ensuring calls (`symCallB` / `calleeB`):** e.g. `encrypt_chunk(ct0, msg, mn, an, 0, scratch)` fails with:
   > `a called function is given a run of bytes that is no part of a run of bytes this function was given`
2. **Scalar-returning calls (`symCallPlain` / `calleeEnv`):** e.g. `let r0 := clamp_lo(scratch, 0)` fails with:
   > `a called function is given a run of bytes that is not one this function was given, whole`

Both patterns arose directly in cold-room Crucible Run 4 (`chacha20_poly1305`): a coder naturally writes a keystream block into a local `buf scratch[64]` and then hands `scratch` to a small checked helper function. Lifting this boundary restores clean symmetry across all four call forms (`symCallW`, `symCallL`, `symCallB`, `symCallPlain`) with one minimal extension and no new concepts.

## 2. Design Overview

### 2.1 Unify `FrameArg` into `SVal` (zero added concepts)

Replace `inductive FrameArg` with `Option SVal` (`none` = comprehension index, `some v` = captured argument) and add one pure symbolic value constructor to `SVal`:

```lean
inductive SVal where
  | lin (r : Row)
  | region (k : Nat)
  | slice (k : Nat) (off len : Row)
  | bool (b : Bool)
  | seq (len : Nat) (f : String) (args : List (Option SVal))
```

`FrameRun` becomes `{ off : Int, len : Nat, f : String, args : List (Option SVal) }` (deleting `FrameArg` outright).

**Why `SVal.seq` is pure and needs no invalidation:** `SVal.seq len f args` does not reference live stack memory; it denotes the pure mathematical byte list `[f(args[idx := k]) for k in 0..len]`. Once recorded inside a post-call `SFact.value` (for example, `r0 == otk_r_limb_from_block(.seq 64 "chacha20_byte" [kn, 0, none], 0)`), it remains sound even if the caller later overwrites `scratch` on the stack.

### 2.2 Evaluation of `SVal.seq` in `seval`

Add two small rules in `seval` (mirrored 1-to-1 in `verify2-rs/src/expr.rs`):

- **`len(v)`:** when `v = SVal.seq len _ _`, return `SVal.lin (Lin.const len)`.
- **`v[i]` (`.idx`):** when `v = SVal.seq len f args` and `i = SVal.lin idx`, require `0 ≤ idx` and `idx < len` (via `entail`), and return `.tail ⟨f, args.map (·.getD (.lin idx))⟩` — the exact same comprehension lookup already proved sound for `loadFrameRun`.
- **Passing whole `v` to a user `def`:** works automatically with existing `seval` call reduction; opening the definition substitutes `v` and reduces every `v[i]` cleanly.

### 2.3 Scalar-Returning Calls (`symCallPlain` / `calleeEnv`)

In `calleeEnv` for `(n, .bytesConst cnt) :: args, r :: regs`, when `findRun` and `findRunSlice` both return `none`:

- Check `frameAt s r = some cw` and `s.sp = some sp` with `sp ≤ cw` and `cw + (cnt : Int) ≤ 0`.
- Look up a matching `fr ∈ s.frameRuns` with `fr.off == cw` and `fr.len == cnt`.
- Bind `(n, SVal.seq fr.len fr.f fr.args)` in `env`.

**Soundness:**
- Because `sp ≤ cw` and `cw + cnt ≤ 0`, `[cw, cw + cnt)` lies inside the caller's live stack frame above `sp`, disjoint from the callee's own stack frame (`< sp`).
- Because `symCallPlain` has `c.outs = []` and `c.inouts = []`, the callee writes no caller memory, so all pairwise disjointness preconditions are vacuous.
- By `FrameRun.holds`, every byte `k < cnt` at `s0.reg RSP + cw + k` equals `eval(fr.f(fr.args[idx := k]))`, matching the denotation of `SVal.seq fr.len fr.f fr.args`.

### 2.4 Byte-Ensuring Calls (`symCallB` / `calleeB`)

In `symCallB`:
- Run `callFrameTouch` on `.bytesConst cnt` arguments pointing into the frame (mirroring `symCallW`'s `callFrameTouch` on `.fixed` arguments) so every 4-byte word in `[cw, cw + cnt)` is interned in `s.tab`.
- Pass the resolved call target (`outTarget : Option (Int × Nat)` — `some (cwOut, nOut)` when writing to a frame buffer, `none` when writing to a caller `out` run) into `calleeB`.
- In `calleeB` for `(x, .bytesConst cnt) :: args, r :: regs`, when `regionPart` returns `none`:
  - Check `frameRun s r cnt = some (c, fids)` (enforces `sp ≤ c`, `c + cnt ≤ 0`, `cnt % 8 = 0`, and every 4-byte word in `[c, c + cnt)` known in `s.frameW` or `s.frame` and present in `s.tab`).
  - **Frame disjointness check:** if `outTarget = some (cwOut, nOut)`, require `c + (cnt : Int) ≤ cwOut ∨ cwOut + (nOut : Int) ≤ c`. (When `outTarget = none`, the caller's stack frame is already disjoint from caller `out` runs by `Setting.stackApart`.)
  - Bind `(x, WVal.wbytes fids)` in `env`.

**Chaining `FrameRun` across calls (`frameRunOf`):**
When `callB` writes into a local frame buffer (`encrypt_chunk(ct0, ..., scratch)`) and one of the comprehension arguments is a `Key.words fids` whose source register matched a `fr ∈ s.frameRuns`, `keyToSVal` maps it to `SVal.seq fr.len fr.f fr.args`. As a result, `ct0` also receives a `FrameRun`, allowing callers to read `ct0[i]` directly or pass `ct0` into further helpers.

### 2.5 Trace Policy and Non-Goals

- **Trace policy preserved:** `quietAtCall` already checks all `c.quiet` arguments and clears frame quietness on writes. Passing a local stack buffer into a parameter that may show in the trace remains refused; only parameters kept out of the trace are accepted.
- **Explicit non-goals (keep it minimal):**
  - Variable-length `bytes` parameters (`.bytes len`) are not accepted from local `buf`s; local `buf`s always have a compile-time constant length, so `.bytesConst cnt` is the exact right contract type.
  - Sub-slices of a `FrameRun` passed by offset (`scratch + 16` as `16 bytes`) are deferred unless needed; passing whole `buf`s (`scratch` as `64 bytes`) solves the real composition pattern cleanly.
  - Byte-by-byte `frameB`-only buffers (written without a `callB` comprehension) are not converted into `SVal.seq` in this step; for `symCallB`, any word-known frame buffer (`frameW` / `frame`) works immediately via `frameRun`.

## 3. Verifier Footprint & Verification Plan

- **`proof-core/Core.lean`:** ~55 net lines (replaces `FrameArg` with `Option SVal`, adds `SVal.seq` + `seval` cases + `calleeEnv`/`calleeB` fallback + frame disjointness guard).
- **`proof-core/Sound*.lean`:** complete machine-checked proofs in `SoundState.lean`, `SoundSpec.lean`, `SoundCall.lean`, `SoundCallW.lean`, `SoundTail.lean`; standard axioms only (`[propext, Classical.choice, Quot.sound]`), all 11 top-level theorems in `proof-core/test_sound.py` preserved verbatim.
- **`proof-core/verify2-rs`:** exact 1-to-1 mirror across `state.rs`, `expr.rs`, `calls.rs` (~55 lines).
- **Diagnostics & docs:** narrow the temporary `lang/ode_tool.py` refusal hint (to variable-length or empty frame buffers), update `docs/QUICKSTART.md` and `paper/facts.json` + `paper/ODE.pdf`.
- **Causal tests:** dual-verified (`odeverify` + `ode-verify2`) x86-64 and arm64 tests covering (1) `callB` → `symCallPlain(scratch)`, (2) `callB` → `symCallB(ct0, ..., scratch)` + chained read `ct0[i]`, (3) negative aliasing test refusing `symCallB(scratch, ..., scratch)` on overlapping local `buf`, (4) post-overwrite soundness check (`clamp_lo(scratch)` remains valid after `scratch` is overwritten), plus isolated clean-copy fault kills on both Lean and Rust.
