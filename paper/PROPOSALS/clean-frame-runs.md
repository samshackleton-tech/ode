# Proposal: Trace-Clean Local Stack Buffers (`SMarks.frq`)

## 1. Motivation

Proposals `frame-callb-byte-runs.md` and `frame-call-read-arg.md` made it possible to allocate a local stack buffer (`buf scratch[N] align 16`), fill it with a byte-ensuring helper call (`helper(scratch, ...)`), read bytes `scratch[i]` directly, and pass `scratch` as a read-only fixed-size `bytes` argument to subsequent helpers.

Those changes were designed around constant-time cryptographic routines where the bytes inside `scratch` (such as a ChaCha20 keystream block) are kept out of the trace. In non-cryptographic systems code — decompressors (RFC 8878 Zstandard, LZ4, Deflate), parsers, bytecode verifiers, and table builders — the caller's entire input is allowed to show in the trace, and the local stack buffer holds a decoded table or intermediate byte stream (such as an FSE decoding table, a Huffman table, or decoded literals) whose bytes must drive branches and dynamic lookups.

Currently, `SMarks` tracks scalar registers (`regq`), flags (`zq`, `cq`), and constant-offset 8-byte stack slots written directly by the caller (`fq`) that are not marked, but discards trace cleanliness for every frame byte range written by a callee (`quietAtCall` clears `fq` on `outs`, `postCallMarks` marks all `c.inOut` bytes, `publicLoad` only checks 8-byte `fq` slots, and `runClean` only checks entry read-only regions). As a result, a function like `zstd_fse_build_table` — whose contract allows every input (`norm`, `al`) to show in the trace — is refused when it fills `buf syms[512]` via `zstd_fse_build_syms(syms, norm, al)` and then branches on `syms[i]` or passes `syms` to a helper whose `trace depends on` includes `syms`.

## 2. Design Overview

Add one minimal field to `SMarks`:

```lean
frq : List (Int × Nat) := []
```

Each pair `(o, len)` in `s.q.frq` records an entry-relative byte interval `[o, o + len)` of the caller's stack frame none of whose bytes is marked in `st.marks.mem` (that is, guaranteed equal across any two runs agreeing on the caller's `trace depends on` inputs).

### 2.1 Establishing a Clean Frame Run at a Byte-Ensuring Call

Define `callCleanFrameOut (ctx : Ctx) (s : Sym) (c : Contract) : Option (Int × Nat)`:

- Matches a single-output byte-ensuring call with no value-array arguments and no named scalar `result`: `c.outs = [(run, r, n)]`, `c.ensures = [e]`, `s.sp = some sp`, `c.valArrays.isEmpty`, `c.result.isNone`, `e.run == run`, `e.lo == .num 0`, `e.hi == .num n`, `n > 0`, and **`c.traceClean e.value = true`**.
- Checks `frameAt s r = some cw` with `-(ctx.contract.stack : Int) ≤ cw`, `sp ≤ cw`, and `cw + (n : Int) ≤ 0`.
- When all conditions hold and `callQuiet` succeeds, `afterCallQ` prepends `(cw, n)` to `s.q.frq` (after pruning entries below `sp`).

**Why this is sound:**
1. `callQuiet` proves `c.traceAgree defs (afterCall ... sta) (afterCall ... stb)`.
2. `c.valArrays.isEmpty` makes `c.preVals` hold trivially, so `c.post` guarantees that every byte `k < n` written to `[base, base + n)` equals byte `k` of `Value defs (c.env s_call) e.value` (since `c.result.isNone` makes `c.envAfter = c.env`), where `base = (afterCall ... st).reg r` agrees across both runs because `r ∈ c.cleanAtEntry`.
3. By `traceClean_same` (already proved in `SoundTrace.lean`) and `Value.unique`, `e.value` evaluates to the same byte list in both runs, so every byte of `[base, base + n)` agrees across both runs.
4. Because `sp ≤ cw`, `[base, base + n)` lies strictly above the callee's own stack frame (`< (afterCall ... st).reg RSP`), so `c.inFrame` is false on every byte in `[base, base + n)`.
5. `postCallMarks c cleanRet cleanOut st` leaves `c.inOut` bytes clear of marks when `cleanOut = true`, preserving both `Alike` and `MarksOk` (including the new `fruns` invariant).

### 2.2 Invalidation on Stores and Calls

Every write that could touch a frame interval invalidates overlapping entries in `frq`, mirroring `fq`:

- **`quietAtCall`:** Drops any `(o, len) ∈ s.q.frq` not provably disjoint from every frame-targeting output of `c.outs`.
- **`callQuiet`:** When `s.q.frq` is non-empty, requires every `c.outs` argument to target either a caller `out` run (disjoint from the frame) or a frame offset disjoint from every `(o, len) ∈ s.q.frq` (matching the existing `s.q.fq` guard).
- **`afterCallQ`:** Drops any `(o, len) ∈ s.q.frq` with `o < sp`.
- **`stmtMarks` (`frqAfterSize`):**
  - A frame store of `size` bytes at constant offset `c` retains `(o, len)` iff `o + len ≤ c ∨ c + size ≤ o`.
  - A store into a caller `out` run (`constOk || wroteOk`) preserves `s.q.frq` verbatim.
  - Any other store clears `s.q.frq` to `[]`.

### 2.3 Consuming `frq` on Loads and Read-Only Call Arguments

1. **Dynamic and constant loads (`publicLoad`):**
   - In `symLoadFrameRun`, after `entail` proves `0 ≤ idx` and `idx ≤ fr.len - 1`, record those two already-entailed rows in `s'.facts`.
   - In `publicLoad`, for `size ∈ {1, 2, 4, 8}`, if `off = addr - RSP` satisfies `plain s1.facts (off - o)` and `plain s1.facts (o + n - size - off)` for some `(o, n) ∈ s.q.frq`, the load is clean (`publicLoad = true`). This covers both constant offsets (`some (.frame c)`) and dynamic indices (`none`, such as `syms[i]` or `tbl[3 * st + 1]`).
2. **Read-only fixed-size `bytes` arguments (`runClean`):**
   - When `findRun` and `findRunSlice` return `none`, if `l = .const n`, `frameAt s r = some cw`, `s.sp = some sp`, `sp ≤ cw`, and some `(o, len) ∈ s.q.frq` satisfies `o ≤ cw ∧ cw + n ≤ o + len`, then `runClean` returns `true`.
   - Soundness: `sp ≤ cw` guarantees `afterCall` does not modify `[st.reg r, st.reg r + n)`, `MarksOk.fruns` guarantees every byte in `[st.reg r, st.reg r + n)` is not marked, and `Alike` guarantees both runs hold identical bytes there.
3. **Loops and joins (`Place`):**
   - `arriveCommon` checks `first.q.frq.all s.q.frq.contains`.
   - Loop entry (`generalize`) retains `s.q.frq` filtered by `!p.isDroppedFrq o len` (dropping any entry overlapping `p.frameDrop`).
   - Join entry (`joinFirst`) retains `base.q.frq.filter fun r => s.q.frq.contains r && !p.isDroppedFrq r.1 r.2`.

## 3. Verifier Footprint and Verification Plan

- **`proof-core/Core.lean`:** ~40 net lines (`SMarks.frq`, `callCleanFrameOut`, `afterCallQ`, `quietAtCall`, `callQuiet`, `frqAfterSize`, `publicLoad`, `runClean`, `symLoadFrameRun`, `arriveCommon`/`joinFirst`/`go`).
- **`proof-core/Advice.lean`, `proof-core/ProveMain.lean`:** ~6 lines preserving `frq` in loop/join states.
- **`proof-core/Sound*.lean`:** Complete machine-checked proofs in `SoundMarks.lean`, `SoundStep.lean`, `SoundLoop.lean`, `SoundTrace.lean`, `SoundTop.lean`; zero proof gaps, zero heartbeat overrides, standard axioms only (`[propext, Classical.choice, Quot.sound]`), and all 11 top-level theorem statements in `proof-core/test_sound.py` preserved verbatim.
- **`proof-core/verify2-rs`:** Exact 1-to-1 Rust mirror across `state.rs`, `step.rs`, `calls.rs`, `verify.rs`.
- **Causal tests (`lang/test_c199_clean_frame_runs.py`):** Dual-ISA (`x86_64`, `arm64`) and dual-verifier (`odeverify`, `ode-verify2`) tests covering:
  1. Dynamic 1-byte load `buf[i]` from a clean `FrameRun` driving a branch and table index.
  2. Passing a clean `FrameRun` into a callee whose `trace depends on` includes it, inside a loop.
  3. Negative refusal: `buf` filled by a callee whose `ensures` depends on data kept out of the trace (`traceClean = false`) -> branching on `buf[i]` or passing to a trace-visible callee MUST be refused by both Lean and Rust.
  4. Negative refusal: clean `buf` overwritten by a store carrying data kept out of the trace -> branching on `buf[i]` MUST be refused by both Lean and Rust.
  5. Negative refusal: overlapping frame output invalidates `frq` across a call.
  6. Isolated semantic fault kills on both Lean and Rust (`PYTHONDONTWRITEBYTECODE=1 ODE_PROOF_CACHE=0`).
