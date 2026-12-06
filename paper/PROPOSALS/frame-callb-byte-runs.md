# Proposal: Local Stack Buffers for Byte-Ensuring Calls (`callB` Frame Symmetry + `FrameRun`)

## 1. Motivation

A function whose contract ensures a whole output byte run (`ensures out = f(args)`, such as `std/chacha20.ode`'s `chacha20_block`) can currently be called only when `out` points into one of the caller's own writable output runs (`callRunWrite`). Passing a caller's local stack buffer (`buf block[64] align 16`) is refused:

> `a called function is given to write what is not whole words of a run this function may write`

This blocks natural compositional cryptography (for example, RFC 8439 ChaCha20-Poly1305 calling `cc.chacha20_block(block, kn, knn, ctr)` into a 64-byte local stack buffer, reading the Poly1305 one-time key from `block[0..32)`, and XORing plaintext with `block[i]` in a loop).

Word-ensuring calls (`symCallW` / `symCallF`) already have exact frame symmetry via `Sym.afterCallF`. Extending byte-ensuring calls (`symCallB`) symmetrically requires two small, orthogonal additions to the symbolic state and memory rules:

1. **`callB` frame target:** allow `symCallB` to write into a caller's local stack buffer (`frameAt s r = some cw` with `sp ≤ cw`, `cw + n ≤ 0`, `cw % 8 = 0`, `n % 8 = 0`), updating `s.frame` and `Known.heldB` via `Sym.afterCallF`.
2. **Tracked frame byte runs (`Sym.frameRuns`):** record the element-wise byte specification of a local stack buffer written by a byte-ensuring call whose definition body is an indexed byte comprehension (`eachOf`), so subsequent 1-byte loads (`block[0]` or dynamic `block[i]`) check `0 ≤ idx < len` and yield `SFact.value (h(args[idx])) v` with `0 ≤ v ≤ 255`.

## 2. Symbolic State Extension (`proof-core/Core.lean` & `verify2-rs`)

Add two small data types and one field on `Sym`:

```lean
inductive FrameArg where
  | val (v : SVal)
  | idx
  deriving DecidableEq, Inhabited

structure FrameRun where
  off : Int
  len : Nat
  f : String
  args : List FrameArg
  deriving DecidableEq, Inhabited
```

`Sym` gains `frameRuns : List FrameRun := []`.

**Soundness invariant (`FrameRun.holds` in `SoundState.lean`):**
For every `fr ∈ s.frameRuns`:
- The run lies inside the caller's stack frame: `-(ctx.contract.stackAt s0 : Int) ≤ fr.off` and `fr.off + fr.len ≤ 0`.
- For every `k : Nat` with `k < fr.len`, `CallValue ctx s0 ρ (fr.callAt (Lin.const k)) (.int (st.mem ((s0.reg RSP : Int) + fr.off + k).toNat))` holds unconditionally (because `frameRunOf` requires `ctx.contract.valArrays.isEmpty`, where `ctx.contract.preVals ctx.defs s0` holds vacuously).

**Well-formedness (`WF.frameRuns`):**
Every `.val v` in `fr.args` satisfies `SVal.bounded s.nvars v`.

## 3. Rules

### 3.1 Producer (`symCallB` on local stack frame)
When `callRunWrite ctx s r n` is `none` and `frameAt s r = some cw` with `sp ≤ cw`, `cw + n ≤ 0`, `cw % 8 = 0`, `n % 8 = 0`, and `n > 0`:
- All existing `callB` checks run (`calleeB`, `e.value = .call g args`, `wevalList`, `flatKeys`, `callBoundsOk`, `callPreOk`, `callDisjointOk`, `callQuiet`).
- `Sym.afterCallF` runs with `bytes := true`, writing `n / 8` 8-byte cells into `s.frame`, adding `Known.heldB g keys made.1` to `s.known`, and invalidating overlapping `frame`, `frameW`, `frameB`, and `frameRuns`.
- In addition, when `ctx.contract.valArrays.isEmpty` and `g(sargs)` matches `eachOf ctx g sargs.length = some (params, x, .call h hargs, n)` where `h` is a user definition (`!own.contains h && h != "len"`, `findDef ctx.defs h = some dh`, `dh.params.length = hargs.length`) and each expression in `hargs` resolves either to the comprehension index `.name x` (`FrameArg.idx`), an outer parameter in `params.zip sargs`, or a numeric literal `.num k`, prepend `FrameRun := ⟨cw, n, h, fargs⟩` to `s.frameRuns`.

### 3.2 Consumer (`symLoad`, `size = 1`)
On a 1-byte load at address `addr` when neither `frameB` nor `region`/`data` matched and `!s.frameRuns.isEmpty`:
- Compute `off := frameOffset addr`.
- Select a candidate `fr ∈ s.frameRuns` deterministically (preferring one whose bounds `off - fr.off ≥ 0` and `fr.off + fr.len - 1 - off ≥ 0` hold plainly, else one whose lower bound holds plainly, else the most recently written entry).
- Verify `entail s.facts (Lin.sub off (Lin.const fr.off))` and `entail s.facts (Lin.sub (Lin.const (fr.off + fr.len - 1)) off)`.
- Let `idx := Lin.sub off (Lin.const fr.off)`. Allocate fresh unknown `v := s.nvars`, add `0 ≤ v` and `255 - v ≥ 0` to `s.facts`, and add `SFact.value ⟨fr.f, fr.args.map ...⟩ (Lin.var v)` to `s.spec`.

### 3.3 Invalidation and Loop Preservation
- Every frame write (`symStore`, `symStoreVec`, `symCallF`, `symCallL`, `symCallPlain`, `symCallW`, `symCallB`) filters `frameRuns` by exact non-overlap (`sp ≤ fr.off` and `fr.off + fr.len ≤ lo ∨ hi ≤ fr.off`); dynamic frame writes (`symTouchFrame`, `symSpillStore`) and `settle` with `s.sp = none` clear `frameRuns := []`.
- `generalize` filters out any `fr` overlapping `p.dropFrame`, `Sym.general` carries `s.frameRuns`, and `arriveCommon` checks `first.frameRuns.all fun fr => s.frameRuns.contains fr`.

### 3.4 Trace Policy and Reliance Set
- `quietAtCall` already clears `s.q.fq` for any frame slot overlapping `c.outs`; 1-byte reads from `frameRuns` never mark their destination as quiet.
- Both `proof-core/Core.lean` (with complete machine-checked proofs across `SoundState`, `SoundStep`, `SoundCallW`, `SoundLoop`, `SoundTop`, standard axioms only, all 11 top-level theorems preserved verbatim) and `proof-core/verify2-rs` implement the exact same rules.
