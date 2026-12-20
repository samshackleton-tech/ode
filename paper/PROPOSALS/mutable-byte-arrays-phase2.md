# Proposal: Verified Mutable Byte Arrays Phase 2 — Local Stack Mutable Byte Arenas (Option 4′)

**Status:** Approved design after 4-auditor Dual-Wirth Review (`$0.8719`) — adopting **Option 4′**
**Builds on:**
- `paper/PROPOSALS/mutable-byte-arrays.md` (Phase 1A shipped in `870a00c3`)
- `paper/PROPOSALS/mutable-byte-arrays-1bc.md` (Phase 1B+1C Landings A, B, C shipped in `4c7b14a0`, `65c71c67`, `c5b2c7d2`)

## 1. Motivation & Problem Statement

Phases 1A, 1B, and 1C gave Ode 2.0 O(k) verified sparse mutation, loops/joins, and compositional
helper calls over **caller-owned** `&mut [u8; N]` parameters — with zero new `SMarks` fields,
`0.011 s` cold dual-ISA verification on 64 KiB arrays, and Bob-before-Alice independent composition.

One boundary remains for standalone pure-Ode stateful libraries and executables such as
`ode-verify-ode` (`examples/verifier/core/`):

- A top-level library entry (`verify_all(elf: &[u8]) -> u64`) has **no caller-owned `&mut [u8; N]`
  parameter**; its working arenas (register tables, fact lists, proof worklists) must be allocated
  on its own stack frame as local arrays `var st: [u8; N]`.
- Today, a function that owns `var st: [u8; N]` can initialize it via an `&out [u8; N]` callee
  (for 8-byte-aligned multiples of 8 into `s.frameRuns`), but **cannot** pass `&mut st` to a
  Landing C `&mut [u8; N]` helper `run_verifier(&mut st, elf)` or pass `&st` after mutating it.

## 2. Design Options & Chosen Architecture (**Option 4′**)

| Option | Assessment |
|---|---|
| **1. Implicit `SVal.frameInit cw n`** | Rejected: gives stack bytes before initialization a symbolic value, invites reads of bytes not yet written, and adds a new `SVal` constructor. |
| **2. Implicit compiler zeroing loop** | Rejected: hidden compiler-synthesized instructions violate TOOWTDI and penalize `&out`-initialized buffers. |
| **3. Parallel `Sym.frameMuts` + `Place.frameMuts` (`fmut`) + dynamic owner indexing** | Rejected by all 4 Dual-Wirth auditors: duplicates `muts`/`Place.muts`/`MutsMarksOk` and adds a second way to mutate byte arrays when Phase 1 already handles all loops, joins, and dynamic indexing over `&mut [u8; N]`. |
| **4′ (Adopted): One `MutKey`-keyed `Sym.muts`, explicit `&out` init, owners delegate to `&mut` helpers** | **Adopted:** There is **one** mutable byte-array table (`Sym.muts`), **one** marks invariant (`MutsMarksOk`), and **one** way to mutate/loop over a byte array (through a `&mut [u8; N]` helper). The owner allocates `var st: [u8; N]`, initializes it via an explicit verified `&out [u8; N]` call, and passes `&mut st` / `&st` to verified helpers! |

### Exact Specification of Option 4′ (Single Clean Landing — Report 283)

1. **One Generalized Key (`MutKey`), Zero New `Sym` / `Place` / `SVal` / `SMarks` Fields:**
   - Define `inductive MutKey where | out (w : Nat) | frame (cw : Int) (n : Nat)` (with `BEq`).
   - Generalize `Sym.muts` from `List (Nat × (SVal × Bool))` to `List (MutKey × (SVal × Bool))`:
     - External caller runs use `MutKey.out w` (address `s0.reg r0 + k`, length `n` from `ctx.contract.outs[w]`).
     - Local stack arenas use `MutKey.frame cw n` (entry-relative offset `cw`, positive byte length `n`,
       concrete address `((s0.reg RSP : Int) + cw).toNat + k`, invariant `-(ctx.contract.stack : Int) ≤ cw`,
       `sp ≤ cw`, `cw + (n : Int) ≤ 0`, `0 < n`).
   - Generalize `MutsMarksOk` ONCE over `MutKey` via a single concrete-base address helper:
     - `MutKey.out w` -> `s0.reg r` (with `ctx.contract.outs[w]? = some (nm, r, n)`)
     - `MutKey.frame cw n` -> `((s0.reg RSP : Int) + cw).toNat` (with `-(ctx.contract.stack : Int) ≤ cw ∧ cw + n ≤ 0`)
     No second marks invariant (`FrameMutsMarksOk`) and no extra parameters threaded through `SoundTrace` / `SoundTop`!

2. **Centralized Frame Invalidation Choke Point (`Sym.killFrameOverlap` & `Sym.pruneFrameBelow`):**
   - Add one helper `Sym.killFrameOverlap (s : Sym) (lo : Int) (len : Nat) : Sym` that drops every
     entry overlapping `[lo, lo + len)` from `frame`, `frameW`, `frameB`, `frameRuns`, `spill`, and
     `.frame`-keyed entries in `muts`.
   - Call `killFrameOverlap` from **every** frame-writing path (`symMemStore`, `symStore4`,
     `symStoreVec`, `symSpill`, `symTouchFrame`, `symCallB`, `symCallF`, `symCallL`, `symCallMut`).
   - Whenever `sp` changes (`add/sub rsp`, `afterCall`), drop every `.frame cw n` entry with `cw < sp`
     so a deallocated stack arena can never be resurrected if `sp` later decreases again.
   - At loop/join places (`Sym.general`, `generalize`, `generalizeJoin`, `joinFirst`), `.frame`-keyed
     entries in `muts` are cleared (`muts := []`, then `supposeMut` restores only declared `.out w`
     clauses). There is no `fmut` wire clause; loops and joins over local arenas live in `&mut` helpers.

3. **Explicit `&out [u8; N]` Initialization (`symCallB` / `symCallFrameInit`):**
   - `var st: [u8; N]` reserves stack space only; it emits zero hidden instructions and creates no
     `muts` entry.
   - A byte-ensuring write-only `&out [u8; N]` callee (`c.inouts = []`, `c.outs = [(run, ro, n)]`,
     `c.ensures = [e]` covering `0..n`, `c.ensuresW = []`, `c.fixeds = []`, `c.valArrays = []`,
     `c.mbounds = []`, `c.lanes = []`, `c.tables = []`, `c.result = none`) targeting frame `[cw, cw + n)`
     with `sp ≤ cw ∧ cw + n ≤ 0 ∧ 0 < n`:
     - **Legacy path (unchanged):** when `cw % 8 == 0 ∧ n % 8 == 0` and `callB` succeeds on word-list
       `call g keys`, install `cellsOf`/`frameRuns` as before AND ALSO (when `evalPlaceMut` succeeds
       on `e.value`) install `(.frame cw n, setMutPutClean cleanPost mv, cleanPost)` in `s'.muts`.
       At return from `symCallB`, `c.post` witnesses BOTH representations for the exact same concrete
       bytes. Any later scalar/vector write calls `killFrameOverlap` (killing `.frame cw n`), and any
       later `&mut` call calls `killFrameOverlap` (killing `frame`/`frameW`/`frameB`/`frameRuns`/`spill`
       at `[cw, cw + n)`), so the two representations can **never** diverge or become stale!
     - **General byte-arena init path (`symCallFrameInit`):** when the legacy 8-byte/strided `callB`
       frame gate does not apply (e.g. `n = 13` non-multiple of 8, non-8-aligned `cw`, or general
       `evalPlaceMut` expressions such as `.withx` or non-strided `def` calls), run the same
       `callPreOk` + `callBoundsOk` + `calleeEnv` + `evalPlaceMut` + `callDisjointOk` + `callQuiet` +
       `callCleanFrameOut` pipeline, call `killFrameOverlap s' cw n`, and install
       `(.frame cw n, setMutPutClean cleanPost mv, cleanPost)` in `s'.muts`!
   - Re-initializing an existing arena via another `&out [u8; N]` call cleanly replaces the old entry.

4. **Unified Call Dispatch & Trace Cleanliness (`symCall`, `symCallMut`, `calleeEnv`, `callQuiet`, `callArgClean`):**
   - Generalize `callerMutAt (ctx : Ctx) (s : Sym) (r n : Nat) : Option (MutKey × SVal × Bool)`:
     1. Check external caller `mutRun`: `findOut (s.reg r) ctx.contract.outs 0 = some (.out w off)`
        with `mutRun ctx w && Lin.isConst off == some 0`, matching length `n`, and `s.muts.lookup (.out w)`.
     2. Check local stack arena: `frameAt s r = some cw` with `s.sp = some sp`, `sp ≤ cw`,
        `cw + (n : Int) ≤ 0`, `0 < n`, and `s.muts.lookup (.frame cw n)`.
   - **Correct dispatch ordering in `symCall` (fixing all 3 ordering hazards caught by the auditors):**
     1. If `mutCalleeOf c = some (_, ro, n, e)` and `callerMutAt ctx s ro n = some (key, _, _)`:
        route to **`symCallMut`** (verifying for `MutKey.frame cw n` that every callee read-only frame
        argument `c.regions` / `c.frameReads` is disjoint from `[cw, cw + n)`, calling
        `killFrameOverlap` on `[cw, cw + n)`, and installing the witnessed post-call `(mvPost', cleanPost)`!).
     2. Else if `callPassesMutRun ctx s c` (caller external `mutRun` passed to unsupported/mismatched
        callee): refuse explicitly.
     3. Else if `!c.inouts.isEmpty` and any callee out overlaps a tracked `.frame` entry in `s.muts`
        (e.g. offset `+8`, wrong length, multi-out): refuse explicitly (never fall through to `symCallF`!).
     4. Else: dispatch to `symCall'` (including `symCallB` / `symCallFrameInit` for `&out [u8; N]`
        initializations and re-initializations!).
   - **Correct ordering in `callQuiet` (`c.inouts.all`) and Rust `check_call_quiet_with_hidden`:**
     Check `callerMutAt ctx s x.2.1 x.2.2` (`mutAllClean bc mv`) **BEFORE** the legacy `frameAt` 8-byte
     `fq` cell check! Pointer cleanliness (`x.2.1 ∈ s.q.regq`) stays enforced by `c.cleanAtEntry`.
   - **Read-only `&st` calls (`calleeEnv`, `runClean`, `callArgClean`):**
     - In `calleeEnv` for `(nm, .bytesConst cnt)`: after checking `regions`, `findRunSlice`, and
       `frameRuns`, check `s.muts.lookup (.frame cw cnt)` (when `frameAt s r = some cw`, `sp ≤ cw`,
       `cw + cnt ≤ 0`) and bind `(nm, mv)`!
     - In `runClean` (for `.const cnt`) and `callArgClean`: accept when `s.q.regq.contains r` and
       `s.muts.lookup (.frame cw cnt) = some (mv, bc)` with `mutAllClean bc mv = true`!
   - **Fail-closed retention across calls:** `Sym.afterCall` keeps `.out w` entries and `.frame cw n`
     entries with `sp ≤ cw` only after the specific call rule proves disjointness from `c.inOut`
     (every frame-writing call calls `killFrameOverlap` on its target span `[co, co + cn)`!).
   - **Constant-offset reads in the owner:** If `symLoad` at `.frame c` does not find `s.frame`/`s.frameB`/
     `s.frameRuns`, allow constant-offset 1/2/4/8-byte read from a covering `(.frame cw n, mv, _)` in
     `s.muts` via `readMutBytes` (same read path as `.out w`!). Dynamic owner indexing `st[i]` / `st[i] := v`
     stays refused with a clear diagnostic directing the cOder to move dynamic mutation into a `&mut` helper.

## 3. Meter & Reliance Accounting

- **Meter 1 (Language & Wire Format):**
  - **+0 Ode keywords, +0 Ode grammar productions, +0 `.acc` productions, +0 proof-place productions,
    +0 `SVal` constructors, +0 `SMarks` fields, +0 `t` opcodes.**
  - Ode 2.0 front-end (`lang/ode2_type.py`, `lang/ode2_lower.py`): already supports `&out st`, `&mut st`,
    and `&st` on local `var st: [u8; N]` (verify/fix any typecheck or lowering edge cases such as
    per-byte cleanliness invalidation on `&mut st` calls).
- **Meter 2 (Verifier & Soundness):**
  - **+0 new `Sym` fields, +0 new `Place` fields, +0 new marks invariants, +0 new reliance components.**
  - Re-key `Sym.muts` to `MutKey`, add `killFrameOverlap`, add `CallBPlan.frameMut` (`symCallFrameInit`),
    generalize `callerMutAt` / `symCallMut` / `MutsMarksOk`, and mirror 1-to-1 in Rust `verify2-rs`.
  - All 11 protected theorems in `proof-core/test_sound.py` remain 100% character-for-character unchanged
    on `[propext, Classical.choice, Quot.sound]` only (zero `sorry`, zero `native_decide`, zero raised
    `maxHeartbeats`). Rust parity is verified differentially on cold dual-ISA sweeps.

## 4. Acceptance & Negative Controls (Cold `ODE_PROOF_CACHE=0`, `--verifier both`, x86-64 + AArch64)

1. **P1 (Owner delegates to `&mut` & `&` helpers):** Top-level function with NO `&mut` parameters
   declares `var st: [u8; 64]`, calls `zero64(&out st)`, calls Landing C `step_once(&mut st, i, a)`
   twice, passes `&st` to read-only `peek(&st, j)` (and reads `st[0]` directly), dual-audits `shown`
   on both ISAs + executes natively on Linux x86-64.
2. **P2 (Disjoint second arena + re-initialization):** Owner has `var a: [u8; 64]` and `var b: [u8; 16]`;
   mutating `a` via `&mut` helpers preserves `b`'s values and per-byte trace marks; re-calling
   `zero64(&out a)` resets `a` cleanly.
3. **P3 (Non-8-multiple length `n = 13` + 64 KiB loop-inside-helper scale):**
   - `var s13: [u8; 13]` initialized via `&out [u8; 13]` and mutated via `&mut [u8; 13]` helper (including
     `&mut [trace u8; 13]` clean test) verifies `shown` on both ISAs and both verifiers.
   - 64 KiB `var st: [u8; 65536]` initialized via `zero64k(&out st)` and mutated via a `&mut [u8; 65536]`
     loop helper verifies in `< 1 s` with flat O(1) proof size on both ISAs + executes natively on Linux x86-64.
4. **P4 (Per-byte trace noninterference on stack arenas):** Dirty byte written via helper to `st[0]`
   keeps `st[1]` clean; branching on `st[0]` or passing `&mut st` to `&mut [trace u8; 64]` is refused
   by BOTH verifiers, while branching on `st[1]` is `shown`.
5. **N1–N9 (Negative controls — BOTH `odeverify` AND `ode-verify2` must refuse):**
   - N1: `&mut st` before any `&out` initialization.
   - N2: `&mut st + 8` (interior offset) and wrong length (`&mut [u8; 32]` on 64 B arena).
   - N3: Aliased `&mut st` + `&st` in one call, or overlapping read-only frame arg.
   - N4: Scalar store or vector spill overlapping initialized `st` invalidates `st` (subsequent `&mut st` refused).
   - N5: Overlapping `&out` call drops old arena; `add rsp` past `cw` drops arena.
   - N6: Stack arena live across a `for`/`while` loop or `join` in owner is dropped (subsequent `&mut st` refused).
   - N7: Tail call passing `&mut st` refused by both verifiers.
   - N8: Dirty arena passed to `&mut [trace u8; N]` or `&[trace u8; N]` refused by both verifiers.
   - N9: Landing C parity edge cases (`c.result = some`, non-trace-clean `ensures` clearing cleanliness in both verifiers).

   - **Implementation notes (Report 283):**
     - `CallBPlan.frame` promotion additionally checks `ctx.contract.valArrays.isEmpty` (required by Lean 4 `weval_sound`) and `n ≤ 2048` so large arenas (`> 2048 B`, e.g. 64 KiB on x86-64 or 3,840 B on AArch64) bypass `Sym.afterCallF`'s `O(N)` per-word expansion and route directly to `O(1)` `symCallFrameInit`. (On AArch64, single-function local stack frames are currently capped at `4095 B` by the 12-bit unshifted `sub sp, sp, I` row in `arm64/arm64.tab`.)
     - `calleeEnv` resolves `.bytesConst cnt` frame arguments through `frameBytesVal` (strided `elemBytes != 1` `frameRuns` -> `s.muts[.frame cw cnt]` -> 1-byte `frameRuns`), unifying all `[u8; N]` byte arenas while keeping strided word views (`u16`/`u32`/`u64`) intact.
     - `argumentV` adds `findWitnessedMutCall` (and `sameArgs` adds `mutArgPlainEq`) so nested spec-function postconditions over mutated arenas (e.g. `peek_spec(step_spec(zero_spec(), i, v), k)`) verify at `ret` even after the local stack frame is popped.
     - Every `&mut` call marks the full arena cleanliness via `callCleanMutOut` (`mutAllClean` at call entry and trace-clean `ensures`), while disjoint arenas retain independent cleanliness (`P2`/`P4`).

## Dual-Wirth Review

A 4-auditor zero-history Niklaus Wirth review (`$0.8719`: `wirth_prop_delta_gpt62sol`,
`wirth_prop_fresh_gpt62sol`, `wirth_prop_delta_sonnet55`, `wirth_prop_fresh_sonnet55` across
`openai/gpt-6.2-sol` and `anthropic/claude-sonnet-5.5`) reviewed the initial Option 3 draft and
converged on **Option 4′** (adopted in full above):

1. **Eliminate the parallel `Sym.frameMuts` / `Place.frameMuts` / `fmut` / `pickFrameMut` subsystem
   (all 4 auditors):** Re-key `Sym.muts` with `MutKey := .out w | .frame cw n` and delegate loops,
   joins, and dynamic indexing to `&mut [u8; N]` helpers (already O(1) verified by Phases 1A–1C).
   Cuts Meter 1 delta to literally `+0` and eliminates a second marks invariant and a second way to
   mutate arrays.
2. **Fix the `callB` / `frameRuns` disjointness contradiction (all 4 auditors):** Route every frame
   writer through one centralized `killFrameOverlap` choke point and ensure `&mut` calls kill
   overlapping `frame`/`frameW`/`frameB`/`frameRuns`/`spill` entries, while scalar/vector/spill writes
   kill overlapping `.frame` `muts` entries — preventing any stale dual representation.
3. **Fix all three dispatch/quietness ordering hazards (all 4 auditors):** Check `callerMutAt`
   BEFORE `frameAt -> symCallF` in `symCall` and BEFORE the 8-byte `fq` cell check in `callQuiet`
   (both Lean and Rust), and refuse mismatched `&mut` calls on tracked frame arenas instead of falling
   through to `symCallF`, while still permitting `&out` calls to initialize or re-initialize an arena.
4. **Fix the `callB` alignment & expression gate cleanly (all 4 auditors):** Add `CallBPlan.frameMut`
   for general positive-length (`0 < n`) byte-ensuring `&out` frame initializers (including non-8
   multiples like `n = 13` and general `evalPlaceMut` expressions) without weakening or regressing
   the existing 8-byte word-cell `CallBPlan.frame` path.
5. **Add explicit negative controls for frame-writer invalidation, SP pop/reallocate, and Lean/Rust
   parity (all 4 auditors):** Verify every invalidation site (scalar store, vector spill, overlapping
   `&out`, `add rsp`, loop/join wipe, tail call, dirty-to-trace) on both independent verifiers.
