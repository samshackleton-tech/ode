# Proposal: Verified Mutable Byte Arrays (`&mut [u8; N]` and `with`)

**Status:** Reviewed — 4/4 Dual-Wirth convergence on **Option 3** (narrow, sound, minimal Phase 1A
first); ready for implementation.
**Touchstones:** Niklaus Wirth, John McCarthy (1962 *select-over-store* array theory), TOOWTDI,
Anti-Cleverness Ratchet, Meter 1 (`paper/ODE.pdf`) and Meter 2 (`proof-core/Core.lean` & Lean 4
soundness proofs).

## 1. Motivation and Measured Gap

Stages 1–9A of the pure-Ode verifier (`examples/gate/`, `examples/decode/`,
`examples/verifier/arith256/`) proved that stateless/streaming parsers and 254-bit arithmetic
kernels verify cleanly in Ode today. Moving to **Stage 9B** (the full pure-Ode verifier
`ode-verify-ode`, self-verified on its own ELF64 binary) — as well as future stateful targets in
`CATALOG.md` (`mibz2`, `zstd`/LZ4, eBPF VM, protocol state machines) — hits a hard wall in the
current byte-mode memory model:

1. **No byte-mode `&mut [u8; N]` read/write:**
   - `proof-core/Contract.lean:623` omits `.inout _` in `envIn`, even though `envWIn` (line 636)
     already binds `(n, .inout count)` to the entry bytes `s.mem (s.reg r + 0..count)`.
   - `proof-core/Core.lean:1469` refuses byte loads from `.out` / `.inout` runs (`"a read of a run
     given only to write"`), allowing only constant-offset 4/8-byte word-mode reads (`wroteW`).
   - `proof-core/Core.lean:2958` excludes `inouts` from `byteContract`, and `keepWrote` (line 2919)
     refuses any byte store whose offset is not provably distinct from every prior write.
2. **`SExpr.withx` is already in `Contract.lean` and `Reader.lean`, but refused in `Core.lean`:**
   - `Contract.lean:34,185,250` already defines `SExpr.withx` (`a with [i: v, ...]`) and its exact
     `evalSpec` semantics (`putAll`). `Val.bytes` (`Contract.lean:45`) is defined as
     `Val.list (l.map fun b => .int b)`, so `evalSpec` on `old(buf) with [...]` matches
     `some (.list l)` directly. `Reader.lean:20` and `verify2-rs/src/exec_read.rs:490` already
     parse `with`, and `SoundTrace.lean` already handles `ExprImp.withx`.
   - Yet `Core.lean:3738` refuses it (`"a list with places replaced: not here yet"`).
3. **Whole-buffer copying does not scale to 64 KiB–1 MiB mutable state:**
   - Today `examples/b3stdin/fast/` copies its 1,792-byte Merkle state from `&[u8; 1792]` to
     `&out [u8; 1792]` on every push. For a 64 KiB–1 MiB symbolic-execution arena in
     `ode-verify-ode`, copying the entire arena on every instruction step costs `O(N)` work per
     step at runtime.

## 2. Design Principles (Option 3 — What Would Wirth Do?)

1. **One rule for programmer and auditor:**
   *A read from a mutable byte run sees the newest write to that byte, or the entry byte if no
   write touched it; a full-run `ensures` checks only the written bytes and keeps all remaining
   bytes identical to the entry snapshot.*
2. **Ship narrow, sound Phase 1A first; defer calls, loops, and stack arenas to separate phases.**
   Following unanimous 4/4 Dual-Wirth review, Phase 1A adds **only** sparse byte-update verification
   for caller-owned fixed-size `&mut [u8; N]` parameter runs (1/2/4/8-byte loads, 1/4/8-byte stores,
   `with`, `mutEq` full-run postconditions, and exact per-byte trace noninterference). Loop
   invariants (`Phase 1B`), mutable helper calls (`Phase 1C`), and local stack mutable arrays
   (`Phase 2`) are separate, gated follow-on phases rather than bundled into one patch.
3. **Zero new `SExpr` AST nodes, zero new proof tokens, zero new memory-access syntax, and zero
   changes to the 11 protected theorems.**
   - Reuse existing `SExpr.withx` (`Contract.lean:34`), existing `Contract.inouts`, existing
     `t lt`/`t eq`/`t gt` (`compare`) when disambiguating dynamic indices, and existing Ode syntax
     (`st[i]`, `st.u64(i)` — no new `st.u64[pos]` form).
   - Keep all 11 protected theorem statements in `proof-core/test_sound.py` character-for-character
     identical.
4. **Contract-driven single dispatch (`mutRun ctx w`) with fail-closed guards.**
   A run `w` is tracked as a sparse mutable byte run **iff** its contract declares `(nm, r, n)` in
   `c.inouts`, has a full-run byte `ensures` (`lo = 0, hi = n`) on `nm`, has **no** `ensuresW` on
   `nm`, and has **no** `outBounds` on `nm` (mixing `ensures` and `ensuresW`, or partial range
   `nm[lo..hi]` on an inout run, is refused). Every non-mut write path (`wrote`, `wroteW`,
   word/vector stores, `vset512`, `symLanes`, calls touching `w`, `place` generalization over a
   mutated `w`) explicitly refuses on any `mutRun` so no run can ever have conflicting summaries.

## 3. Specification & Contract Semantics

### 3.1 `Contract.lean` (1-line fix)

In `Contract.lean:623`, bind `.inout count` in `envIn` identically to `envWIn` (line 636):

```lean
| (n, .inout count) :: args, r :: regs =>
  (n, .bytes ((List.range count).map fun k => (s.mem (s.reg r + k)).val)) :: envIn c s args regs
```

Consequence: in every byte-mode `ensures`, `returns`, and `place`, an `&mut [u8; N]` parameter
name `buf` denotes its entry byte list (`old(buf)` in `.ode` source), with length `N` and every
element in `0..256`. Word-mode `ensuresW` already uses `envWIn` and stays as it is. Existing
contracts without byte-mode `.inout` references stay 100% identical.

### 3.2 Surface Syntax in `.ode` and Canonical `.acc` (+1 EBNF production in Meter 1)

`Contract.lean:34`, `Reader.lean:20`, and `verify2-rs/src/exec_read.rs:490` already support
`a with [i0: v0, i1: v1, ...]`. Add matching parsing/type-checking/formatting in:
- `lang/ode2_parse.py` + `lang/ode2_type.py` + `lang/ode2_ocl.py` + `lang/ode_canon.py`
- `proof-core/ExecRead.lean` (matching `verify2-rs/src/exec_read.rs:490` verbatim)

Grammar (postfix expression in `spec fn` and `ensures`/`invariant` expressions):

```ebnf
with_expr := postfix_expr "with" "[" expr ":" expr { "," expr ":" expr } [ "," ] "]"
```

Type rule: if `a : [u8; N]` (or `&[u8; N]` / `&mut [u8; N]` via `old(a)`), every index `i_k` has
type `nat`/`int`, and every value `v_k` has type `nat`/`u8`/`int`, then `a with [...]` has type
`[u8; N]`. In `Contract.lean:250`, `evalSpec` evaluates `putAll l [i0, v0, ...]` left-to-right,
returning `none` (no value) if any `i_k` is outside `0..N` (`Contract.lean:185`, `putAll`), while
byte-list evaluation (`Ensure.holds` / `.put`) enforces `0 ≤ v_k < 256` on every stored byte.

Example (using existing `.u64(idx)` strided access and `st[i]` byte access):

```ode
spec fn put_u64(a: [u8; 65536], idx: nat, v: nat) -> [u8; 65536] {
    let p = idx * 8
    a with [
        p     : v % 256,
        p + 1 : (v / 256) % 256,
        p + 2 : (v / 65536) % 256,
        p + 3 : (v / 16777216) % 256,
        p + 4 : (v / 4294967296) % 256,
        p + 5 : (v / 1099511627776) % 256,
        p + 6 : (v / 281474976710656) % 256,
        p + 7 : (v / 72057594037927936) % 256,
    ]
}

fn store_u64(st: &mut [u8; 65536], idx: trace u64<0..8192>, v: u64)
    ensures st == put_u64(old(st), idx, v)
    stack(0)
{
    st.u64(idx) := v
}
```

Checking `examples/` confirms `with` occurs **0 times** as an identifier in any `.ode` or `.acc`
file. The front end requires `old(buf)` on the right-hand side of `ensures` and in `returns`
(rejecting bare `buf` on the RHS).

## 4. Verifier Rules — Phase 1A (`Core.lean` & `verify2-rs`)

### 4.1 Two New `SVal` Constructors and One `Sym` Field

Extend `SVal` (`Core.lean:266`) with **exactly two** constructors (no `seqCall`, no `SFact.elem`):

```lean
  | inRun (w : Nat)                                   -- entry byte snapshot of inout run `w`
  | put (base : SVal) (o v : Row) (clean : Bool)      -- `base with [o: v]` plus per-byte trace mark
```

- **Permission vs provenance:** Writable runs stay strictly in `ctx.contract.outs`/`inouts` and
  never enter read-only `ctx.contract.regions`. `inRun w` denotes only the immutable entry byte
  snapshot of run `w`.
- **One `Sym` field:** `muts : List (Nat × SVal) := []` mapping each eligible `mutRun` `w` to its
  current symbolic byte list (initialized at `entrySym` to `(w, .inRun w)`).
- **Tagged entry-byte cache:** Reuse `s.bytes` by tagging its source key (`ByteSrc.region r | ByteSrc.inRun w`)
  instead of adding a second byte-cache list, preserving repeated-read identity.

### 4.2 Contract-Driven Eligibility (`mutRun`) and Guard

Define `mutRun (ctx : Ctx) (w : Nat) : Bool`:
- `ctx.contract.outs[w]? = some (nm, r, n)` and `(nm, r, n) ∈ ctx.contract.inouts`
- `ctx.contract.ensuresW.all (·.run != nm)` and `ctx.contract.outBounds.all (fun b => b.1 != nm)`
- `ctx.contract.ensures.any (fun e => e.run == nm && e.lo == .num 0 && e.hi == .num n)` (and no
  partial-range `ensures` on `nm`).

In `symMemStore` and `symLoad`, dispatch on `mutRun ctx w` **first** in `.out w o` (before
`storeByteMode`, `wrote`, or `wroteW`). Every non-mut write path (`symStoreWords`, `symStore4`,
`symStore8`, `symStoreBytes`/`wrote`, `vset512`, `symLanes`, calls touching `w`, and `place`
generalization over a mutated `w`) refuses on any `mutRun`.

### 4.3 Load, Store, and Per-Byte Trace Noninterference

- **Store (`size ∈ {1, 4, 8}` at offset `o` on `mutRun` `w` of length `n`):**
  - Entail `0 ≤ o`, `o + size ≤ n`, and `0 ≤ x < 256^size`.
  - Split `x` into `size` little-endian bytes via existing `symDivByte`; compute
    `c := cleanExpr bind s.q valExpr` (address cleanliness is already enforced by `quietExprS`).
  - Wrap `s.muts[w]` in `size` `.put ... (o + j) b_j c` layers, clear `w` from `s.intact`, and
    clear `s.spill`. Overwrites at any dynamic offset are sound without `keepWrote`.
- **Load (`size ∈ {1, 2, 4, 8}` at offset `o` on `mutRun` `w` of length `n`):**
  - Entail `0 ≤ o` and `o + size ≤ n`.
  - For each byte lane `j = 0 .. size - 1`, resolve `(byteRow, isClean, s')` via `readMutByte`:
    1. `.put base p v c`: plain equal -> `(v, c, s)`; plain strictly apart -> recurse on `base`;
       else consult existing `compare` (`t lt`/`t eq`/`t gt`).
    2. `.inRun w`: return entry byte from tagged `s.bytes` with `isClean = !ctx.contract.hiddenAt r`
       (matching `publicLoad` at `Core.lean:5341`: default bytes stay out of the trace unless
       declared `trace`!).
  - Reconstruct little-endian value; mark destination register clean iff **every** loaded byte lane
    returned `isClean = true` (**zero new `SMarks` fields**).

### 4.4 `SExpr.withx` and `mutEq` Full-Run Postconditions

- **`sevalWith` on `.withx a puts` (`Core.lean:3738`):** Evaluate `a` to a byte-list `SVal`
  (`inRun w` or `put ...`) of length `n`; for each `(idx, val)` pair entail `0 ≤ o < n` and
  `0 ≤ v < 256`, wrapping `.put base o v false`.
- **`sevalWith` on `.index a i`:** Use `readMutByte` on `.inRun` / `.put`.
- **`symEnsureMut` (`ensures w[0..n] == E`):** Evaluate `E` (including transparent non-recursive
  `spec fn` expansion) to `mv_spec`, peel `.put` layers from both sides to `(base1, ps1)` and
  `(base2, ps2)`, require `base1 == base2` (`inRun w`), and verify equality via:
  1. **Fast linear path (`O(k)`):** when `ps1.length = ps2.length` and newest-first offsets and
     values match pairwise, accept in one pass.
  2. **General touched-offset fallback (`O((k + m)^2)`):** for every `p ∈ ps1.map fst ++ ps2.map fst`,
     resolve `readMutByte` on both sides and entail equality. Every remaining offset `q ∉ touched`
     agrees by base identity, visiting zero remaining bytes regardless of `N`.

## 5. Soundness Proof Plan (Lean 4) and Meter Budgets

### 5.1 Soundness Invariant (`SoundState.lean` & `SoundTrace.lean`)

Single denotation predicate `SVal.bytesDen (ctx : Ctx) (s0 : State) (ρ : Nat → Int) : SVal → List Nat → Prop`:
- `.inRun w`: `∃ nm r n, ctx.contract.outs[w]? = some (nm, r, n) ∧ bs = (List.range n).map fun k => (s0.mem (s0.reg r + k)).val`
- `.put base o v _`: `0 ≤ ev ρ o ∧ ev ρ o < bs0.length ∧ 0 ≤ ev ρ v ∧ ev ρ v < 256 ∧ SVal.bytesDen ctx s0 ρ base bs0 ∧ bs = bs0.set (ev ρ o).toNat (ev ρ v).toNat`

Add one field to `Holds` (`SoundState.lean:700`):
```lean
muts : ∀ w mv, (w, mv) ∈ s.muts → ∃ nm r n bs,
  ctx.contract.outs[w]? = some (nm, r, n) ∧ bs.length = n ∧
  SVal.bytesDen ctx s0 ρ mv bs ∧
  ∀ k (h : k < n), (st.mem (s0.reg r + k)).val = bs[k]
```

And relational trace invariant (`SoundTrace.lean`): for every `(w, mv) ∈ s.muts`, every byte offset
`k` where `readMutByte` returns `clean = true` satisfies `sta.mem (s0a.reg r + k) = stb.mem (s0b.reg r + k)`.

Key soundness lemmas (standard axioms `[propext, Classical.choice, Quot.sound]`, zero open proof
holes, zero heartbeat overrides, all 11 protected theorems in `proof-core/test_sound.py` identical):
1. `put_store_sound` and `nonmut_guard_sound`: 1/4/8-byte stores preserve `Holds.muts` via
   `List.getElem_set` and `Contract.pre`'s `outs.Pairwise` disjointness; every non-mut write path
   refuses on `mutRun`.
2. `readMutByte_sound` + `readMutByte_trace_sound`: newest-first lookup returns `bs[idx]` and
   preserves relational trace agreement when `isClean = true`.
3. `mutEq_sound`: both the linear fast path and touched-offset replay imply `bs1 = bs2` at all
   `k < n` (`List.getElem_set_of_ne` handles all `k ∉ touched` by base identity) and `putAll`
   correspondence with `Contract.evalSpec` + `Ensure.holds`.

### 5.2 Honest Meter Accounting (Phase 1A)

- **Meter 1 (`paper/ODE.pdf`):** +1 EBNF production (`with_expr`), `with` reserved in `.ode`/`.acc`,
  +1 typing/definedness rule for `with` and `old()` on `&mut`. Zero new memory-access syntax, zero
  new proof tokens.
- **Meter 2 (Design Delta):**
  - `Contract.lean`: +1 line (`envIn` for `.inout`), mirrored in Rust.
  - `Core.lean`: +2 `SVal` constructors (`inRun`, `put`), +1 `Sym` field (`muts`), tagged `s.bytes`
    key, `mutRun` guard, `readMutByte`, `symMemStore`/`symLoad` mut branches, `sevalWith` `.withx`,
    `mutEq`/`symEnsureMut` (zero new `SFact`, `Place`, `SMarks`, or frame fields).
  - `Sound*.lean`: `Holds.muts`, `bytesDen`, store/load/guard/equality/trace lemmas.
  - `verify2-rs/src/` & `ExecRead.lean`: 1-to-1 Rust parity + `ExecRead.lean` `with` parsing.
  - `lang/` + `proof-core/prove.py`: `with` syntax, `old(buf)` enforcement on RHS, `compare` search.

## 6. Deferred Follow-On Phases (Separate Gates)

- **Phase 1B:** Loop and join invariants on `&mut [u8; N]` (`Place.muts`), generalizing across
  loop heads with explicit re-establishment on every incoming edge.
- **Phase 1C:** Compositional helper calls (`symCallMut`) passing `&mut [u8; N]` to callees with
  full-run byte `ensures` (including removing `examples/b3stdin/fast/`'s 1,792 B copy).
- **Phase 2:** Local stack mutable arrays (`var buf: [u8; N]` with explicit ownership and
  initialization separated from `frameRuns`, gated on Stage 9B `ode-verify-ode` arena usage).

## 7. Mandatory Acceptance Controls (Both ISAs, Both Verifiers, Direct `.acc` + `.ode`)

1. **Semantics & compatibility:** Round-trip `with` through `.ode`, `.acc`, `Reader.lean`,
   `ExecRead.lean`, and `verify2-rs`; test duplicate indices (last wins), order, negative index,
   index `N`, non-byte values, identity `ensures st == old(st)`, `returns` over entry bytes, and
   identical contract IDs/verdicts across all existing examples.
2. **Stores & aliasing:** Dynamic store/load at `0` and `N-1`, repeated writes to same index,
   `swap(st, i, j)` including `i == j`, wide/narrow overlap (`u64` + `u8`) in both orders, widths
   `1/2/4/8`, newest-write read without alias proof, older-write read with proved disequality
   (`t lt`/`t gt`), and refusal on ambiguous aliasing (never returning stale data).
3. **Bounds & mode guards:** Refuse `st[N]`, `st.u64(N/8)`, negative offsets, `v >= 256`, mixed
   `ensures`/`ensuresW` on one run, partial range `ensures st[0..4]` on inout, vector/word stores
   targeting a `mutRun`, and dynamic inout stores ever leaking into `s.wrote`.
4. **Trace noninterference:** Kept-out-of-trace index -> refused; reading from default `&mut [u8; N]`
   into branch/address -> refused; reading from `&mut [trace u8; N]` -> shown; trace-clean overwrite
   at offset `i` makes reading `i` clean while keeping neighboring `i+1` dirty.
5. **Scale & O(k) verification:** 64 B, 65,536 B, and 1,048,576 B `&mut` runs verify with identical
   proof shape (modulo constants) in `< 1 s` on both `odeverify` and `ode-verify2` without
   enumerating remaining bytes.
6. **Parity & soundness:** 3-way differential fuzz of random straight-line put/get programs
   (`odeverify`, `ode-verify2`, `refute_conc`); `test_sound.py` green with all 11 protected
   theorems identical and `[propext, Classical.choice, Quot.sound]` only.

## 8. Dual-Wirth Review

A 4-auditor zero-history Niklaus Wirth review (`$0.9752`: Delta-Aware and Fresh Cold-Room across
`openai/gpt-6.2-sol` and `anthropic/claude-sonnet-5.5`, inspecting `HEAD~1..HEAD` plus live excerpts
of `Contract.lean`, `Core.lean`, and `SoundState.lean`) converged **4/4 unanimously on Option 3**:

1. **Narrow Phase 1A to sparse `&mut [u8; N]` updates over an entry snapshot:** Deferred `seqCall`,
   `SFact.elem`, `Place.muts`, `symCallMut`, `frameMuts`, and `.blank` to separate gated phases
   (1B/1C/2), keeping `SVal` to just **2** new constructors (`inRun`, `put`).
2. **Fixed trace polarity (soundness hole caught 4/4):** Removed whole-run `mutClean` and its
   inverted "entry bytes start clean" rule; entry bytes now follow `Contract.hiddenAt` (`trace`
   element type) and `.put` carries per-byte `clean : Bool` with zero new `SMarks` fields.
3. **Closed non-mut store bypass & `outBounds`/mode dispatch (soundness hole caught 4/4):**
   Added single contract-driven `mutRun ctx w` predicate checked first in `symMemStore`/`symLoad`,
   explicit refusal on all non-mut write paths (`wrote`, `wroteW`, `symStore4/8`, vector/`vset512`,
   `symLanes`, calls, places), and refusal on partial-range or `outBounds` inout runs.
4. **Verified `Val.bytes` = `Val.list` & corrected syntax/complexity claims:** Confirmed
   `Contract.lean:45` defines `Val.bytes` as `Val.list`, replaced nonexistent `st.u64[pos]` with
   existing strided `st.u64(idx)`, noted `putAll` vs byte-range strictness, added `O(k)` newest-first
   fast path alongside `O((k+m)^2)` touched-offset fallback in `mutEq`, and tagged `s.bytes` rather
   than adding a duplicate `inBytes` list.
5. **Honest Meter & reliance accounting:** Noted `envIn` is a real contract-semantics change
   (requiring compatibility verification and Rust mirror), updated Meter 1/2 deltas honestly, and
   strengthened acceptance gates with direct `.acc` fixtures, trace overwrite tests, and 3-way
   differential fuzzing (Lean vs Rust vs concrete execution).
