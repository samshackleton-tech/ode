# Proposal: Four Verifier Regularizations for Proof Composition

## Motivation

Across Crucibles 16 and 17 (`zstd_huffman_literals`, `x25519`, `zstd_frame_decode`),
repeated Round-5 failures occurred on mathematically valid, idiomatic Ode functions where
the verifier rejected proof composition across loops and helper definitions because four
existing rules were asymmetric or narrower than their neighboring rules in `proof-core/Core.lean`:

1. **Asymmetric `sameUse` (`Core.lean:3192-3199`) + first-match commitment (`prove.py:1918,2079`):**
   An inner counting loop establishes
   `spec.zhl_cnt_w(..., w, 0, 0) == spec.zhl_cnt_w(..., w, 256, count)` (`SFact.same`) and holds
   `SFact.value (zhl_cnt_w(..., w, 256, count)) count`. When the outer loop unfolds
   `zhl_rank_start(..., w + 1)` and needs `zhl_cnt_w(..., w', 0, 0)` (with `w' == w`), `sameUse`
   only expands `reach` from `c` (never `c'`) and short-circuits on `c'.f == c.f` before checking
   reachability, comparing `0 == 256` directly and refusing. Simultaneously, `prove.py` commits to
   the first `t held k` match, so when both outer and inner loops hold `zhl_rank_start(..., w)`
   with distinct symbolic variables, the prover commits to the outer pre-loop variable and fails.
   A 2x2 ablation on frozen Crucible 17 `zstd_huffman_literals__gpt-6.2-sol__x86_64__exp_selfload.r5.ode`
   showed that fixing both together proves `make_ranks` and `make_symbols` completely (neither
   half alone proves `make_ranks`).

2. **Clearing written output state across read-only inner loops (`Core.lean:7194`):**
   `Sym.general` clears `wrote := []` and `range := none` at every loop header (with its own
   comment: `what was written before a loop is not carried into it yet`), even when an inner
   loop (`for s in 0..256` scanning a local buffer) never writes any output run. Three of four
   Astra Crucible 17 `zstd_huffman_literals` Round-5 cells (`plane`/`sorted` on `arm64/exp_selfload`,
   `ranks` on `x86_64/exp_selfload`) collided with this rule: either explicit stores and outer
   `writes dst[.. w]` ranges disappeared across the inner scan, or the coder added redundant
   `writes` clauses on the inner loop that failed at inner-loop entry. By contrast, `frameRuns`
   (local buffers) is already preserved across loops when left intact (`Core.lean:7376`).

3. **Syntactic-only offset lookup in `wroteAt` (`Core.lean:3674`):**
   When an outer `unroll` follows a `for` loop (`for w in 1..12 writes dst[.. plane * 16 + w]`),
   the loop exits with `s.range.lo = var 56` and `s.facts` proving `var 56 == 12`. Subsequent
   explicit stores write `dst[12]`, `dst[13]`, `dst[14]`, `dst[15]`, `dst[16]` at constant offsets.
   At the next `for` loop entry, `rangeShown` (`Core.lean:7337`) uses `constOf s.facts` to prove
   `lo - base == 5`, then calls `filled` starting at `base = var 56`. `wroteAt` checks only
   `Lin.isConst (Lin.sub o place) = some 0`, failing to match `const 12` against `var 56` even
   though `constOf s.facts (Lin.sub (const 12) (var 56)) = some 0` is already proved sound in
   `SoundLin.lean:214`. This blocked Crucible 17 `zstd_huffman_literals__gpt-6.2-astra__arm64__exp_prompt.r5.ode`
   (`make_ranks:229`).

4. **One-hop `isEachCall` vs eight-hop `isByteEnsureValue` (`Core.lean:2746` vs `Core.lean:3785`):**
   `isByteEnsureValue` already follows up to 8 forwarding `def` calls (`def f(x) { g(e) }`),
   whereas `isEachCall` accepts only a definition whose body is directly `.each ...`. Writing a
   natural wrapper such as `def last_fold_bytes(a,b,c,d,e,h) { red_bytes(fold2_w(...), ...) }`
   falls through to `slist` and fails with `a list is expected`. This caused 4 rounds in
   Crucible 17 and 3 rounds in Crucible 16 (`spec_fact_form_82e97c5c`).

All four changes add **zero surface syntax** to `.ode` (`Meter 1 = 0`), **zero new proof tactics**,
and **zero solver logic** in the verifier. Total `Core.lean` growth is estimated at `~+30` lines.

## Design

### 1. Symmetric `sameUse` + Multi-`held` Prover Backtracking

- **Verifier (`Core.lean:3192-3199`, `verify2-rs/src/expr.rs:322-362`):**
  Compute both `reachC := reach s.spec (s.spec.length + 1) [c]` and
  `reachC' := reach s.spec (s.spec.length + 1) [c']`.
  1. If `reachC.contains c'`, succeed immediately (`pure ()`).
  2. Else if `c'.f == c.f && argsCouldMatch c.args c'.args`, compare `(c, c')` directly via
     `withMeta ctx s (sameArgs ctx s.facts c.args c'.args)` (preserving existing proofs identically).
  3. Else search `(m, m')` across `reachC.reverse` and `reachC'.reverse` with `m.f == m'.f`
     (preferring the first pair with `argsCouldMatch m.args m'.args`, falling back to the first
     `m.f == m'.f` pair) and check `withMeta ctx s (sameArgs ctx s.facts m.args m'.args)`.
  4. Update the prover hint lists `ms` (`Core.lean:3249`) and `ys` (`Core.lean:3580`) to check
     `reachC.any fun m => reachC'.any fun m' => m.f == m'.f && argsCouldMatch m.args m'.args`.
- **Soundness (`SoundSpec.lean:1110-1136`):**
  `reach_sound` already proves `Eqv ctx s0 ρ c m` for any `m ∈ reachC` and `Eqv ctx s0 ρ c' m'`
  for any `m' ∈ reachC'`. Combined with `sameArgs_sound` (`CallValue m ↔ CallValue m'`), symmetry
  and transitivity yield `Eqv ctx s0 ρ c c'` (~8 lines).
- **Prover (`proof-core/prove.py:1915,2073`, Alice only):**
  Try up to 4 proven `t held k` matches before stopping when searching `need held` and eager
  `need spec` openings, so a stale outer-loop held value cannot starve an inner-loop value.
- **Alternative considered:** Prover-only fact rewriting in `ode_hl.py` / `prove.py`. Rejected
  because `sameUse` already lives in `Core.lean` and calls `reach`; leaving it one-sided and
  short-circuiting on `c'.f == c.f` is an internal asymmetry in the existing equivalence check.

### 2. Framed Output Preservation Across Loops and Joins (`Place.keepWrote`)

- **Option A (Recommended — compiler-emitted `.stmt` flag mirroring `frameRuns`):**
  - Add `keepWrote : Bool := false` to `Place` (`Core.lean`, `verify2-rs/src/parser.rs`, optional
    `.stmt` keyword `keep-wrote`, zero `.ode` surface syntax).
  - Define `wroteScoped (nvars : Nat) (e : Nat × Row × Row) : Bool` (`e.2.1.coeff.length ≤ nvars &&
    e.2.2.coeff.length ≤ nvars`) and `rangeScoped (nvars : Nat) (rg : RangeF) : Bool`
    (`rg.lo.coeff.length ≤ nvars && rg.args.all (svalScoped nvars)`).
  - In `generalize` (`Core.lean:7406`): set
    `wrote := if p.keepWrote && p.wrote.isNone then s.wrote else []` and
    `range := if p.keepWrote && p.wrote.isNone then s.range else none` on `first`.
  - In `joinFirst` (`Core.lean:7494`): set `wrote` and `range` analogously from `s.wrote` /
    `s.range` filtered by `wroteScoped base.nvars` / `rangeScoped base.nvars` when
    `p.keepWrote && p.wrote.isNone`, else `[]` / `none`.
  - In `Sym.general` (`Core.lean:7194`): preserve `wrote := s.wrote`, `range := s.range` (zero
    branching; `first` already cleared both whenever `!(p.keepWrote && p.wrote.isNone)`).
  - In `arriveCommon` (`Core.lean:7376`): check
    `first.wrote.all fun e => s.wrote.contains e` and
    `(match first.range with | none => true | some rg => s.range == some rg)`.
    When `keepWrote = false` or `p.wrote.isSome`, `first.wrote = []` and `first.range = none`, so
    both checks are vacuously `true` and existing behavior is preserved identically.
  - Compiler (`lang/ode_hl.py`, Alice only): emit `keep-wrote` automatically on loops and joins
    that have no `writes` clause and whose body performs no stores to output parameters and no
    calls to functions with output or frame-buffer writes.
- **Option B (Alternative — unconditionally preserve `wrote`/`range` when `p.wrote.isNone`):**
  Rejected because a loop with no `writes` clause that writes `out[i]` after a prior store
  `out[0]` would carry `(out, 0, v)` into `s.wrote`, causing `keepWrote` in `symMemStore` to
  refuse `out[i]` (`a write at a place not known apart from one written before`).
- **Soundness (`SoundLoop.lean`):**
  Exact parallel to `frameRuns` in `AtPlace`, `general_wf`, `general_holds`, `generalize_sound`,
  `arrive_sound`, `joinFirst_props`, `general_holds_join`, and `arriveJoin_sound`, reusing the
  existing `RangeHolds.agree` lemma (`SoundLoop.lean:842`).

### 3. Facts-Aware `wroteAt`

- **Verifier (`Core.lean:3674`, `verify2-rs/src/verify.rs`):**
  Pass `facts : List Row` into `wroteAt`, checking `constOf facts (Lin.sub o place) = some 0`
  instead of `Lin.isConst (Lin.sub o place) = some 0` (used by `written`, `filled`,
  `wroteTailCount`, and `wroteHeadCount`). `constOf` checks `Lin.isConst` first, so constant
  offsets take the exact same fast path.
- **Soundness (`SoundList.lean:227`):**
  `wroteAt_spec` takes `(hf : ∀ f ∈ facts, f.holds ρ)` and invokes existing `constOf_sound`
  (`SoundLin.lean:214`) to prove `ev ρ o = ev ρ place` (~5 lines).

### 4. Forwarding Byte-List Definitions (`isEachDef` + `resolveEachCall`)

- **Verifier (`Core.lean:3785, 3865, 7304`, `verify2-rs/src/verify.rs`):**
  - Pure syntactic pre-check `isEachDef (ctx : Ctx) : Nat → String → Bool` (fuel 8, matching
    `isByteEnsureValue` at `Core.lean:2746`; consumes zero proof items).
  - Monadic `resolveEachCall (ctx : Ctx) : Nat → List (String × SVal) → Sym → SExpr → V (String × List SVal × Sym)`
    called only when `isEachDef` holds, evaluating arguments hop-by-hop via `seval` until reaching
    the `.each` definition `(f', vs', s')`.
  - Shared by `symEnsure` (`ensures out = wrapper(...)`) and `evalRangeHeader`
    (`writes out[.. i] = wrapper(...)`), while keeping `rangeFor` direct-match fast path intact.
- **Soundness (`SoundList.lean`):**
  Prove `resolveEachCall_sound` once by induction on fuel via `Value.call` (~25 lines), then
  connect directly into `symEnsureFilled_sound`, `symEnsureRangeEquiv_sound`, and
  `evalRangeHeader_sound`.

## Meter Impact

- **Meter 1 (`paper/ODE.pdf`, EBNF, `.ode` syntax):** `+0` pages, `+0` EBNF productions, `+0`
  surface keywords.
- **Meter 2 (`Core.lean`, `verify2-rs`):** estimated `+30` lines in `Core.lean` (about `+6`
  `sameUse`, `+12` `keepWrote`, `+0` `wroteAt`, `+12` `resolveEachCall`), matching deltas in
  `verify2-rs`, zero open proof holes, zero heartbeat overrides, standard Lean axioms only, all 11 theorems
  in `proof-core/test_sound.py` preserved verbatim.

## Dual-Wirth Review

A 4-auditor zero-history Niklaus Wirth review (`$0.9492`: 2 Delta-Aware seeing `HEAD~5..HEAD` +
live Lean/Rust/prover slices + Quickstart, and 2 Fresh Cold-Room seeing zero history + live slices +
Quickstart + `paper/ode.typ`, across `anthropic/claude-sonnet-5.5` and `openai/gpt-6.2-sol`) audited
this proposal before any implementation edit.

### Auditor Verdicts
- **`wirth_prop_delta_sonnet55` (`claude-sonnet-5.5`):** Approve Items 1, 3, and 4 with shared
  helpers; reject Item 2 Option A (`Place.keepWrote` flag + parser keyword + compiler heuristic) in
  favor of flag-free Option 3 gated by full corpus replay.
- **`wirth_prop_fresh_sonnet55` (`claude-sonnet-5.5`):** Reject bundling all four changes together;
  approve Items 3, 4, and the verifier core of Item 1 with amendments, and replace Item 2 Option A
  with flag-free Option 3. Land as four separate commits in order `3 -> 4 -> 1 -> 2`.
- **`wirth_prop_delta_gpt62sol` (`gpt-6.2-sol`):** Approve Item 3 as a standalone patch using
  syntactic-first lookup with `constOf` fallback in `written` and `filled` while keeping
  `wroteHeadCount` and `wroteTailCount` purely syntactic; split and refine Items 1, 2, and 4
  separately.
- **`wirth_prop_fresh_gpt62sol` (`gpt-6.2-sol`):** Approve Item 3 as a standalone patch after
  soundness, parity, and replay gates; treat Items 1, 2, and 4 as separate design passes with
  explicit Lean/Rust parity and zero compiler-guessed flags.

### Concrete Amendments Adopted from All Four Audits
1. **Unbundle into four separate, independently verified commits in order `3 -> 4 -> 1 -> 2`.**
   Measure exact added/deleted lines in `Core.lean`, `Sound*.lean`, and `verify2-rs` per commit
   rather than relying on estimates.
2. **Item 3 (Facts-aware `wroteAt` — 4/4 unanimous approval):**
   - Scan `wrote` syntactically first (`Lin.isConst (Lin.sub o place) = some 0`) across the whole
     list, and fall back to `constOf facts (Lin.sub o place) = some 0` only on a syntactic miss.
     This guarantees zero performance regression on constant offsets and prevents a fact-equal
     entry from displacing an existing syntactic match.
   - Apply facts-aware `wroteAt` in `written` and `filled` (where the proof already requests a
     specific byte); keep `wroteHeadCount` and `wroteTailCount` syntactic so explicit-segment
     counts and existing certificates never shift.
3. **Item 4 (Single canonical forwarding resolver):**
   - Replace `isEachCall` and the private hop loop in `isByteEnsureValue` with one shared
     forwarding resolver (using `DEEP` fuel in Lean and Rust), canonicalizing at the single entry
     point of both `symEnsure` and `evalRangeHeader` so `writes` and `ensures` share one resolved
     definition identity.
   - Delete the "not forward to another `def`" diagnostic hint in `lang/ode_tool.py` in the same
     commit.
4. **Item 1 (Lean/Rust parity first for `sameUse`, then symmetric lookup + Alice multi-`held`):**
   - Reconcile the pre-existing Lean/Rust divergence (`Core.lean` `bestReachMatch` on
     `reachC.reverse` vs `verify2-rs/src/expr.rs` argument-equality scoring) onto one shared
     deterministic `sameUsePair` / `sameUseCands` helper used by `sameUse`, `ms`, and `ys` in both
     verifiers.
   - In `prove.py` (Alice only), audit `hard_refusal` / `furthest_root` / work-budget state around
     multi-`held` continuation retries rather than adding an arbitrary per-site constant.
5. **Item 2 (Drop Option A `Place.keepWrote` flag completely -> Flag-free Option 3):**
   - Delete `Place.keepWrote`, the `.stmt` keyword, `wroteScoped`/`rangeScoped`, and the compiler
     read-only heuristic.
   - Mirror `frameRuns`: `generalize` already preserves `s.wrote`/`s.range` on `first`, and
     `joinFirst` already inherits scope-valid `base.wrote`/`base.range` (never leaking first-branch
     stores into sibling branches). Keep `wrote` and `range` in `Sym.general` when `p.wrote.isNone`,
     check containment (`first.wrote ⊆ s.wrote` and `first.range` match) in `arriveCommon` when
     `p.wrote.isNone`, and gate landing on a full corpus replay proving zero accepted-program
     regressions (including the `symEnsure` `s.wrote.isEmpty` interaction).

## Acceptance Plan

1. Complete 4-auditor Dual-Wirth review of this proposal and record verdicts under
   `## Dual-Wirth Review` before editing `Core.lean`, `Sound*.lean`, or `verify2-rs`.
2. Implement approved regularizations identically in `Core.lean` + `Sound*.lean` and `verify2-rs`,
   plus prover/compiler support in `prove.py` and `lang/ode_hl.py`.
3. Add dual-ISA (`x86_64`, `arm64`), dual-verifier (`odeverify` + `ode-verify2`) positive and
   negative tests covering all four regularizations:
   - Symmetric `sameUse` + multi-`held` (inner counting loop feeding outer recurrence; wrong
     argument or swapped equality refused by both verifiers).
   - `keepWrote` (read-only inner loop preserving outer byte stores and `writes` range; inner
     loop that mutates output refused by both verifiers; non-`keepWrote` loop writing `out[i]`
     after `out[0]` still accepted).
   - Facts-aware `wroteAt` (`for` loop exiting with symbolic `rg.lo == 12` followed by constant
     `dst[12..15]` stores and a second `for` loop; missing byte refused by both verifiers).
   - Forwarding `def` (`def wrap(a) { inner(a + 1) }` in `ensures` and `writes`; wrong element
     or cyclic/non-`each` wrapper refused by both verifiers).
4. Replay frozen Crucible 17 Round-5 candidates (`Sol make_ranks`/`make_symbols`, `Astra plane`,
   `Astra arm64 make_ranks`, `Sol x25519 last_fold_bytes`) and record exact outcomes.
5. Refresh `paper/facts.json`, `paper/ode.typ`, `paper/ODE.pdf` (`21` pages, `test_paper.py`
   11/11 GREEN), run clean-`/tmp` causal mutation kills (`PRISTINE_AGAIN: GREEN`), and verify full
   test suite with `ODE_PROOF_CACHE=0`.
