# Proposal: Verified Mutable Byte Arrays Phase 1B + 1C — Call Frame Preservation, Loops/Joins, and `&mut [u8; N]` Helper Calls

**Status:** Approved design (Option 3′ — three sequenced landings A, B, C after 4-auditor Dual-Wirth review)
**Builds on:** `paper/PROPOSALS/mutable-byte-arrays.md` (Phase 1A shipped in `870a00c3`)

## 1. Motivation & Problem Statement

Phase 1A (`870a00c3`) shipped verified sparse updates to caller-owned `&mut [u8; N]` byte arrays
(`SVal.inRun`, `SVal.put`, `a with [i: v, ...]`, per-byte trace noninterference, O(k) verification
from 64 B to 1 MiB in `0.019 s`). Three deliberate Phase 1A boundaries block stateful pure-Ode
programs such as `ode-verify-ode` (`examples/verifier/core/`):

1. **Disjoint calls wipe `s.muts`:** `symCall` ends with `{ s' with muts := [] }`, discarding every
   caller `&mut [u8; N]` run even when the callee is a pure scalar function or writes only to a
   disjoint stack frame slot or another output run.
2. **Loops & joins wipe `s.muts`:** `generalize`, `generalizeJoin`, and `joinFirst` clear `muts := []`,
   preventing `for`/`while` loops or `join` points from reading or updating `&mut [u8; N]` runs.
3. **Helper calls cannot take a caller `&mut [u8; N]`:** `symCall` refuses passing a byte-mode
   `mutRun` to a callee, blocking modular decomposition of stateful libraries.

Phase 2 (local stack mutable byte arenas `frame var st: [u8; N]`) stays a separate follow-on
proposal after Landings A, B, and C prove sound and pass cold dual-ISA verification.

## 2. Design Options & Chosen Architecture (Option 3′)

- **Option 1 (Expand loops / inline helpers):** Rejected — scales with trip count, breaks variable-trip
  `while` loops, and prevents Bob-before-Alice independent composition.
- **Option 2 (Separate loop / join / call constructors):** Rejected — triples soundness work for three
  ways of establishing the same kind of byte-list value.
- **Option 3′ (Adopted — three sequenced landings, one constructor, one evaluator, explicit marks):**
  Sequence the work into three independently verifiable, soundness-proved landings with zero reliance
  creep and no heuristic search inside the verifier:

### Landing A (Report 280): Call Frame Rule for `&mut [u8; N]`
- **Core change:** Remove the unconditional `muts := []` wipe at the end of `symCall` in `Core.lean`
  (and `st.muts.clear()` in `verify2-rs/src/calls.rs`). Keep the existing guard refusing any callee
  output whose base is a caller `mutRun`.
- **Soundness:** Prove the call-frame disjointness lemma across all 6 call handlers (`symCallS`,
  `symCallB`, `symCallF`, `symCallW`, `symCallL`, plus scalar/explicit-list calls): for every
  caller `mutRun w` (`outs[w]? = some (_, r, n)`), every byte address `s0.reg r + k` (`0 <= k < n`)
  satisfies `c.inFrame (afterCall ...) a = false ∧ c.inOut (afterCall ...) a = false`. Because
  `postCallMarks` preserves `marks.mem` outside `c.inFrame` and `c.inOut`, BOTH `Holds.muts` AND
  `MutsMarksOk` survive every disjoint call intact — preserving full per-byte trace marks!
- **Meter delta:** +0 EBNF, +0 keywords, +0 `SVal`/`Sym`/`Place`/`SMarks` fields, +0 proof tokens,
  all 11 protected theorems intact.

### Landing B (Report 281): Loops & Joins via `SVal.mutCall` and `Place.muts`
- **One constructor (no mark flag inside values):** Add `SVal.mutCall (len : Nat) (f : String) (args :
  List SVal)` without an embedded `clean : Bool` so value identity (`BEq` and memo lookups) never
  conflates values with marks. Replace `Sym.inBytes` with `Sym.mutBytes : List (Nat × SVal × Row)`
  memoizing reads by immutable value identity + offset.
- **Strict witness discipline:** A deferred `.mutCall` only enters `Sym.muts` with a `SVal.valid`
  existence witness derived from a checked arrival (`AtPlace` concrete memory bytes of length `len`)
  or a callee postcondition (`c.post`) — never from guessing `expectedLen` alone.
- **One evaluator, deterministic spec-side unfolding:** Replace eager `sevalMut` with the single lazy
  evaluator (zero duplicated evaluator code). Unfold only the spec side in `mutEq` (bounded by
  `DEEP = 200`, or explicit proof opening if needed), avoiding verifier backtracking or heuristic
  search divergence between Lean and Rust. Restrict v1 nested byte-list arguments to named/let-bound
  variables (`old(st)` or `let`-bound byte lists).
- **Explicit place cleanliness (`mut NAME EXPR [quiet]`):** Add `Place.muts : List (String × SExpr ×
  Bool)` with wire form `mut NAME EXPR` (value only) or `mut NAME EXPR quiet` (requires `mutAllClean`
  on EVERY arriving path — entry, back-edge, and all join arms — and grants clean whole-run marks at
  the generalized head). Eliminates first-arrival arm-order dependence and requires **zero** new
  `SMarks` fields!
- **Meter delta:** +1 proof-place production (`place_item ::= ... | 'mut' IDENT expr ['quiet']`),
  +0 Ode keywords, +0 Ode/`.acc` productions, +0 `t` opcodes.

### Landing C (Report 282): Compositional `&mut [u8; N]` Helper Calls (`symCallMut`)
- **Single eligibility predicate shared by Lean and Rust:** Full-run exact offset `0`, exact length
  `n == n_o`, single byte-mode `inout` run (`c.inouts = [(run_o, ro, n_o)]`, `c.outs = [(run_o, ro,
  n_o)]`, empty `ensuresW`/`outBounds`/`fixeds`/`valArrays`/`mbounds`/`lanes`), optional scalar return
  (`c.returns` / `c.result`), evaluated inside the common `symCall` pipeline (`callPreOk` +
  `callDisjointOk` + `callQuiet` + `postCallMarks`) — not a separate parallel calling convention.
- **Pre-call snapshot binding:** Bind `run_o := mvCur` (caller's pre-call value) in `cenv` for both
  the output postcondition and any scalar `returns` expression (`ensures result == old(st)[i]`).
- **Trace marks:** Extend `callQuiet` so a `trace` callee `&mut` parameter accepts a caller `mutRun`
  satisfying `mutAllClean`; drive `postCallMarks`'s existing `cleanOut` bit from proved post-call
  cleanliness rather than stamping historical `.put` flags.

## 3. Reliance & Soundness Accounting

- **All 11 protected theorems in `proof-core/test_sound.py`:** 100% character-for-character intact.
- **Axioms:** Standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]` only. Zero open
  proofs, zero custom axioms, zero `native_decide`, default heartbeat budget.
- **Reliance boundary:** Identical to Phase 1A (`Contract.lean` + `Core.lean` + `Sound*.lean` +
  independent Rust `verify2-rs` mirror + shared Python binding). Rust parity is established by
  differential testing on identical statement and proof bytes, not by the Lean theorem.

## 4. Acceptance Controls (Cold `ODE_PROOF_CACHE=0`, `--verifier both`, x86-64 + AArch64)

- **Landing A:**
  1. `&mut [u8; 64]` caller writes byte(s), calls a pure scalar helper AND a frame-output helper,
     writes/reads again, and verifies `ensures st == ...` on both ISAs and both verifiers.
  2. Two caller `&mut [u8; 16]` runs: call updates neither (or updates a third `&out` run), both
     runs keep exact values AND per-byte trace marks (clean byte stays clean; dirty byte stays dirty
     and branching on it is refused with `"kept out of the trace"`).
  3. Passing a caller `mutRun` (or interior offset `st + 8`) as a callee `&out` / `&mut` stays
     explicitly refused by both verifiers.
- **Landing B:**
  4. `for` and `while` loops over `&mut [u8; 65536]` (`n = 0`, `n = 65536`, symbolic `n`, readback
     of written bytes, read-only preservation loop), plus negative entry/back-edge/missing/duplicate
     `mut` refusals.
  5. Explicit `join` with differing arms via spec-side `if`, both arm orders, clean vs dirty mixed
     arrivals (verifies without `quiet`; false `quiet` or dirty branch refused), branch-local row
     non-leakage.
  6. Direct-wire negative controls for missing/scalar/wrong-length `.mutCall` applications and
     fuel boundary parity between Lean and Rust; cold verification `< 1 s` for 64 KiB sparse fill
     with zero scan over array length.
- **Landing C:**
  7. Helper `step_once(&mut st, i, v) -> old_val` called twice and inside a loop (second call
     observes first call's update without unfolding callee).
  8. Bob-before-Alice independent composition against canonical `.acc` followed by Carol dual-audit.
  9. Negative controls: offset > 0, length mismatch, aliased regions, dirty caller run passed to
     `&mut [trace u8; N]` helper (`callQuiet` refusal), combined return using post-call state as `old`.

## 5. Dual-Wirth Review

A 4-auditor zero-history Niklaus Wirth review (`$1.0711`: Delta-Aware and Fresh Cold-Room across
`openai/gpt-6.2-sol` and `anthropic/claude-sonnet-5.5`) reviewed the initial single-shot draft and
converged cleanly on **Option 3′** (adopted above):

1. **Sequence into three green landings (A: call frame rule, B: loops/joins with `mutCall`, C:
   `symCallMut`):** Ships the immediate call-frame win cleanly with zero new constructors or syntax,
   then isolates loop/join soundness and callee-`&mut` soundness cleanly.
2. **Keep marks out of `SVal` values and eliminate first-arrival place inference:** Drop `clean :
   Bool` from `.mutCall` (preventing value-equality/memo conflation) and replace `SMarks.mutq` +
   first-arrival inference with explicit per-clause `mut NAME EXPR [quiet]` (eliminating arm-order
   dependence and clean-entry/dirty-back-edge false rejections).
3. **Strict witness discipline for `.mutCall`:** Never treat guessed `expectedLen` as a `Value`
   existence proof; introduce `.mutCall` into `Sym.muts` only with an arrival or callee-postcondition
   witness.
4. **One evaluator & deterministic unfolding (no verifier search):** Replace eager `sevalMut` with
   one lazy evaluator and restrict unfolding to a single deterministic spec-side rule so Lean and
   Rust never diverge.
5. **Prove call preservation from full write footprint:** Prove `c.inFrame = false ∧ c.inOut = false`
   over every caller `mutRun` byte across all 6 call handlers rather than relying on `findOut` alone.
6. **Honest Meter & reliance accounting:** Count `mut NAME EXPR [quiet]` as +1 proof-place production,
   state the "no scan over declared array length" complexity claim accurately, and separate verifier
   audit time from proof discovery time.
