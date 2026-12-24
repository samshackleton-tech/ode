# A small verification kernel in Ode

*December 22, 2026. Proposed (revised after Dual-Wirth review).*

Carol wants to run only machine code that meets an Accord contract she chose, without relying on
Python, Rust, or any producing toolchain. Today Ode has two independent verifiers — `odeverify`
(Lean 4, proved sound against the machine model) and `ode-verify2` (Rust, reading the same `.proof`
files). Neither is written in Ode itself.

We evaluated three designs for bringing the verifier into Ode:

1. **Port `Core.lean` as-is to Ode**, keeping the current `.proof` format unchanged.
2. **Add a second, smaller Ode kernel** with a new `.kproof` certificate format and `.btab` binary
   table format alongside the existing verifiers.
3. **Shrink the existing verifier in place into one explicit replay kernel** (one `.accord.proof`
   format, one small semantics), prove completeness on full-performance `b3stdin` first, and then
   implement the Ode verifier as a reader of that same format.

Following the Dual-Wirth review below, we recommend **Option 3**.

## Why not Option 1 or Option 2

`odeverify` grew by accretion across scalar arithmetic, SIMD BLAKE3, Linux syscalls, mutable byte
arrays, records, and 32-bit word tracking. Its implementation spans 14,034 lines of Lean
(`Core.lean` 8,998, `ExecVerify.lean` 1,393, `ExecRead.lean` 1,200, `Machine.lean` 1,036,
`Contract.lean` 882, `FnRead.lean` 525), and its independent Rust twin `ode-verify2` spans 21,508
lines.

- **Option 1 (port `Core.lean` as-is)** reproduces all of `Core.lean`'s implicit deductions
  (algebraic normalizers such as `symXorFlat`, `xorCancel`, `maskOverlap`, `symOrSmall`,
  `symAndFields`, `bitWidthBound`; five symbolic memory maps; four call-checking paths; two
  specification evaluators) inside Ode. Porting 14,000 lines of Lean into Ode with Accord contracts
  and Lean bridges would produce a huge codebase that nobody could read as a small kernel.
- **Option 2 (add `.kproof` and `.btab` alongside `.proof`)** is additive: it introduces a second
  proof format, a binary table compiler, and a third diverging verifier semantics without retiring
  the old ones. Worse, building the Ode kernel before proving the reduced rule set is complete on
  SIMD BLAKE3 risks discovering missing bit-level or memory-split rules late.

## Recommended design: Option 3 (one explicit replay kernel)

### 1. One format, one semantics

Keep the existing ELF delivery model: one `.accord` section and one `.accord.proof` section (with a
version header during migration; retire the old format once the corpus migrates). There is no
sidecar `.kproof` file and no `.btab` table compiler.

`Core.lean` already consumes explicit proof items (`proof`, `know`, `clear`, `tag`) and asks for
missing evidence via `need`. Its size comes from implicit normalizations inside the verifier that
omit proof steps. Under Option 3, we move those normalizations out of the verifier and into the
producer (`odeprove`):

- **Delete heuristics in place** from `Core.lean` and `ode-verify2` one at a time, replacing each
  implicit deduction with an explicit checked step in `.accord.proof`.
- **Unify memory** around one byte-level span representation with explicit split/join rules (so a
  word read across earlier byte writes, a scalar read from a vector spill, and mutable byte arrays
  all share one sound model).
- **Keep trace soundness complete:** retain explicit `clear` / `reveal` rules (proving equality to a
  permitted expression, never clearing a trace mark by assertion), check every memory address and
  control-transfer target for trace cleanliness, and preserve the two-run trace theorem
  (`verify_all_trace`).
- **Keep control flow derived from decoded bytes:** every feasible successor is checked (or proved
  infeasible by an explicit refutation); every `place` is checked on all incoming edges; cycles
  require a well-founded decrease, while acyclic joins do not.

Because `Core.lean` shrinks in place, its existing Lean soundness proof (`Sound*.lean`) shrinks with
it — every deleted heuristic deletes its soundness lemmas — instead of requiring a second proof from
scratch.

### 2. What already exists in Ode

Several pieces of the native Ode verifier are already built, compiled to x86-64 and AArch64, and
verified by both `odeverify` and `ode-verify2`:

| Component | Files | Ode lines | Status |
|---|---|---:|---|
| ELF64 object & executable reader | `examples/gate/{elf_gate,exec_gate}.ode` | 2,031 | Verified + Lean bridge |
| BLAKE3-256 contract-ID hashing | `examples/gate/{b3_hdr,b3_slice}.ode` | 1,179 | Verified + Lean bridge |
| One small function's object, contract, proof and code: `./ode-verify` | `examples/verifier/core/` | 4,862 | Verified; Lean theorem: what it accepts keeps its contract, in the sense of `odeverify` |
| 254-bit sparse linear rows & Farkas refutation | in git at `d38762d4`: `examples/verifier/core/row{_spec,}.ode` | 1,418 | Verified; `./ode-verify` no longer needs it |

Notes from the review to respect when wiring these together:
- **Exact contract matching:** Carol supplies a canonical `.acc` file directly; the kernel checks
  exact byte equality (or BLAKE3-256 digest equality) against the embedded `.accord`, and validates
  all types and definedness required by accepted specification constructs.
- **Full `.text` and loader binding:** For `ET_REL`, 100% of `.text` (including padding) and all
  call bindings are checked inside the verifier; for `ET_EXEC`, the theorem connects the loaded
  segments, permissions, entry point, and executed bytes to the verdict.
- **Bounded arithmetic in `row.ode`:** `row.ode` uses 254-bit signed integers in a fixed 128 KiB
  arena. Overflow, invalid row IDs, and arena exhaustion must always produce `refused`, never wrap
  or silently truncate, and every accepted combination/division must match mathematical integer
  arithmetic.

### 3. Target instruction decoding

Avoid both hardcoded per-instruction decoders (which turn `examples/decode/` into an obstacle when
tables grow) and an external `.btab` compiler in Carol's reliance set:

- **AArch64 first:** parse `arm64.tab` directly as text (or use a single reviewed canonical table
  artifact checked directly against `arm64-semantics`), checking at load that no two rows match the
  same 32-bit word and handling register 31 per operand role (`sp` vs. `xzr`).
- **x86-64 second:** share the same checked effect interface (`table.py` statement language), with an
  x86-64 decoder that handles prefixes, REX/VEX/EVEX, ModRM/SIB, displacements, and immediates
  explicitly rather than forcing x86-64 into AArch64's fixed-width scan.

### 4. Soundness anchor and bootstrap (no circular self-check)

Self-verification — running the compiled `ode-kernel` binary on its own ELF64 binary — is a valuable
**closure and regression test**, not a soundness anchor (an accept-everything binary also accepts
itself). The soundness anchor is:

1. **Lean soundness theorem:** proved with zero `sorry` and standard axioms only (`propext`,
   `Classical.choice`, `Quot.sound`), covering raw ELF bytes, decoder refinement, typed Accord
   reading, total correctness, and the two-run trace theorem.
2. **Outside check of the shipped native binary:** `odeverify` and `ode-verify2` independently
   verify the exact compiled native `ode-kernel` binary against its Accord contract, and Lean
   bridges that contract to the soundness theorem.
3. **Closure check:** the anchored native `ode-kernel` binary then verifies its own ELF64 binary and
   full-performance `b3stdin` with Python, Lean, Rust, and `odeprove` absent.

## Staged plan (completeness before Ode port)

- **Stage V1 — Shrink `Core.lean` & `ode-verify2` in place:** Remove dead verifier parts (`lane`
  places, unused `ExecVerify` helpers) and build a per-heuristic ledger of `Core.lean`. Move
  normalizations out to `odeprove` as explicit items in `.accord.proof`, shrinking `Core.lean`,
  `Sound*.lean`, and `ode-verify2` together.
- **Stage V2 — SIMD & `b3stdin` completeness gate:** Verify full-performance `b3stdin`
  (`examples/b3stdin/fast/`) on both x86-64 and AArch64 with the slimmed Lean and Rust verifiers,
  measuring actual certificate sizes and arena requirements (including 254-bit coefficient bounds and
  row-arena peak use).
- **Stage V3 — Narrow AArch64 Ode verifier + end-to-end Lean boundary:** Wire `elf_gate.ode` /
  `exec_gate.ode` + AArch64 table decoder + `row.ode` + canonical `.acc` reader + the slimmed scalar
  replay kernel in Ode, with the Lean byte-to-verdict soundness theorem in place from the start.
- **Stage V4 — Full Ode verifier (x86-64, SIMD, syscalls) + bootstrap:** Extend the Ode verifier to
  x86-64, word/SIMD DAG, and Linux syscalls; verify the native `ode-kernel` binary with `odeverify`
  and `ode-verify2`, then run the native binary on itself and on full-performance `b3stdin`.

## Acceptance tests

1. **Migration completeness:** Every currently `shown` program in the repository — including
   `all_zero`, `lang/test_words.py`, `examples/gate`, and full-performance `b3stdin` on both x86-64
   and AArch64 — is `shown` after regenerating proofs, with measured certificate sizes and arena
   high-water marks.
2. **Fail-closed mutation corpus:** Single-byte and field mutations of the ELF bytes, `.text`
   padding, contract bytes, call targets, certificate tags, Farkas multipliers, row IDs, and table
   rows must all be `refused`.
3. **Arithmetic & capacity boundaries:** Multipliers exceeding 254 bits, arena exhaustion, stale row
   IDs after rollback, and non-exact divisions must all be `refused`.
4. **Trace boundaries:** A branch, load address, store address, or loop count depending on data kept
   out of the trace must be `refused` unless permitted by `vartime` or a proved `reveal`/`clear`.
5. **Three-way differential parity:** Lean, Rust, and the native Ode verifier agree on the verdict
   across the full corpus and mutation set.
6. **Lean & bootstrap gate:** `test_sound.py` passes (zero `sorry`, standard axioms only); `odeverify`
   and `ode-verify2` verify the compiled native `ode-kernel` binary on both targets; then `ode-kernel`
   runs with Python, Lean, and Rust absent to verify itself and `b3stdin`.

## Dual-Wirth Review

Reviewed on December 22, 2026 via `crucible.py audit pub..HEAD --mode proposal` across four
independent reviewers (`wirth_prop_delta_gpt62sol`, `wirth_prop_fresh_gpt62sol`,
`wirth_prop_delta_sonnet55`, `wirth_prop_fresh_sonnet55`).

**Unanimous verdict on the initial draft:** All four reviewers rejected both Option 1 (verbatim port
of `Core.lean`) and Option 2 (additive `.kproof` + `.btab` + third diverging verifier), and all four
converged on **Option 3**.

**Key findings adopted in this revision:**
1. **One format, not two (all 4 reviewers):** Keep `.accord.proof` (versioned during migration, then
   retire v1) rather than introducing a sidecar `.kproof` format and keeping three different
   semantics alive.
2. **Shrink `Core.lean` in place before writing Ode code (both Sonnet reviewers; GPT agreed on
   explicit replay profile):** Prove completeness on SIMD `b3stdin` in the slimmed Lean/Rust
   verifiers first (Stages V1–V2), so `Sound*.lean` shrinks instead of being duplicated and no
   missing bit-level or memory-split rule is discovered late.
3. **Self-verification is a consistency check, not a soundness anchor (all 4 reviewers):** State the
   bootstrap chain honestly (Lean soundness theorem + outside verification of the compiled native
   binary by `odeverify` and `ode-verify2`; native self-check is a closure test afterward).
4. **No `.btab` table compiler in Carol's reliance set (all 4 reviewers):** Parse the text table or
   validate a fixed target table against the machine model; handle AArch64 register 31 per operand
   role and do not force x86-64 into AArch64's fixed-width scan.
5. **Close the full byte-to-verdict boundary early (both GPT reviewers):** Include `.text` padding,
   call binding, `clear`/`reveal`, address trace cleanliness, span split/join, and `row.ode`
   overflow/exhaustion checks in the design and in the first Ode milestone (Stage V3), not deferred
   to the end.

**Finding intentionally declined:** One reviewer proposed hard CI line-count caps (`<= 8.5k` Ode
lines, `<= 6k` Lean lines, `<= 24` rules). We omit hard caps and ratchets per project guidance and
rely on architectural discipline and measured tables instead.
