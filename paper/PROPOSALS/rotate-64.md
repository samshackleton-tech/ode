# Proposal: 64-Bit Rotation (`>>>` on `u64`)

- **Date:** 2026-12-28
- **Status:** Proposal implemented on branch `proposal/rotate-64` (amended after mandatory 4-model Dual-Wirth review; awaiting approval before merging to `main`). Extends `>>>` to `u64` in code and contracts, unifies the count range to `0 <= k <= width` for both `u32` and `u64`, and adds one 64-bit rotate row to each processor's instruction table. Does not change the proof file format or any existing contract hash.
- **What is asked.** May `x >>> k` rotate either a `u32` or a `u64` right by a constant `k` from `0` to its width (`0 <= k <= 32` for `u32`, `0 <= k <= 64` for `u64`), compiling to a single `ror` instruction on both x86-64 and AArch64 for `0 < k < width` (and elided to a move at `0` and `width`), and meaning `(x / 2^k) + (x % 2^k) * 2^(width - k)` in contracts?

## 1. Motivation: 64-bit ciphers and hashes

With whole wide stores and list-literal helpers in place, Ode already proves a 12-round 16-`u64` compression loop on both x86-64 and AArch64 — except for the rotations. Four widely used primitives need 64-bit rotation on every round:

- **BLAKE2b (RFC 7693):** rotates `u64` state words right by 32, 24, 16, and 63 in every quarter-round.
- **SHA-512 (FIPS 180-4):** rotates `u64` words right by 1, 8, 14, 18, 19, 28, 34, 39, 41, and 61.
- **SHA-3 / Keccak (FIPS 202):** rotates all 25 lanes of `[25]u64` by offsets in `0..63` (writing left rotation `x >>> (64 - r)` hits `x >>> 64` at lane `(0, 0)` where `r = 0`).
- **SipHash-2-4:** rotates four `u64` words by 13, 16, 17, 21, and 32 in every SipRound.

A BLAKE2b quarter-round written in Ode looks identical to the BLAKE3 quarter-round that Ode already verifies, with `u64` in place of `u32`:

```ode
spec fn g64(q: [4]u64, x: u64, y: u64) -> [4]u64 {
    let a1 = q[0] +% q[1] +% x
    let d1 = (q[3] ^ a1) >>> 32
    let c1 = q[2] +% d1
    let b1 = (q[1] ^ c1) >>> 24
    let a2 = a1 +% b1 +% y
    let d2 = (d1 ^ a2) >>> 16
    let c2 = c1 +% d2
    let b2 = (b1 ^ c2) >>> 63
    [a2, b2, c2, d2]
}
```

On `main`, Ode rejects `d := (d ^ a) >>> 32` with a type error because `>>>` rotates only 32-bit `u32` words. Writing `(d >> 32) | (d << 32)` instead emits three instructions where both processors have one, and forces both verifiers to prove bitwise-OR disjointness on every rotation.

## 2. Design

Every piece follows the existing 32-bit `>>>` design and the existing width-typed operators (`+%`, `-%`, `*%`), adding zero new syntax and zero proof-format lines.

### 2.1 Language and typing

The table below shows the single uniform rule for `x >>> k` in code and in contracts.

| Type of `x` | Allowed `k` | Result type | Meaning |
|---|---|---|---|
| `u32` (or bare integer literal in contracts) | constant `0 <= k <= 32` (known constant during verification) | `u32` | 32-bit right rotation: `(x / 2^k) + (x % 2^k) * 2^(32 - k)` (`x` at `k = 0` or `k = 32`) |
| `u64` | constant `0 <= k <= 64` (known constant during verification) | `u64` | 64-bit right rotation: `(x / 2^k) + (x % 2^k) * 2^(64 - k)` (`x` at `k = 0` or `k = 64`) |
| `u8`, `u16`, `nat`, or any other type | refused in code and in contracts | — | Coder writes `u32(x) >>> k` or `u64(x) >>> k` explicitly |

Allowing `0 <= k <= width` uniformly for both `u32` and `u64` in both code and contracts removes the previous asymmetry (`< 32` in code vs `<= 32` in contracts) and makes left rotation `x >>> (width - r)` total even when `r = 0` (as in Keccak lane `(0, 0)`). Lowering elides `k = 0` and `k = width` to a register move (zero rotate instructions), and raises an error if `e.bits` is unset rather than defaulting to 64-bit.

Refusing `u8`, `u16`, `nat`, and other operand types across the type pass (`ode2_type.py`), reference evaluator (`meaning.py`), and all three contract readers (`ode2_ocl.py`, `ExecRead.lean`, `exec_read.rs`) prevents silent width confusion while preserving every existing `u32` contract hash verbatim.

### 2.2 Processor instruction tables (one rotate instruction on each target)

The table below lists the single row added to each processor's instruction table.

| Processor | Table row | Assembly | Effect |
|---|---|---|---|
| x86-64 (`core/x86.tab`) | `ror64_ri` | `ror D64, I` (`REX.W C1 /1 ib` and `REX.W D1 /1` for `I = 1`, `I < 64`) | `D = ror64(D, I); cf = unknown` |
| AArch64 (`arm64/arm64.tab`) | `ror64_rri` | `ror D64, S64, I` (`EXTR Xd, Xs, Xs, #imm6`, `I < 64`) | `D = ror64(S, I)` |

On AArch64, `ArmAgree.agree_ror64_rri` proves `ror64_rri` against the AArch64 instruction semantics, directly paralleling `ArmAgree.agree_ror32_rri`. On x86-64, `ror64_ri` matches `ror32_ri` with `REX.W = 1` and `I < 64`. Code size for an interior count is one rotate instruction (plus a move on x86-64 when destination differs from source), and zero rotate instructions at `k = 0` or `k = 64`.

### 2.3 Contract meaning and symbolic verification

`Machine.lean` defines one concrete 64-bit rotation function used by both `Machine.prim "ror64"` and `Contract.binop ">>>"`:

```lean
def rotr64 (x n : Nat) : Nat := x / 2 ^ n + (x % 2 ^ n) * 2 ^ (64 - n)
```

For `0 <= x < 2^64` and `0 <= n <= 64`, `rotr64 x 0 = x`, `rotr64 x 64 = x`, and `rotr64 x n < 2^64`, coinciding bit-for-bit with 64-bit bitwise rotation. In `Contract.lean` (`binop`), `(bin >>> (.int a) (.int b))` is defined when `0 <= a < 2^64` and `0 <= b <= 64` as `.int (rotr64 a.toNat b.toNat)`.

All three contract translators (`lang/ode2_ocl.py`, `proof-core/ExecRead.lean`, `proof-core/verify2-rs/src/exec_read.rs`) share the same typing rule on `typeOf a`:
- `u64` -> emit `(bin >>> <number a> <number b>)` with type `u64` and form `number`.
- `u32` or literal -> keep the existing 32-bit `word` lowering.
- Any other type (`u8`, `u16`, `nat`, etc.) -> refuse.

Both verifiers share one symbolic rotation rule (`symRor64` + `symRor64By` in `Core.lean`, ~32 net lines; `sym_ror64` in `verify2-rs/src/expr.rs`, ~38 lines) used by both machine execution (`ror64`, limit `63`) and specification evaluation (`sror64`, limit `64`):
- If `k = 0` or `k = 64`: return `(x, s)` without allocating division witnesses.
- If `1 <= k <= 63`: call `let d := symDivide s x (2 ^ k)` and form `out := d.1 + 2^(64 - k) * d.2.1`. Push `0 <= out` and `out <= 2^64 - 1` onto `facts` only when not already `plain` in `facts`, so memoized hits add zero duplicate facts.

Because `symDivide` memoizes `(x, 2^k)` in `s.known`, evaluating `d >>> 32` in the specification hits the exact same quotient/remainder pair `(q, r)` created by executing `ror r64, 32` in machine code — proving directly matched rotations (with operand range already established) in **zero arithmetic proof lines**, **zero rotation-specific prover queries**, and **zero duplicate range facts**.

For 32-bit words, `wordTurn` and `wbin` (and their Rust counterparts `word_turn` and `w_bin`) similarly short-circuit `k = 0` and `k = 32` to the operand itself so elided `u32 >>> 0` and `u32 >>> 32` match the contract identically.

## 3. Alternatives considered

1. **Lower `u64 >>> k` to `(x / 2^k) + (x % 2^k) * 2^(64 - k)` in the contract readers without extending `binop`.**
   Avoids one line in `Contract.lean`, but pushes elaboration into three translators in the reliance set, duplicates arbitrary operand expressions `x` (or injects synthetic `let` bindings), bloats canonical `.acc` text, and fails to supply `[0, 2^64)` output bounds for chained rounds.
2. **Add a separate operator name (`>>>64` or `rotr64`).**
   Adds a second spelling where `+%`, `-%`, `*%`, and `>>` are already typed by their operand width (`u32` vs `u64`).
3. **Add a 64-bit `Word64` term-table domain parallel to 32-bit `Word`.**
   Unnecessary complexity: 64-bit `u64` operations (`+%`, `^`, `&`, `|`, `>>`, `*%`) already live in Ode's integer linear/known-op layer, and `ror64` reduces directly to `symDivide`, which is already proved sound.

## 4. Reliance set and verification plan

- **Proof format:** no change.
- **Existing contracts:** zero hash changes (verified by `test_meaning.py` and the full repository contract set).
- **Soundness:** one new primitive `ror64` in `Machine.lean` (+4 lines), `symRor64_sound` + shared `symRor64By_sound`/`_shape` in `SoundStep.lean` (+126 net lines, reusing `symDivide_sound` and proving `EV.sem` supplies `0 <= x < 2^64`), `sror64_sound`/`_shape` in `SoundSpec.lean` (+41 net lines), `u32` endpoint lemmas in `SoundEvalW.lean` (+11 net) and `SoundSpecW.lean` (+10 net), and `ArmAgree.agree_ror64_rri` in `arm64/agree/Agree.lean` (+136 lines).
- **Documentation:** `docs/QUICKSTART.md` §3 updated to state the single uniform `u32`/`u64` rule (`0..width` and `>>> (width - k)` for left rotation).

## 5. Prototype evidence (`proposal/rotate-64`)

The amended prototype on branch `proposal/rotate-64` (on top of `b2169c28`) implements every layer above with standard Lean axioms only, zero dead Lean definitions, and zero Rust warnings. The table below lists the exact Python-counted diff sizes and verification measurements on x86-64 Linux.

| Check | Measured result |
|---|---|
| Meter 1 (verifier kernel, contract reader, tables) | `Contract.lean` +1, `Machine.lean` +4, `ExecRead.lean` +9 net (`+12/-3`), `Core.lean` +32 net (`+34/-2`), `verify2-rs/src/` +61 net (`claims.rs` +5, `exec_read.rs` +10, `expr.rs` +38, `step.rs` +8), `core/x86.tab` +3, `arm64/arm64.tab` +2 |
| Meter 2 (soundness & Arm agreement proofs) | `SoundStep.lean` +126 net, `SoundSpec.lean` +41 net, `SoundEvalW.lean` +11 net, `SoundSpecW.lean` +10 net, `arm64/agree/Agree.lean` +136; `lake build` 99/99 jobs, `test_sound.py` 5/5, dead-definition check `[]` |
| Tests & differential checks | Rust `cargo test` 43/43 (0 warnings); `core/test_core.py` + `arm64/test_arm64.py` 12 passed / 4,236 subtests; `lang/test_meaning.py` 9 passed / 122+ subtests; `lang/test_words.py` 7 passed; `proof-core/test_claims.py` and full suite `suite2.sh` green |
| Corpus check (`35,273` queries) | `apart 0` between Lean and Rust; 2 decoder-only cases moved from "not in the table" to `.ror64 .rax 1` and `.ror64 .rax 4` in both verifiers; 0 other verdict changes |
| Full 12-round RFC 7693 BLAKE2b compression | Verified on both x86-64 and AArch64 against shared contract ID `a2oq3cpnemjztgf6rjaxsz4b4zmlrkevvcpygwhhufwpbkd5iona`: `verify2` 0.139 s (x86-64) / 0.145 s (AArch64), `odeverify` 2.099 s / 2.443 s; linked x86-64 `.so` matched `hashlib.blake2b("abc")` and `hashlib.blake2b("")` bit-for-bit |

## Dual-Wirth Review

Four independent fresh-context reviews (`crucible.py audit b2169c28..a5e08920 --mode proposal`: Delta and Fresh passes across `openai/gpt-6.2-sol` and `anthropic/claude-sonnet-5.5`) evaluated the initial prototype before amendment. All four endorsed width-typed `>>>` reusing the integer `symDivide` layer (rejecting separate `>>>64`/`rotr64` syntax, a `Word64` domain, and reader-side expansion) and converged on seven concrete amendments, all applied on `proposal/rotate-64`:

| Finding (reviewers) | Resolution applied on `proposal/rotate-64` |
|---|---|
| Asymmetric count ranges (`u32` `< 32` in code vs `<= 32` in contracts; `u64` `< 64` in both) break `x >>> (64 - r)` at `r = 0` (GPT Fresh, Sonnet Delta F7, Sonnet Fresh F1) | Unified to `0 <= k <= width` for both `u32` and `u64` in both code and contracts; `k = 0` and `k = width` elide to `mov` in code and identity in `symRor64`/`wordTurn`/`wbin` (machine tables stay `I < width`). |
| Non-idempotent range facts in `symRor64` doubled facts on memo hits (Sonnet Delta F3) | Guarded both `[0, 2^64 - 1]` range fact insertions with `!plain` in both `Core.lean` and `verify2-rs/src/expr.rs`, so repeated/memoized hits add zero duplicate facts. |
| Duplicated constant-count check between `symPrim2` and `sror64` (Sonnet Delta F2) | Factored shared `symRor64By` (`symRor64By_sound`, `symRor64By_shape`) used by both `symPrim2` (limit 63) and `sror64` (limit 64). |
| `nat` (and non-`int` types) and spec-side `u8`/`u16`/`nat` bypassed the `>>>` operand type check (GPT Delta, GPT Fresh, Sonnet Delta F5, Sonnet Fresh F3) | Checked `w not in (32, 64, LIT)` in both code and specs (`ode2_type.py`, `meaning.py`), and enforced the same `u32`/`u64`/literal rule identically across `ode2_ocl.py`, `ExecRead.lean`, and `exec_read.rs`. |
| Backend lowering risked silently defaulting a `>>>` with no width tag to 64-bit (Sonnet Delta F6, Sonnet Fresh F7) | Added fail-stop check in `lang/ode2_lower.py` requiring `expr.bits in (32, 64)` on `>>>`; verified `hl_ast.py` constant folding handles `0 <= b <= width` for both `>>>32` and `>>>`. |
| Proposal text showed a second `rotr64` definition with `if n == 0`, omitted `ExecRead.lean` from Meter 1, and gave smaller theorem counts in prose than in §5 (GPT Delta, Sonnet Delta F1/F3, Sonnet Fresh F2/F6) | Kept the single `Machine.rotr64` definition, itemized `ExecRead.lean` and `exec_read.rs` in Meter 1, and aligned all prose and table counts with `git diff --numstat`. |
| Quickstart §3 still described `>>>` as `u32` `0..31` only (GPT Delta, GPT Fresh, Sonnet Delta F9, Sonnet Fresh A1) | Updated `docs/QUICKSTART.md` §3 to document the uniform `u32`/`u64` `0..width` rule and `>>> (width - k)` left rotation. |
