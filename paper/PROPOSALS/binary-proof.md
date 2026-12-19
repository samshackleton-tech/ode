# Proposal: Sparse Binary Proof Format (`\x00APF\x01`) for `.accord.proof`

**Status:** Reviewed — 4–0 Dual-Wirth consensus: **reject APF v1 binary-only while `STATEMENT` stays
ASCII; adopt Option 3′ + unit-sum** (sparse per-function row dictionary `d K [COL:COEF]...` +
atomic `q` / `qdead` lines in plain ASCII).
**Touchstones:** Niklaus Wirth (minimal decoder, TOOWTDI, zero redundant parsing), Shannon/Kolmogorov
proof-as-compressed-derivation, Meter 1 (`paper/ODE.pdf`) and Meter 2 (`proof-core/Core.lean`,
`Arithmetic.lean`, and all 11 protected theorems in `proof-core/test_sound.py` = +0 lines;
net negative lines in `Reader.lean`, `ExecReader.lean`, and `verify2-rs/src/parser.rs`).

## 1. Motivation and Measured Evidence

Today, `.accord.proof` stores proofs as line-oriented ASCII records where every arithmetic premise
row (`r CONST c0 c1 ... cN`) is written as a dense, zero-padded decimal vector. Measuring real
compiled ELF64 objects reveals severe size and parsing bloat:

| Program | `.text` | Current ASCII `.accord.proof` | `proof / text` | `r` share | `% zero coeffs` | Sparse binary + row dict + unit-sum | Shrinkage | `bin / text` | `zlib -9` (ref) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `b3_finish128` (AVX-512) | 39,384 B | 38,684 B | 1.0× | 56% | — | **14,029 B** | 2.8× | **0.4×** | 3,338 B |
| `b3_slice_256` | 7,281 B | 54,948 B | 7.5× | 62% | — | **17,443 B** | 3.2× | **2.4×** | 4,086 B |
| `arm64_decode_word` | 4,712 B | 116,088 B | 24.6× | 71% | — | **15,392 B** | 7.5× | **3.3×** | 4,769 B |
| `x86_decode_one` | 14,480 B | 431,766 B | 29.8× | 71% | 89.0% | **48,353 B** | 8.9× | **3.3×** | 14,971 B |
| `exec_gate` | 12,871 B | 320,383 B | 24.9× | 67% | — | **58,354 B** | 5.5× | **4.5×** | 12,461 B |
| `elf_gate` | 10,303 B | 374,880 B | 36.4× | 73% | — | **53,228 B** | 7.0× | **5.2×** | 12,021 B |
| `refute_check` | 12,729 B | **3,470,282 B** | **272.6×** | **92%** | **97.4%** | **143,655 B** | **24.2×** | **11.3×** | 51,854 B |

Three root causes account for almost all of the bloat—and make the verifier *more* complex rather
than simpler:

1. **Dense zero-padded `r` rows:** In `refute_check`, 97.4% of all coefficients across 12,748 `r`
   lines are literal `0` tokens (`89.0%` in `x86_decode_one`). Both `odeverify` and `ode-verify2`
   must tokenize and parse millions of ASCII `'0'` characters.
2. **Repeated premises across derivations in the same function:** In `refute_check`, 12,748 `r`
   lines contain only 1,347 distinct rows (`9.5×` duplication); in `x86_decode_one`, 5,957 `r`
   lines contain only 729 distinct rows (`8.2×` duplication).
3. **ASCII parsing overhead in every verifier:** Every independent verifier (Lean `Reader.lean`,
   Rust `verify2-rs/src/parser.rs`, and the upcoming pure-Ode verifier in `examples/verifier/`)
   must implement decimal/hex integer parsers, CRLF/whitespace/EOF normalization, parenthesis-balanced
   S-expression parsing, and string tag matching. In `examples/arith/refute.ode`, ASCII tokenization
   alone took ~120 lines of proof-carrying code.

### Why Binary Achieves *Both* a Simpler Verifier and Shorter Proofs

- A general-purpose lossless decompressor (`zlib`/`zstd`) inside the verifier would shrink proofs
  further (~3×), but adds a decompressor to the verifier's reliance set. We explicitly reject
  general-purpose compression inside the verifier.
- By contrast, a **sparse binary wire format with a per-function row dictionary** is a pure Pareto
  improvement:
  - **Simpler decoder:** 1-byte opcodes + unsigned/zigzag LEB128 varints replace ASCII whitespace,
    CRLF edge cases, decimal sign/digit parsing, and string tag comparisons.
  - **100% order-independent of `s.facts`:** Each `DEF_ROW` still encodes a concrete `Row` (checked
    for membership in `s.facts` by `Arithmetic.allAmong`), so proofs remain completely independent
    of internal verifier fact-list ordering.
  - **Zero changes to `Core.lean`, `Arithmetic.lean`, or any of the 11 protected Lean soundness
    theorems (`test_sound.py`):** Every binary record decodes into the exact existing Lean `Item`,
    `Row`, `Step`, `Place`, `Check`, `SExpr`, and `ExecProof` structures.

## 2. Options Compared

| Option | Description | Size (`refute_check`) | Verifier complexity | TOOWTDI |
|---|---|---:|---|---|
| **Option 1 (Proposed): Binary-only `.accord.proof` (`\x00APF\x01`)** | Replace ASCII proof parsing in `odeverify`, `ode-verify2`, and `ExecReader` with one sparse binary reader + `ode proof-dump` (outside reliance set) for human reading. Keep `STATEMENT` text as-is. | **~144 KiB** (24× smaller; `x86_decode` 48 KiB, `b3_finish128` 14 KiB) | Smaller/simpler proof reader; **+0 lines** in `Core.lean`/`Arithmetic.lean` | **Yes** — one proof format |
| **Option 2: Dual format (ASCII + binary)** | Magic `\x00APF\x01` dispatches to binary, otherwise ASCII. | ~144 KiB | **Worse** — doubles proof parser surface & differential test matrix | **No** — two formats in reliance set |
| **Option 3: Sparse ASCII (`r CONST col:coeff ...`)** | Keep text lines, make `r`/`k` sparse. | 604 KiB (5.7×) | Still keeps full ASCII/CRLF/S-expr parser + ~4× larger than binary | Yes, but leaves 4× size and full ASCII parser on the table |
| **Option 4: Flat Farkas / rewrite `Arithmetic.lean`** | Replace binary `Step (i,a,j,b,d)` in `Arithmetic.lean` with flat weighted sum + cut step. | ~144 KiB | Touches `Arithmetic.lean` and `refutes_sound` (protected theorem) | Unnecessary — a reader-only `PROOF_UNIT_SUM` shorthand gets the same bytes with **0** `Arithmetic.lean` changes |

## 3. Exact Binary Wire Specification (`APF v1`)

### 3.1 Framing & ELF `.accord.proof` Container

- Every binary proof stream begins with the 5-byte header:
  ```
  0x00  0x41 ('A')  0x50 ('P')  0x46 ('F')  0x01 (version 1)
  ```
- Leading `0x00` guarantees zero collision with UTF-8 helper headers (`=== accord-helpers ===\n`).
- For multi-function `.o` libraries with private helpers, `.accord.proof` keeps its existing
  envelope:
  ```
  === accord-helpers ===\n
  order: h0 ... accord_<52>\n
  <canonical helper .acc text>\n
  === accord-proof ===\n
  <binary APF v1 payload>
  ```
  (`split_proof_bundle` already returns raw `bytes` after `=== accord-proof ===\n`.)
  Single-function `.o` objects and linked `ET_EXEC` binaries store the `<binary APF v1 payload>`
  directly as the entire `.accord.proof` section.
- Strict EOF rule: decoding must consume **every byte** through EOF; trailing bytes or truncated
  records are refused.

### 3.2 Primitive Encodings

1. **`uleb` (unsigned integer `Nat`):** Standard LEB128 (7 payload bits per byte, little-endian,
   bit 7 = continuation). To eliminate non-canonical malleability, require **minimal encoding**:
   if a multi-byte `uleb` ends in `0x00`, refuse (`"non-canonical varint"`). Bound shift/length
   against remaining bytes (and a deterministic byte-length cap, e.g., 16 bytes for `u64`/indices
   and 64 bytes for arbitrary-precision arithmetic row constants/coefficients/divisors so malformed
   inputs cannot exhaust memory).
2. **`sleb` (signed integer `Int`):** ZigZag encoding `z = if n >= 0 then 2*n else 2*(-n) - 1`
   encoded as a minimal `uleb`. Decoding `n = if z % 2 == 0 then z/2 else -((z+1)/2)` is branch-minimal
   and works identically in Lean `Int`, Rust `BigInt`, and unsigned Ode!
3. **`str` (UTF-8 identifier/string):** `uleb(byte_len) || utf8_bytes` (validated UTF-8, no NUL).
4. **`sparse_row` (linear inequality `k + sum c_i * v_i >= 0`):**
   ```
   sleb(k) || uleb(nnz) || [ uleb(col_delta), sleb(coeff) ] * nnz
   ```
   - `col_0 = col_delta_0`; for `m >= 1`, `col_m = col_{m-1} + 1 + col_delta_m` (strictly
     increasing column indices enforced by construction—duplicate columns are unrepresentable!).
   - Require `coeff != 0` for every entry (refuse explicit zero entries for canonicality).
   - Decodes directly to Lean `Row { constant := k, coeff := dense_array_up_to_last_col }` (or
     sparse `Row` in Rust `verify2-rs` — matching Rust's native `Vec<(usize, Int)>` directly!).
   - **Important safety cap:** Refuse `col_m` exceeding a fixed upper bound (e.g., `65536`) so a
     maliciously huge `col_delta` cannot force Lean's dense `Row.coeff` array to OOM!
5. **`sexpr` (binary `SExpr` AST — replaces ASCII S-expressions in proof records):**
   1-byte node tag:
   - `0x00`: `num(sleb)`
   - `0x01`: `name(str)`
   - `0x02`: `bin(op_id_or_str, a: sexpr, b: sexpr)`
   - `0x03`: `ifx(c: sexpr, a: sexpr, b: sexpr)`
   - `0x04`: `index(a: sexpr, i: sexpr)`
   - `0x05`: `call(f: str, argc: uleb, args: sexpr[argc])`
   - `0x06`: `list(n: uleb, items: sexpr[n])`
   - `0x07`: `letx(x: str, e: sexpr, rest: sexpr)`
   - `0x08`: `each(e: sexpr, x: str, a: sexpr, b: sexpr)`
   - `0x09`: `slice(a: sexpr, lo: sexpr, hi: sexpr)`
   - `0x0A`: `withx(a: sexpr, n: uleb, puts: sexpr[n])`
   - `0x0B`: `record(n: uleb, (field: str, val: sexpr)[n])`
   - `0x0C`: `field(e: sexpr, name: str)`
   - Explicit recursion depth cap (e.g., `256`) so malicious inputs cannot overflow the stack.

### 3.3 Record Opcodes

Per-function state maintained by the decoder (identical in Lean `Reader.lean` and Rust `parser.rs`):
- `curFn : Option String`, `rowDict : Array Row` (cleared on every `FOR`), `block : BlockKind`.
- `rowDict` lookup: `refRow(id)` checks `id < rowDict.size` (else refuse).

#### Function & Arithmetic Records (used in both pure functions and `_start`)

| Opcode | Name | Payload | Decodes to |
|---|---|---|---|
| `0x01` | `FOR` | `name: str` | Start proof section for `name`; clear `rowDict` |
| `0x02` | `DEF_ROW` | `row: sparse_row` | Append `row` to `rowDict` |
| `0x03` | `PROOF_GROUP` | `nr: uleb, rids: uleb[nr], ns: uleb, steps: (i, a, j, b, d: uleb)[ns]` | `Item.proof [rowDict[id]...] steps` (requires `nr >= 1`; `d >= 1` checked by `Step`) |
| `0x04` | `PROOF_UNIT_SUM` | `nr: uleb, rids: uleb[nr]` | Shorthand (`nr >= 2`) for unit-weight chain `(0,1,1,1,1), (nr,1,2,1,1), ..., (2*nr-3,1,nr-1,1,1)` -> `Item.proof` |
| `0x05` | `KNOW_ROW` | `rid: uleb` | `Item.know rowDict[rid]` |
| `0x06` | `TAG` | `tag_id: u8, n: uleb` | `Item.tag (tagName tag_id) n` (closed 18-tag table `0..17`; unknown `tag_id` refused) |
| `0x07` | `CLEAR` | `pc: uleb, reg: str, expr: sexpr` | `Item.clear pc reg expr` |

Closed `tag_id` table (`0..17`):
`0=eq, 1=lt, 2=gt, 3=ge, 4=exact, 5=wrap, 6=live, 7=dead, 8=hold, 9=held, 10=open, 11=open_eq, 12=same, 13=samebyte, 14=each, 15=next, 16=split, 17=neq`.

#### Pure-Function Place / Join / Check Records (`0x10 .. 0x1F`)

| Opcode | Name | Payload |
|---|---|---|
| `0x10` | `PLACE` | `pc: uleb` |
| `0x11` | `JOIN` | `pc: uleb` |
| `0x12` | `CHECK` | `pc: uleb` |
| `0x13` | `NAME` | `name: str, reg: str` |
| `0x14` | `SLOT` | `name: str, off: sleb` |
| `0x15` | `KEEP` | `n: uleb, regs: str[n]` |
| `0x16` | `KEEP_SLOT` | `n: uleb, offs: sleb[n]` |
| `0x17` | `DROP_SLOT` | `n: uleb, offs: sleb[n]` |
| `0x18` | `DROP_WROTE` | *(empty)* |
| `0x19` | `KEEP_VEC` | `n: uleb, regs: str[n]` |
| `0x1A` | `MARKED` | `n: uleb, regs: str[n]` |
| `0x1B` | `MARKED_RESULT` | `n: uleb, regs: str[n]` |
| `0x1C` | `MARKED_FRAME` | `n: uleb, offs: sleb[n]` |
| `0x1D` | `MARKED_FRAME_RESULT` | `n: uleb, offs: sleb[n]` |
| `0x1E` | `FACT` | `expr: sexpr` |
| `0x1F` | `DECREASES` | `expr: sexpr` |
| `0x20` | `LANE` | `x: str, nr: uleb, regs: str[nr], f: str, args: sexpr` |
| `0x21` | `CELL` | `off: uleb, x: str, expr: sexpr` |
| `0x22` | `WROTE` | `is_pre: u8 (0|1), run: str, f: str, args: sexpr, bound: sexpr` |

#### Executable `_start` Proof Records (`0x30 .. 0x3D`, valid ONLY inside `FOR "_start"`)

| Opcode | Name | Payload |
|---|---|---|
| `0x30` | `EPLACE` | `pc: uleb` |
| `0x31` | `EJOIN` | `pc: uleb` |
| `0x32` | `ENAME` | `name: str, reg: str` |
| `0x33` | `ESLOT` | `name: str, off: sleb` |
| `0x34` | `EKEEP` | `n: uleb, regs: str[n]` |
| `0x35` | `EKEEP_SLOT` | `n: uleb, offs: sleb[n]` |
| `0x36` | `EFACT` | `expr: sexpr` |
| `0x37` | `EDECREASES` | `expr: sexpr` |
| `0x38` | `ESPAN_IN` | `off: sleb, st_rid: uleb, ln_rid: uleb` |
| `0x39` | `ESPAN_SP` | `off: sleb, sz: uleb, expr: sexpr` |
| `0x3A` | `ELIVE` | *(empty)* |
| `0x3B` | `EDEAD_PROOF` | *(same payload as `PROOF_GROUP` -> `EItem.dead`)* |
| `0x3C` | `ESPLIT` | `pc: uleb, rid: uleb` |
| `0x3D` | `EFOLD` | `pc: uleb, off: sleb, defName: str, br: u8, peel: u8, expr: sexpr, has_row: u8, [rid: uleb]` |

*(Note how `EDEAD_PROOF` (`0x3B`) eliminates the stateful `pendingDead` flag completely: a dead-branch refutation is one atomic record!)*

### 3.4 Prover Interaction (`odeprove` & `prove.py`) and Human Inspection (`ode proof-dump`)

- **Interactive proof discovery (`odeprove` + `prove.py`)** is outside Carol's and Bob's reliance
  set. `prove.py` can continue discovering candidate proofs internally and serialize the finished
  `.proof` file (and `.accord.proof` ELF section) in APF v1 binary, while `odeprove` accepts the
  same APF v1 binary on `HEAD` / `--locate` / `--outline` (or keeps its internal line-pipe for
  incremental `lines N` queries only inside `ProveMain.lean`, never in `odeverify`!).
- **Library composition (`lang/ode_lib.py` / `ode_audit.py`):** Remapping a library proof's
  function symbol (`accord_<id>` → `b1__entry`, `h0` → `b1__h0`) in APF v1 is cleaner and safer
  than text regexes: decode records, rename `FOR` / `sexpr` call names, re-encode!
- **Human inspection (`ode proof-dump FILE`):** A small non-reliance disassembler prints any
  `.proof` file or embedded `.accord.proof` ELF section in human-readable text (like `objdump`
  for `.text`), including per-function byte & opcode histograms.

## 4. Soundness, Meter Impact, and Risks

- **Soundness:** Zero changes to `Core.lean`, `Arithmetic.lean`, `Contract.lean`, `ExecVerify.lean`,
  `Sound*.lean`, or any of the 11 protected theorem statements in `proof-core/test_sound.py`.
  `PROOF_UNIT_SUM` expands inside the reader to the exact same `Item.proof` that `Core.lean`
  already checks via `Arithmetic.refutes`.
- **Lean-vs-Rust parity:** Both `Reader.lean` / `ExecReader.lean` (Lean) and `verify2-rs/src/parser.rs`
  / `exec.rs` (Rust) implement the exact same APF v1 opcode table, minimal-`uleb` rule, `col_m` cap,
  `sexpr` depth cap, and strict EOF check. Differential fuzzing / mutation tests verify 100%
  identical acceptance and refusal across malformed/truncated/non-canonical binary inputs.
- **Meter 1:** Update §5 / §6 / Appendix B in `paper/ode.typ` (+0 pages; replaces ASCII proof table
  with concise APF v1 record summary).
- **Meter 2:** `+0` lines in `Core.lean` / `Arithmetic.lean` / `Sound*.lean`; net ~0 lines in
  `Reader.lean` + `ExecReader.lean` and `verify2-rs` (ASCII proof parsing deleted, binary proof
  decoder added).

## 5. Open Questions for Dual-Wirth Review

1. **TOOWTDI (Option 1 binary-only vs Option 2 dual ASCII+binary):** Should `odeverify` and
   `ode-verify2` accept **only** APF v1 binary proofs (deleting ASCII proof parsing completely from
   both verifiers, with a small Python encoder helper for unit tests), keeping `STATEMENT` as ASCII?
2. **Row dictionary (`DEF_ROW`) scope & bounds:** Should `rowDict` reset per `FOR` function (as
   proposed, making per-function extraction/splicing in `ode_lib.py` and `ExecReader` trivial and
   self-contained!), and what exact deterministic caps should guard `col_m`, `rowDict.size`,
   `uleb` byte length, and `sexpr` recursion depth against hostile/corrupt proof files?
3. **Register & `binop` encoding (`str` vs `u8`):** In `NAME`/`KEEP`/`CLEAR` and `sexpr.bin`, is
   encoding register names and binary operators as `str` simpler and less brittle across dual ISAs
   (x86-64 + AArch64) than adding ISA-specific register tables to the wire format, given `place`/
   `fact`/`keep` are already <5% of binary proof bytes?
4. **Helper `.acc` envelope in `.accord.proof`:** Should multi-function `.o` libraries keep the
   clean UTF-8 `=== accord-helpers ===` / `=== accord-proof ===` prefix followed by `\x00APF\x01`,
   or carry helper metadata inside APF v1 itself?
5. **Prover-only `odeprove` incremental pipe:** Is keeping `ProveMain.lean`'s stdin `lines N`
   incremental protocol text-based (outside all verifiers' reliance sets) while `odeverify` and
   `ode-verify2` are strictly binary-only a clean separation, or should `ProveMain.lean` also speak
   binary?

## 6. Dual-Wirth Review and Adopted Design (Option 3′ + Unit-Sum)

**Verdict: 4–0 unanimous across Delta-aware and Fresh zero-history reviews (Sonnet 5.5 and
GPT-6.2 Sol) — reject APF v1 binary-only while `STATEMENT` remains ASCII; adopt sparse
per-function row-dictionary ASCII (`d` + atomic `q` / `qdead`).**

### Unanimous Findings

1. **Confounded comparison fixed:** Our initial table compared dense ASCII against *four* bundled
   changes (sparsity + row dictionary + atomic groups + unit-sum + binary). Keeping `STATEMENT`
   ASCII while switching `.proof` to binary would put **two** `SExpr` grammars and **two**
   tokenizers into the reliance set (violating TOOWTDI and adding ~100–150 lines per verifier).
2. **Exact direct measurement of Option 3′ (`d` + atomic `q`) and Option 3′ + unit-sum:**

| Program | `.text` | Dense ASCII | Option 3′ (`d` + `q`) | Option 3′ + unit-sum | Shrinkage | Unit groups |
|---|---:|---:|---:|---:|---:|---:|
| `b3_finish128` | 39,384 B | 38,684 B | 21,645 B | **17,249 B** (`0.44×` `.text`) | **2.2×** | 203 / 222 (91%) |
| `b3_slice_256` | 7,281 B | 54,948 B | 28,721 B | **24,403 B** (`3.4×`) | **2.3×** | 204 / 271 (75%) |
| `arm64_decode_word` | 4,712 B | 116,088 B | 43,463 B | **38,899 B** (`8.3×`) | **3.0×** | 362 / 461 (79%) |
| `exec_gate` | 12,871 B | 320,383 B | 135,335 B | **99,371 B** (`7.7×`) | **3.2×** | 1,582 / 1,885 (84%) |
| `x86_decode_one` | 14,480 B | 431,766 B | 161,781 B | **126,805 B** (`8.8×`) | **3.4×** | 1,920 / 2,076 (93%) |
| `elf_gate` | 10,303 B | 374,880 B | 130,470 B | **93,892 B** (`9.1×`) | **4.0×** | 1,614 / 1,931 (84%) |
| `refute_check` | 12,729 B | 3,470,282 B | 343,702 B | **326,770 B** (`25.7×`) | **10.6×** | 756 / 2,981 (25%) |

   After row deduplication, `s` steps account for **27%–49%** of remaining proof bytes (exceeding
   the reviewers' 25% threshold), and **75%–93%** of proof groups in 6 of 7 corpus benchmarks are
   pure unit-weight linear sums (`a = 1, b = 1, d = 1`).
3. **Structural `Row` equality check (verified):** `Reader.lean:93` already refuses trailing zero
   coefficients (`if xs.getLast? == some 0 then throw ...`). Expanding strictly increasing
   nonzero `col:coeff` pairs up to `last_col + 1` (or `[]` when empty) produces the **exact**
   structurally identical `Row` that `readProofRow` produced—zero `WIDTH` field needed and zero
   changes to `Arithmetic.lean:among` or any of the 11 protected theorems in `test_sound.py`.
4. **Adopted Wire Syntax (strict TOOWTDI — deletes `r`, `s`, `edead`, and open-group state):**
   - `d CONST [COL:COEFF ...]` defines the next 0-based row ID in the current function's `rowDict`
     (reset on every `for NAME`). Columns must be strictly increasing, `0 <= COL < 65536` (shared
     DoS bound in Lean and Rust preventing sparse-to-dense OOM), and `COEFF != 0`.
   - `q ID0 [ID1 ...]` (`>= 1` row IDs, no `|`): atomic proof group; for 1 row, 0 steps; for
     `k >= 2` rows, expands in 4 lines to unit-weight chain `(0,1,1,1,1), (k,1,2,1,1), ...`
     (`Item.proof` in pure functions, `EItem.refute` in `_start`).
   - `q ID0 ... | I A J B D ...`: atomic general proof group (multiple of 5 step numbers after `|`).
   - `qdead ID0 ... [| I A J B D ...]` (`_start` only): atomic dead-branch refutation (`EItem.dead`),
     deleting `edead` and `pendingDead`.
   - All other row-bearing proof records reference `rowDict` by ID: `k ID`, `espan_in OFF ID ID`,
     `esplit PC ID`, `efold ... [| ID]`.
5. **Pre-existing Lean-vs-Rust parity defect fixed in the same pass:**
   Both `Reader.lean` and `verify2-rs/src/parser.rs` now enforce the same block-state transition:
   any pure proof item (`t`, `k`, `q`, `clear`) closes the current `place`/`check` attachment
   context (`block := .outside`), preventing silent attachment drift between Lean and Rust.
   Deleting `startRows`, `steps`, `pendingDead`, `Job.checkEnd`, and Rust `is_arith_cont` yields
   a **net reduction** in relied-on verifier reader lines (**Meter 2 ≤ 0**; `Core.lean`,
   `Arithmetic.lean`, and all 11 protected theorems **+0**; `ODE.pdf` **+0 pages**).
   *(If a binary encoding is revisited later, it should cover `STATEMENT` and `.proof` together
   under one grammar rather than splitting them.)*
