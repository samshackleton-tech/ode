# Proposal: Flat Constant `match` (Wirth `CASE`) in `fn` and `spec fn`

**Status:** Reviewed — 3–1 Dual-Wirth approval with cuts applied; ready for implementation.
**Touchstones:** Niklaus Wirth (`CASE` in Pascal / Modula-2 / Oberon), TOOWTDI, Anti-Cleverness
Ratchet, Meter 1 (`paper/ODE.pdf` EBNF & pages) and Meter 2 (`proof-core/Core.lean` = +0 lines;
shared Python front end ~+130 lines).

## 1. Motivation and Measured Evidence

Real Ode programs and specifications dispatch constantly on a single integer tag: instruction
opcodes, field selectors, message-schedule indices, policy characters, and ELF section kinds.
Because Ode currently offers only binary `if ... { ... } else { ... }`, authors write long
chains of repeated `if x == K` tests in both `fn` and `spec fn`:

| File | Chains (`>= 3` arms) | Max arms | Total arms | Example scrutinees |
|---|---:|---:|---:|---|
| `examples/decode/arm64_decode_spec.ode` | 14 | 16 | 92 | `cc`, `top10`, `top11` |
| `examples/decode/arm64_decode.ode` | 13 | 16 | 85 | `cc`, `top10`, `top11` |
| `examples/decode/x86_decode.ode` | 16 | 8 | 85 | `b0`, `op` |
| `examples/decode/x86_decode_spec.ode` | 15 | 8 | 79 | `md`, `op`, `imm` |
| `examples/decode/arm64_text_gate.ode` | 9 | 16 | 66 | `cc`, `top10`, `top11` |
| `examples/gate/b3_slice.ode` | 5 | 15 | 31 | `k`, `j`, `which` |
| `examples/gate/b3_slice_spec.ode` | 5 | 15 | 31 | `k`, `j`, `which` |
| 10 other `examples/**/*.ode` files | 11 | 7 | 39 | `n`, `bo`, `kind`, `want` |
| **Total across `examples/`** | **88** | **16** | **508** | |

Three concrete flaws arise from expressing multi-way constant dispatch with `if`/`else if`:

1. **Duplicate-case silent bugs:** Writing `if op == 0x89 { ... } else if ... else if op == 0x89 { ... }`
   produces silently unreachable code with zero compile-time warning.
2. **Repeated scrutinee names & nesting noise:** Every arm repeats `x ==` (or `x == K1 || x == K2 || ...`),
   and every `spec fn` expression nests `else { if ... { ... } else { ... } }`, obscuring the
   1-to-1 correspondence between the specification dispatch table and the imperative implementation.
3. **Paired spec/impl dispatch clarity:** Multi-way integer dispatch tables (opcodes, section
   kinds, field selectors) appear in matched `spec fn` / `fn` pairs across decoders and gates,
   where flat case tables keep the two tables visually aligned.

Checking all `.ode` and `.acc` files in the repository confirms `match` currently occurs **0 times**
as an identifier.

## 2. Design Principles (What Would Wirth Do?)

1. **Zero verifier or contract-language growth (Lean +0, Rust +0, `.acc` +0).**
   `match` is a source-only front-end form in `.ode` (`lang/ode2_{parse,proto,type}.py`). It is
   desugared early (inside `ode2_type.check_module`, after `proto`/`unroll` staging) into ordinary
   `IfStmt` / `IfExpr` nodes. It adds **0** `SExpr` constructors to `Contract.lean`, **0** lines
   to `Core.lean`, `SoundSpec.lean`, `ExecRead.lean`, or `verify2-rs`, **0** changes to canonical
   `.acc` syntax (`parse_ocl` continues to reject `match`), and **0** changes to Contract IDs.
   (Honest reliance accounting: Bob's `.acc` audit path is not changed; the shared Python
   source front end gains ~130 lines.)
2. **Zero compiler cleverness (Anti-Cleverness Ratchet).**
   - **No jump tables, no binary search trees, no arm reordering, no hidden temporaries or spills.**
   - Arms are tested strictly **in written source order**, lowering to the exact same `IfStmt` /
     `IfExpr` and short-circuit `BoolOp("||")` path already emitted by `lang/ode_hl.py:1427`
     (`_emit_branch`), with zero arm-body duplication and **0** additions to
     `EXPLICIT_MULTI_INSN_OPS`.
3. **Flat constant patterns only (no destructuring, no guards, no binding patterns, no fallthrough).**
   Every pattern is either a non-negative integer constant (`IntLit` or file-scope `const` name),
   a `|`-separated list of such constants (`0x01 | 0x29 | 0x31`), or the mandatory final catch-all `_`.
4. **Static duplicate detection and exhaustiveness.**
   - Every constant pattern value across all arms of a single `match` must be **distinct** after
     constant evaluation; a duplicate constant (within one `|` group or across arms, including
     aliases such as `0x10` and `16` or two `const`s of equal value) is a compile-time error
     naming the value and both source lines.
   - Every `match` must have at least one constant arm and end with a single `_ => ...` arm.

## 3. Grammar and Semantics (+3 EBNF productions in Meter 1, source-only)

One label grammar, with statement and expression forms matching Ode's existing `if` split:

```ebnf
match_stmt  := "match" IDENT "{" case_labels "=>" block ","
               { case_labels "=>" block "," } "_" "=>" block [ "," ] "}"
match_expr  := "match" IDENT "{" case_labels "=>" expr ","
               { case_labels "=>" expr "," } "_" "=>" expr [ "," ] "}"
case_labels := ( INT | IDENT ) { "|" ( INT | IDENT ) }
```

Lexical changes (source `.ode` only; `.acc` grammar is intact): keyword `match` and operator `=>`.
All arms are comma-separated with an optional trailing comma regardless of body shape.

Example in `spec fn` and `fn`:

```ode
spec fn lane_stride(kind: u64) -> u64 {
    match kind {
        0 => 1,
        1 | 2 => 4,
        3 => 8,
        _ => 0,
    }
}

fn lane_stride_impl(kind: trace u64) -> trace u64
    ensures result == lane_stride(kind)
{
    match kind {
        0 => { return 1 },
        1 | 2 => { return 4 },
        3 => { return 8 },
        _ => { return 0 },
    }
}
```

### Scrutinee and Desugaring Rules

- **Identifier-only scrutinee in BOTH `fn` and `spec fn`:**
  The scrutinee MUST be a plain `IDENT` resolved to a local variable or parameter of scalar integer
  type (`u8`, `u16`, `u32`, `u64`, or `nat` in `spec fn`; `bool`, slices, arrays, and structs are
  rejected). This removes struct-literal `{` parse ambiguity without lookahead hacks, avoids
  synthetic compiler-invented `let` names in canonical `.acc`, and keeps every register binding
  explicit in `fn`.
- **Early desugaring (zero downstream AST proliferation):**
  Inside `ode2_type.check_module` (after `stage_file` resolves `comptime`/`proto`/`unroll`
  parameters and file `consts`), `match` is validated and rewritten into exact `IfStmt` / `IfExpr`
  trees right-to-left from the final `_` arm outward (preserving written arm order and left-to-right
  `||` order):
  - `match x { K1 | K2 => b1, K3 => b2, _ => bd }` becomes
    `if x == K1 || x == K2 { b1 } else if x == K3 { b2 } else { bd }`.
  - Named file `const` labels stay `IdentExpr` (rejecting any local that shadows the constant name)
    so migrating `if x == OP_ADD` to `match` keeps canonical `.acc` bytes and 52-character Contract
    IDs **bit-for-bit identical**.
  - `DirectLowerer` asserts that zero `MatchStmt`/`MatchExpr` nodes survive past `check_module`.
- **Exact inheritance of existing Ode rules:**
  - `ode_hl.py:1427` (`_emit_branch`) already lowers `BoolOp("||")` to shared branch targets with
    zero body duplication.
  - Immediate range, operand width, frame loads, definite-return, `join`, loop `break`/`continue`,
    and trace-cleanliness (`trace` / `reveal`) rules are inherited verbatim from the desugared `if`.

## 4. Static Checks and Diagnostics

1. Scrutinee must resolve to a local or parameter with integer scalar type (`u8`, `u16`, `u32`,
   `u64`, or `nat` in `spec fn`; never `bool`, slice, array, or struct).
2. Every constant pattern must resolve to a non-negative integer constant in `tm.consts` (never a
   local variable or a constant shadowed by a local). For fixed-width scrutinee base types
   (`u8`/`u16`/`u32`/`u64`), patterns outside `0 .. 2^width` are rejected statically before any
   truncation.
3. Every resolved constant value must be unique across all arms (and within `|` groups); duplicates
   report the value and both source lines.
4. At least one constant arm is required, and `_` must appear exactly once as the final arm (never
   inside `|` or earlier).

## 5. Alternatives Considered and Rejected

1. **Jump tables / binary search dispatch:** Rejected (violates TOOWTDI and Anti-Cleverness
   Ratchet; hides `.rodata` tables and indirect jumps).
2. **Range patterns (`0..=7`) or guards (`k if cond`):** Rejected for v1 (overlap checking,
   multi-compare lowering, order-dependent overlap semantics).
3. **New `SExpr.matchx` node in `Contract.lean` / `Core.lean`:** Rejected (expands Meter 2 across
   both Lean and Rust verifiers for zero expressive gain over `ifx`).
4. **Arbitrary compound scrutinee with synthetic `let __match`:** Rejected (leaks synthetic names
   and couples `match` to `spec-lazy-let` Step B).

## 6. Dual-Wirth Review

**Verdict: 3–1 approval across Delta-aware and Fresh zero-history reviews (Sonnet 5.5 and
GPT-6.2 Sol) for pure early desugaring to `IfStmt`/`IfExpr` with five cuts applied:**

1. **Desugar early before lowering** (inside `ode2_type.check_module`, asserting zero `Match*`
   nodes reach `ode2_lower.py` / `ode2_ocl.py` / `ode_canon.py` / `ode_hl.py`), preventing silent
   walker bypasses in `_rw_spec_expr`.
2. **Identifier-only scrutinee (`IDENT`) in BOTH `fn` and `spec fn`** (eliminates `StructLitExpr`
   parse ambiguity and synthetic names; keep named `const` labels as `IdentExpr` while rejecting
   shadowing locals so Contract IDs match `if` bit-for-bit).
3. **Keep `K1 | K2` grouped labels** via existing short-circuit `||` (`ode_hl.py:1427` already
   shares arm target labels with zero body duplication).
4. **Uniform comma rule** (commas between all arms, optional trailing comma regardless of block vs
   expression body) and **drop `i64` / custom immediate rules** (inherit `==` / `_emit_cmp`
   verbatim; keep `.acc` parser `parse_ocl` rejecting `match`).
5. **Honest Meter accounting:** Meter 1 is +3 named EBNF productions (`match_stmt`, `match_expr`,
   `case_labels`) plus `match`/`=>` tokens in `.ode` source; Meter 2 is +0 lines in Lean
   (`Core.lean`, `Contract.lean`, `Sound*`, `ExecRead.lean`), +0 in Rust (`verify2-rs`), +0 in ISA
   tables, and ~+130 lines in the shared Python source front end. Per project anti-Goodhart
   guidance, no hard lint forbidding 3-arm `else if` chains is imposed.
