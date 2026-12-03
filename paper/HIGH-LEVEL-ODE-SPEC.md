# High-Level Ode: Minimal Grammar and Deterministic Lowering Specification (Draft)

## 1. Motivation and Reliance Boundary

Across 19 cold-room runs (372 cells, 136 failures), **87.2% of still-open failures (95 of 109 cells)** came from five low-level ceremonies: context-wiping `place` invariants (`W1`), manual pointer/offset wraparound (`W2`), manual `cmov`/`csel` and `sub`-underflow clamping (`W3`), manual ABI `preserves` lists and peeled recursion (`W4`), and opaque SIMD lane errors (`W5`).

High-Level Ode replaces free-form assembly with a **single, small, structured Wirth-style language** that:
1. **Keeps performance transparent and controllable:** every statement lowers deterministically in exact written order to known instructions from `core/x86.tab` and `arm64/arm64.tab` with zero hidden spills, zero instruction reordering, and no best-effort optimizer (fixed multi-instruction lowerings such as `select` -> `cmp` + `cmov*`/`csel` or AVX epilogue `vzeroupper` are explicit and inspectable via `ode advise --asm`).
2. **Leaves Bob's reliance set the same:** the High-Level Ode compiler is relied on for nothing. It emits ordinary ELF64 `.o` machine code and a `.proof` file; Bob verifies only the compiled bytes against the `.ode.ocl` contract via the shared Python ELF-to-statement front end and `odeverify` (Lean 4) and/or `ode-verify2` (Rust).
3. **Supports both exact and wrapping 64-bit arithmetic explicitly:** `+`, `-`, `*` (by a constant: the tables have no multiply instruction) oblige the verifier to prove no overflow or underflow (catching index and length bugs immediately); `+%`, `-%` perform hardware modular wraparound mod $2^{64}$ (for hash mixers, modular differences, and speculative arms of `select`).

---

## 2. Types and Arithmetic Rules

The table below lists every value type in High-Level Ode; each row gives the type name, its machine representation, and its arithmetic rule.

| Type | Machine Representation | Arithmetic Rule |
| --- | --- | --- |
| `u64` | 64-bit general register (`rax..r15` / `x0..x28`) | `+`, `-`, `*` (by a constant) checked no-wrap (`0..2^64-1`); `+%`, `-%` modular mod $2^{64}$ |
| `u32` | 32-bit unsigned value (`0..2^32-1`) in a 64-bit register or `stack var` | Permitted as parameter, return, local, and `stack var`; carries automatic `[0, 2^32 - 1]` bounds across loops and `join` |
| `u8` | Zero-extended byte (`0..255`) in a 64-bit register or `stack var` | Promotes cleanly to `u64`; narrows on `out[i] := e` (mod 256); carries `[0, 255]` bounds across loops and `join` |
| `n bytes` / `K bytes` | Read-only, read/write (`in-out`), or write-only byte slice (`base + len <= 2^64`) | Bounds-checked indexed loads `a[i]`, `a.u32(i)`, `a.u64(i)` and stores `out[i] := e` |
| `u32x4` | 128-bit vector (`xmm1..14` / `v0..7, v16..29`, 4 × 32-bit lanes) | `+` / `+%` modular mod $2^{32}$ per lane (`vpaddd` / `add.4s`); preserved registers survive `join` and loops via `keep_vec` |
| `u32x16` | 512-bit vector (`zmm1..30` on `x86_64`, 16 × 32-bit lanes) | `+` / `+%` modular mod $2^{32}$ per lane (`vpaddd`); preserved registers survive `join` and loops via `keep_vec` |

---

## 3. Complete Grammar (EBNF)

Specifications (`def`), content-addressed imports (`use alias = "<52-char-blake3-256>"`), and function contracts (`requires`, `aligned(x, A)`, `disjoint(a, b[, ...], G)`, `ensures`, `returns`, `trace depends on`, `stack`) keep Ode's contract syntax, including linear stack bounds `stack C + D * param`, verified runtime and constant arena sub-region slicing, trace-checked hardware prefetch (`prefetch_l1`, `prefetch_nta`), and 1-to-1 non-temporal streaming stores (`stream_u32x4`, `stream_u32x16`, `stream_u64x2`, `stream_u32x4x2`).

```ebnf
file      := (use_decl | def_decl | fn_decl)*

fn_decl   := ["inline"] "fn" ident "(" params ")" ["->" type] contract_clause*
             [budget_block] ( block | target_block+ )
target_block := "for" ("x86_64" | "arm64") [":" variant] ["asm"] ("needs" ident)*
                ["calling" "{" calling_clause* "}"] ["stack" spec_expr]
                ["requires" spec_expr ("," spec_expr)*] block

block     := "{" stmt* "}"

stmt      := "let" ident [":" type] ":=" expr               -- immutable local
           | "var" ident [":" type] ":=" expr               -- mutable local
           | "stack" ["(" arch ")"] ("let" | "var") ident [":" type] ":=" expr
           | "buf" ident "[" int "]" ["align" int]          -- local stack array
           | lvalue assign_op expr                          -- in-place update or store
           | qident "(" [expr ("," expr)*] ")"              -- void call / inline fn / prefetch / stream
           | block                                          -- lexical block (frees regs at '}')
           | "if" cond block ["else" (if_stmt | block)]
           | "while" cond loop_clause* block
           | "for" ident "in" expr ".." expr ["step" int] loop_clause* block
           | "unroll" ident "in" int ".." int ["step" int] block   -- unified compile-time unroll
           | "for" ident "in" int ".." int ["step" int] "unroll" block   -- legacy unroll alias
           | "join" "maintains" spec_expr ("," spec_expr)*  -- acyclic branch merge (`keep_slot` + `keep_vec`)
           | "break" | "continue"
           | "return" [expr]                                -- tail call to earlier callee; call+ret on self-recursion

assign_op := ":=" | "+=" | "-=" | "+%=" | "-%=" | "&=" | "|=" | "^=" | "<<=" | ">>="
lvalue    := ident | ident "[" expr "]"
           | ident "." ("u32" | "u64" | "u32x4" | "u32x16") "(" expr ")"

loop_clause := "maintains" spec_expr
             | "writes" ident "[" ".." spec_expr "]" "=" list_use    -- bytes before a place
             | "writes" ident "[" spec_expr ".." "]" "=" list_use    -- bytes from a place on
             | "decreases" spec_expr
list_use  := ident ["." ident] "(" [spec_expr ("," spec_expr)*] ")"  -- the whole list, as `ensures` names it

expr      := int | ident
           | ident "[" expr "]"                             -- 1-byte load (`u8`)
           | ident "." ("u32" | "u64" | "u32x4" | "u32x16") "(" expr ")"
           | expr binop expr                                -- + - * +% -% & | ^ << >>
           | "select" "(" cmp "," expr "," expr ")"         -- constant-time cmov / csel
           | ident "(" [expr ("," expr)*] ")"               -- helper call or target intrinsic
           | "(" expr ")"

cond      := expr ("==" | "!=" | "<" | "<=" | ">" | ">=") expr
           | cond "&&" cond | cond "||" cond | "!" cond | "(" cond ")"
```

- **Portable vs. target-specialized functions:** A function with a plain `{ ... }` body compiles identically to both `x86_64` and `arm64`. A function that uses target-specific SIMD/crypto intrinsics (`sha256rnds2`, `sha256h`, `shufi32x4`, `u32x16`) or target-specific hardware cache-line/page preconditions (`requires aligned(..., 64), disjoint(..., 64)` on `x86_64` vs. `128` on `arm64`) writes `for x86_64 [needs ...] [stack ...] [requires ...] { ... }` and `for arm64[:variant] [needs ...] [stack ...] [requires ...] { ... }` using the **exact same structured syntax**.
- **Deleted ceremonies:** No `@label:`, no `jmp`/`b`, no manual `reg` aliases, no `place` blocks, no `keep`, no manual `calling { preserves ... }`, and no manual `push`/`pop` stack juggling.

---

## 4. Transparent Register Assignment and Deterministic 1-to-1 Lowering

### 4.1 Deterministic Register Assignment (Zero Hidden Magic)

1. **Ode's fast calling convention is the default everywhere (including across `use`-imported files):** Every `fn` in `.ode` stays completely free of C-ABI syntax, takes parameters directly in caller-saved registers (`x86_64`: `rdi, rsi, rdx, rcx, r8, r9`; `arm64`: `x0..x7`), returns in `rax`/`x0`, and automatically derives `preserves` equal to every register left intact by its body. Only when packing a binary for a legacy C or Rust caller (`ode pack --c-abi`) does the exported entry point use System V AMD64 / AAPCS64; all internal and `use`-imported Ode-to-Ode calls keep Ode's fast calling convention.
2. **Lexical variable placement:** Each live `let`/`var` is assigned the first free caller-saved register in this order (`x86_64`: `r9, r8, rcx, rdx, rsi, rdi` excluding live parameters; `arm64`: `x8..x11, x7..x1` excluding live parameters; vectors `xmm1..14` / `zmm16..30, zmm1..14` / `v0..v7, v16..v29`) using deterministic AST-interference coloring so disjoint branches and dead temporaries reuse registers immediately. When live variables exceed caller-saved registers, callee-saved registers are allocated next (`rbx, rbp, r12..r15` / `x19..x28`) and saved/restored deterministically at entry/exit. The compiler never puts a variable on the stack by itself. Where a function has more values alive at once than there are registers for them (`x86_64`: 12 scalars, 6 of them kept across any call, and 14 `u32x4`; `arm64`: 22, 10 and 22), it refuses. The refusal names, at once, every such variable of every function of the source, and gives the declarations to write `stack` before (the least used ones, checked by lowering the function with them there), or says that the contract's `stack` has no room for them, or that nothing of the function can be moved.
3. **Full visibility (`< 50 ms` feedback):** `ode advise --asm` prints the exact `var -> register / spill` table, the side-by-side High-Level Ode source-to-instruction lowering, and the calibrated simulated cycles/iteration on the compiled `.o` bytes — without invoking Lean — so the coder sees every spill and instruction immediately and controls it directly from the source.

### 4.2 Exact 1-to-1 Lowering Table

The table below gives the fixed instruction lowering of each High-Level Ode construct on `x86_64` and `arm64`; each cell shows the exact machine instruction(s) emitted in statement order.

| High-Level Ode Construct | `x86_64` Lowering (`core/x86.tab`) | `arm64` Lowering (`arm64/arm64.tab`) |
| --- | --- | --- |
| `a += b`, `a +%= b` | `add ra, rb` (in-place, 0 extra `mov`) | `add ra, ra, rb` |
| `a -= b`, `a -%= b` | `sub ra, rb` | `sub ra, ra, rb` |
| `a &= k`, `a >>= k`, `a <<= k` | `and ra, k`, `shr ra, k`, `shl ra, k` | `and ra, ra, rmask`, `lsr ra, ra, k`, `lsl ra, ra, k` |
| `x := a[i]` / `x := a[i + k]` | `movzx rx32, byte ptr [ra + ri + k]` | `add t, ra, ri; ldrb rxw, [t, k]` (or `ldrb rxw, [ra, ri]` if `k == 0`) |
| `x := a.u32(i)` / `a.u64(i)` | `mov rx32, dword ptr [ra + ri]` / `mov rx, qword ptr [ra + ri]` | `ldr rxw, [ra, ri]` / `ldr rx, [ra, ri]` |
| `out[i] := x` | `mov byte ptr [rout + ri], rxb` | `strb rxw, [rout, ri]` |
| `if a < b { ... }` | `cmp ra, rb` immediately before `jae @else` (macro-fused) | `cmp ra, rb` immediately before `b.hs @else` (macro-fused) |
| `r := select(a < b, t, f)` | eval `t` (`-%` allowed), `cmp ra, rb; cmovb rr, rt` (branchless) | eval `t`, `cmp ra, rb; csel rr, rt, rf, lo` (branchless) |
| `while cond { ... }` / `for i in lo..hi` | adjacent `cmp` + `jcc` header; automatic `place` inheriting outer facts on names not written in the loop (`for` adds `lo <= i <= hi` and `decreases hi - i`) | adjacent `cmp` + `b.cc` header; same automatic `place` inheritance |
| `return helper(args...)` | restore saved regs/stack, `jmp helper` (true tail call) | restore saved regs/stack, `b helper` (true tail call) |
| `v := vprord(v, k)` / `rev32_16(v)` | `vprord vz, vz, k` (`x86_64 needs avx512`) | `rev32 vv.8h, vv.8h` (`arm64` 16-bit lane rotate); multi-instruction rotates live in `std/vec.ode` (`vec.rotr32`/`vec.rotl32`) |
| `x := sha256h(x, y, wk)`, `x := sha256h2(x, y, wk)`, `x := sha256su0(x, y)`, `x := sha256su1(x, y, z)` | refused: `sha256rnds2`, `sha256msg1`, `sha256msg2` are written as instructions | `sha256h qx, qy, vwk.4s`, `sha256h2 qx, qy, vwk.4s`, `sha256su0 vx.4s, vy.4s`, `sha256su1 vx.4s, vy.4s, vz.4s`: one instruction each, which changes `x` where it is, so the variable assigned is the one given first |
| `v := bswap32(v)` | `pshufb vx, mask_bswap32` | `rev32 vv.16b, vv.16b` |

### 4.3 Automatic Proof Emission (Zero Context-Wipe Surprises)

- **Loop framing (`W1`):** Before emitting a `while` or `for` header, the compiler computes the lexical write-set of the loop body. Every outer variable and parameter not assigned in the loop is emitted automatically in `keep`, and `prove.py` carries forward every pre-loop linear inequality and specification equality mentioning only names not written in the loop. The coder writes only `maintains` clauses for what changes.
- **Join points (`W3`, `W6`):** After `if/else` diamonds and chains of `select` expressions, `join maintains ...` merges sibling branches linearly (`2k` paths instead of $2^k$) while orthogonally preserving live scalar registers (`keep`), scalar stack slots (`keep_slot`), and vector registers (`keep_vec` for `u32x4`/`u32x16`) not assigned across the branches. Straight-line proof search uses a configurable prover guard `ODE_PROVE_MAX_FACTS` (default `2000` linear facts per path; `=0` disables the cap).
- **Scoped diagnostics (`W5`, `W6`):** Every emitted instruction carries its High-Level Ode source line; verifier refusals map back to the exact High-Level Ode expression, scope `matching spec condition(s)` strictly to `def`s reachable from the function's contract, and print the exact lane index on SIMD mismatches.

---

## 5. Worked Examples (Same Language, Both Scalar and SIMD)

### Example A: Constant-Time Base64 Decoder (`ct_base64_decode` — 1 portable file, both CPUs)

```ode
use spec = "<52-char-blake3-256-of-ct_base64_decode_spec.ode>"

fn b64_dec(c: u8) -> u64
    returns spec.b64_dec(c)
    trace depends on nothing
{
    var r: u64 := 0
    r := select((c -% 65) <= 25, c -% 1, r)   // `-%` wraps cleanly if c == 0, discarded by select!
    r := select((c -% 97) <= 25, c -% 7, r)
    r := select((c -% 48) <= 9,  c + 68, r)
    r := select(c == 43, 126, r)
    r := select(c == 47, 127, r)
    return r
}
```
On `arm64`, line 1 of `b64_dec` lowers deterministically to: `sub x9, x0, 1; cmp x0, 65; csel x10, x9, x1, hs; cmp x0, 90; csel x1, x10, x1, ls` — zero clamping hacks, zero branches, zero register names, and portable to `x86_64`.

### Example B: Recursive ASN.1 DER Parser (`der_valid` — 1 function instead of `seq0..seq3`)

```ode
fn der_seq(buf: n bytes, n: u64, pos: u64, end: u64, depth: u64) -> u64
    requires pos <= end, end <= n, n <= 65536, depth <= 3
    returns spec.der_seq(buf, pos, end, depth)
    trace depends on buf, n, pos, end, depth
    stack 32 + 32 * depth
{
    var p: u64 := pos
    while p < end
        maintains pos <= p, p <= end
        maintains spec.der_seq(buf, pos, end, depth) == spec.der_seq(buf, p, end, depth)
        decreases end - p
    {
        if p + 2 > end { return 0 }
        let tag: u8 := buf[p]
        ...
        if tag == 48 {
            if depth == 0 { return 0 }
            if der_seq(buf, n, p + hlen, p + hlen + vlen, depth - 1) == 0 { return 0 }
        } else {
            if der_prim_ok(buf, n, tag, p + hlen, vlen) == 0 { return 0 }
        }
        p += hlen + vlen
    }
    return 1
}
```
Outer facts (`n <= 65536`, `end <= n`, `depth <= 3`) are inherited automatically across the `while` loop; linear `stack 32 + 32 * depth` lets `der_seq` call itself directly without peeling `seq0..seq3`.

### Example C: 4-Way AVX-512 ChaCha20 Quarter-Round (exact coder schedule preserved)

```ode
for x86_64 needs avx {
    // Each line lowers 1-to-1 to vpaddd / vpxord / vprord in exact written order:
    for r in 0..10 unroll {
        a0 +%= b0; d0 := vec.rotl32(d0 ^ a0, 16); c0 +%= d0; b0 := vec.rotl32(b0 ^ c0, 12)
        a0 +%= b0; d0 := vec.rotl32(d0 ^ a0,  8); c0 +%= d0; b0 := vec.rotl32(b0 ^ c0,  7)
        ...
        a0 := shufi32x4(a0, 0x39); c0 := shufi32x4(c0, 0x4E); d0 := shufi32x4(d0, 0x93)
    }
}
```

---

## 6. Verifier Architecture in `Core.lean` and `ode-verify2`

All 11 top-level soundness theorems in `proof-core/test_sound.py` hold from standard axioms with zero omitted proofs and zero heartbeat overrides. Both `proof-core/Core.lean` (Lean 4) and `proof-core/verify2-rs` (independent Rust second verifier sharing zero code with Lean or `kcheck/`) verify the exact same `.statement` and `.proof` files across x86-64 and AArch64:

1. **Buffer bounds and alignment** (`Contract.lean`, `Core.lean`, `verify2-rs`): `base + n <= 2^64`, `requires aligned(buf, A)` (`A` in `8..16384`) simplifying aligned bitmasks in O(1), and `requires disjoint(a, b[, ...][, L])` (`L` in `64, 128`) preventing false sharing across both inherited buffers and aligned arena sub-slices.
2. **Uniform word-backed memory (`Row <-> Tab` bridge):** `Known.termVal` links scalar `.u32`/`.u64` loads and stores (`symLoadWordScalar`, `symStore4`, `symStore8`, `wroteW`, `frameW`) losslessly with 128-bit and 512-bit SIMD word terms (`WordTab`), while keeping pure write-only `out` buffers unreadable before write.
3. **Exact and modular arithmetic + stack bounds:** `+%`/`-%` wraparound, linear `stack C + D * param` and logarithmic `stack C + D * bits(param)` bounds, indexed `[base + idx]` loads/stores, non-generalizing call-site `check` assertions, and acyclic `join` places.
4. **Full SIMD and crypto coverage in `ode-verify2`:** `WordTab`, 128-bit and 512-bit SIMD lanes, hardware SHA-256 ops (`sha256msg1/2`, `sha256su1`, `sha256rnds2`, `sha256h/h2`), aligned 64-byte stack spills, lane pointer tables, `ensuresw`, and vector loop `lane`/`cell` invariants (independently verifying production BLAKE3-Servil AVX-512/SSE4.1/AArch64/16-lane `p16`, ChaCha20, and SHA-256 kernels).

*(Future work for LZ77/Brotli decompression adds byte-level back-reference reads from written output regions `out[dst] := out[dst - dist]` and variable-length output contracts `ensures out[0..ret] = ...`.)*
