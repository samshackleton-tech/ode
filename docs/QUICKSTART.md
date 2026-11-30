# Ode Quickstart

*The complete High-Level Ode design: [`paper/HIGH-LEVEL-ODE-SPEC.md`](../paper/HIGH-LEVEL-ODE-SPEC.md); the core language and its formal semantics: [`paper/ODE.pdf`](../paper/ODE.pdf).*

In C or assembly you rely on an optimizing compiler or on review not to introduce an out-of-bounds read, an integer overflow, a missed edge case, or a data-dependent branch. An Ode source file (`.ode`) pairs a short mathematical specification (`def`) with structured code (`fn`) that lowers 1-to-1, in written order, to exact machine instructions. A prover searches for a `.proof` file (relied on for nothing), and a standalone verifier checks the compiled ELF bytes against the contract.

---

## 1. A First Program: `all_zero`

`all_zero` tests whether every byte of an `n`-byte buffer is zero: on `[0, 0]` it returns `1`; on `[0, 7]`, `0`; on `[]`, `1`. One portable `.ode` file holds the specification (`def`), the contract (`fn`), and a single body that compiles and verifies for both `x86_64` and `arm64`:

```ode
def zero_from(a, at) {
    if at == len(a) then 1
    else if a[at] != 0 then 0
    else zero_from(a, at + 1)
}

def zeros(a) { zero_from(a, 0) }

fn all_zero(a: n bytes, n: number)
    returns zeros(a)
    trace depends on a, n
    stack 0
{
    for i in 0..n
        maintains zeros(a) == zero_from(a, i)
    {
        if a[i] != 0 { return 0 }
    }
    return 1
}
```

How to read it:

- Every `def` is a pure definition over exact integers; `fn` binds that specification to machine code.
- `a: n bytes` grants read-only access to `n` bytes at `a` (`n` is a `number`, an unsigned 64-bit integer, also written `u64`; `u8` adds `0 <= x <= 255`). Without an `out` buffer, any write to caller memory is refused.
- `returns zeros(a)` obliges the machine code to return exactly `zeros(a)`.
- `trace depends on a, n` lets branches and memory addresses depend on the length `n` and the bytes of `a` (hence the early exit on the first nonzero byte).
- `stack 0` promises no stack workspace beyond the return mechanism (omitted on a non-recursive function, the compiler computes the exact bound).
- Inside the body, `for i in 0..n` tracks `0 <= i <= n` and `decreases n - i` by itself.

---

## 2. Checking, Packing, and Auditing

Run commands from the repository root (`python3 lang/ode_tool.py ...`, abbreviated `ode ...`):

```sh
# Development: compile, prove, and verify one target
python3 lang/ode_tool.py check paper/examples/all_zero_hl.ode --target arm64

# Instant register map, lowered assembly, and static pipeline simulation
python3 lang/ode_tool.py advise --asm paper/examples/all_zero_hl.ode --target arm64 --all-archs

# Release: emit ELF64 object (.o with embedded .ode.ocl) + separate .proof
# --c-abi: for a C or Rust caller; --verifier both: Lean odeverify and Rust ode-verify2
python3 lang/ode_tool.py pack paper/examples/all_zero_hl.ode --c-abi --target arm64 \
  --verifier both --out /tmp/all_zero.o --proof /tmp/all_zero.proof

# Audit: verify 100% of .text against an independently expected contract ID
# (--verifier verify2: Rust ode-verify2 alone, no Lean needed)
python3 lang/ode_tool.py audit /tmp/all_zero.o --proof /tmp/all_zero.proof --verifier both \
  --expect-contract jbqyjqpese4s4cq35qxlhaevjvzuaqznquqw6mtlaqleluc25ika
```

The auditor takes `--expect-contract` from the published specification, never from the object under audit. `ode audit` checks that 100% of `.text` bytes belong to verified functions, no external relocations remain, `.ode.ocl` hashes to the expected 52-char base-32 BLAKE3 ID, and every requested verifier accepts `.proof`; `--verifier both` gives the same `.statement` and order-independent (`r ...`) `.proof` to Lean 4 `odeverify` and to Rust `ode-verify2` (`proof-core/verify2-rs`).

### The Four Outcomes

| Tool outcome | Meaning | Next action |
|---|---|---|
| **`shown`** | Verified: every path of the compiled machine bytes meets the contract. | Ship the `.o` with its `.proof`. |
| **`refused with a proof`** | Counterexample: a concrete input shows the machine code violates the contract. | Fix the code or contract using the printed failing input; vector code also gets a lane trace (where each input word went). |
| **`no proof found`** | Inconclusive: no counterexample found, and the prover could not close an obligation. | Strengthen loop `maintains` / `writes` / `join` facts or fix unintended branches. |
| **`run`** | Execution without a proof (a test or benchmark, not a verdict). | Verify with `ode check` or `ode pack` before shipping. |

---

## 3. Structured Language Summary

High-Level Ode lowers statements in written order, with lexical block scoping and deterministic register allocation (`ode advise --asm` shows each variable's register):

| Construct | Syntax | Deterministic lowering & proof semantics |
|---|---|---|
| Immutable / mutable scalar | `let x := expr`, `var i: u64 := 0`, `var b: u8 := 0`, `{ ... }` | A register (`u8` records `0 <= b <= 255`); `{ ... }` blocks and dead parameters free theirs at once. |
| Explicit stack variable | `stack var x: u64 := 0`, `stack let v: u32x4 := expr` | A stack slot, never picked by the compiler. Registers: `x86_64` 12 scalar (6 kept across a call), 14 `u32x4`; `arm64` 22 (10), 22. More is refused, with the declarations to write `stack` before. |
| Local stack buffer | `buf tmp[64] align 16` (or `align 64`) | Fixed aligned stack frame slot; no dynamic allocation. On `x86_64`, leaf frames using `align >= 16` or `u32x16` pad to keep `rsp` 16-byte aligned. |
| Exact arithmetic (default) | `a + b`, `a - b`, `a * K` (`K` a constant), `x += k`, `x -= k` | Verifier proves no 64-bit unsigned overflow or underflow. |
| Explicit wrapping mod $2^{64}$ | `a +% b`, `a -% b`, `x +%= k`, `x -%= k` | Emits hardware wraparound (`wrap` proof marker); enables single-compare unsigned range checks like `(c -% 65) <= 25`. |
| Bitwise & shifts | `a & b`, `a \| b`, `a ^ b`, `a << k`, `a >> k` | Exact bitmask (`& (2^w - 1)`), contiguous bitfields, power-of-two shifts (`<< k` / `>> k`). |
| Branchless select | `select(cond, then_expr, else_expr)` | Lowers directly to `cmov*` (x86-64) / `csel` (AArch64); safe on data kept out of the trace (`trace depends on ...`). |
| Scalar memory loads/stores | `a[i]`, `a.u16(i)`, `a.u32(i)`, `a.u64(i)`, `out[i] := v`, `out.u32(i) := v`, `out.u64(i) := v`, `buf.u32(i) := v`, `buf.u64(i) := v` | Little-endian loads of 1, 2, 4, or 8 bytes and stores of 1, 4, or 8, alike on read-only, in-out, and stack buffers; a write-only `out` buffer cannot be read before it is written. |
| Bounded scalar types | `v: u32`, `v: u8`, `fn f(...) -> u32`, `-> u8`, `returns E below N` | `u8` (`0..255`) and `u32` (`0..2^32-1`) parameters carry their bounds; a bounded return is proved at every `ret` of the callee (`ret < 2^32` / `256` / `N`) and gives every caller that bound (so exact `+` on a helper's result needs nothing more). |
| Cache-line & page contracts | `requires aligned(x, A)`, `requires disjoint(a, b[, ...], G)` | `aligned(x, A)` (a power of two `A >= 2`; pointers or numbers) simplifies `x & (A-1) == 0` and `x & ~(A-1) == x`; `disjoint(..., G)` (granule `G`: `1` byte, `64`/`128` cache line, `4096`/`16384` page) rules out false sharing, also across sub-slices of one arena (`(arena, split)`, `(arena + split, n - split)`). |
| Prefetch & streaming stores | `prefetch_l1(p, off)`, `prefetch_nta(p, off)`, `stream_u32x4` / `stream_u32x16` (`x86_64`), `stream_u64x2` / `stream_u32x4x2` (`arm64`) | One instruction each (`prefetcht0`/`prefetchnta`/`prfm`, `vmovntdq`/`stnp`); prefetch addresses are trace-checked, and x86-64 streaming stores need verified 16 B / 64 B alignment. |
| Branches | `if cond { ... } else if cond2 { ... } else { ... }` | Exact comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`) and short-circuit `&&`, `\|\|`, `!`. |
| Counted loop | `for i in lo..hi [step k] [maintains ...] [writes ...] { ... }` | Tracks `lo <= i <= hi`, step alignment, and `decreases hi - i` by itself, and inherits outer `if`-guards and `let` equalities that still hold. |
| Compile-time unroll | `for i in 0..N [step k] unroll { ... }` | Expanded straight-line at compile time, `i` folded as a constant (no loop overhead). |
| General loop | `while cond [maintains ...] [writes ...] decreases E { ... }` | Explicit termination measure `decreases E`; inherits invariant outer facts automatically. |
| Acyclic branch merge | `join maintains fact1, fact2` | A `place` without `decreases`: merges `k` sequential `if/else` diamonds in `2k` steps instead of `2^k` paths, and inherits the enclosing loop's `maintains` and earlier `join` facts for variables not written since (put `join` before the update of a `while`'s `decreases` variable). |
| Calls & tail calls | `let r := helper(a, b)`, `return helper(a, b)` | Ode's fast calling convention (exact `preserves`; up to 12 register parameters on private helpers; a C-ABI entry `fn` takes up to 6 on `x86_64`, 8 on `arm64`); `return helper(...)` is a verified tail jump (`jmp`/`b`). |

**Output-buffer loop invariants (`writes`):** For `out: N bytes` with `ensures out = f(args)`, declare `writes out[.. j] = f(args)` on a loop that counts up (the bytes before `j` are written) or `writes out[j ..] = f(args)` on one that counts down (the bytes from `j` on), where `def f(args) { [ E for k in 0..N ] }` makes the list byte by byte.

**Loop invariants for scans, accumulators, and fixed rounds:**
- **Inductive bounds (not fixed caps):** Write `maintains acc <= K * i` (scales with `i`, not a fixed cap `acc <= K * N` which fails on the back-edge), and `s * g <= n` for stride `s` (not `s * g + s <= n`, false at exit `s * g == n`).
- **Progress relations:** Carry `maintains pred(buf, 0, n) == pred(buf, i, n)` so the return value follows at exit (never assert `pred(buf, i, n) == 1` before inspecting `i..n`).
- **Fixed rounds over vector `buf`s:** Mark fixed-bound round loops `for r in 0..N unroll` so stack-buffered vector words stay known across iterations (runtime loop headers generalize the frame).
- **Scalar stack variables are variables like any other:** a `u64`/`u8` `stack var` may be named in `maintains`/`writes`/`decreases`/`join`, may change inside a loop, and keeps its value across a `join`. A vector (`u32x4`) does not survive a `join`, in a stack slot or in a register: load or compute it after the `join`.

---

## 4. Multi-File Namespaces (`use`) and Trace Policies (`trace depends on`)

The **trace** of an execution is the sequence of instruction addresses executed and memory addresses accessed. With buffer addresses and lengths fixed, two executions whose inputs agree on everything listed in `trace depends on` are proved to follow the same trace. (Physical effects outside it—speculative execution, power draw, variable instruction latency—are not modeled.)

- Omitting `trace depends on` (or writing `trace depends on nothing`) keeps every input and every buffer byte out of the trace.
- `trace depends on n` permits branches and memory addresses to depend only on `n`, never on any byte in memory.
- `trace depends on a, n` permits dependence on both `n` and the bytes of `a`.

Import another `.ode` file under a closed local alias by its 52-character lowercase base-32 BLAKE3-256 digest (`ode hash eq_spec.ode`), and refer to its definitions and functions as `alias.name`. Here is a constant-time comparison of byte slices, where `select` leaves no branch that depends on input bytes:

```ode
// eq_spec.ode
def eq_from(a, b, i, diff) {
    if i >= len(a) then 1 - diff
    else eq_from(a, b, i + 1, if a[i] != b[i] then 1 else diff)
}
def ct_bytes_eq(a, b) { eq_from(a, b, 0, 0) }
```

```ode
// eq.ode  (run `ode hash eq_spec.ode` to obtain the 52-character digest)
use eq = "<52-char-blake3-256-of-eq_spec.ode>"

fn ct_bytes_eq(a: n bytes, b: n bytes, n: number)
    returns eq.ct_bytes_eq(a, b)
    trace depends on n
    stack 0
{
    var diff: u64 := 0
    for i in 0..n
        maintains 0 <= diff, diff <= 1
        maintains eq.ct_bytes_eq(a, b) == eq.eq_from(a, b, i, diff)
    {
        let va := a[i]
        let vb := b[i]
        diff := select(va != vb, 1, diff)
    }
    return 1 - diff
}
```

`select(va != vb, 1, diff)` lowers to `cmp` + `cmovne` (x86-64) or `cmp` + `csel` (AArch64), with no jump on `va` or `vb`: the verifier approves `trace depends on n` on both.

---

## 5. Helper Functions, Recursion, and Calling Conventions

**A `fn` for each `def`.** At every `return`, and at every loop's `maintains`, the verifier opens the `def`s named there; at each `if` of a `def` it must know which side holds from what the code tested on that path. So give each `def` a `fn` whose contract `returns` it, and branch in the caller where the specification branches:

```ode
def weight(c) { if c < 100 then c else 255 }

def sum_from(a, i, acc) {
    if i >= len(a) then acc
    else if weight(a[i]) == 255 then acc
    else sum_from(a, i + 1, acc + weight(a[i]))
}

def weighted(a) { sum_from(a, 0, 0) }

fn weight_of(c: u8) -> u64
    returns weight(c) below 256
    trace depends on c
{
    if c < 100 { return c }
    return 255
}

fn weighted_sum(a: n bytes, n: number)
    requires n <= 1000
    returns weighted(a)
    trace depends on a, n
{
    var acc: u64 := 0
    for i in 0..n
        maintains acc <= 255 * i
        maintains weighted(a) == sum_from(a, i, acc)
    {
        let w := weight_of(a[i])
        if w == 255 { return acc }
        acc := acc + w
    }
    return acc
}
```

Of `w` the caller knows what the contract of `weight_of` says and no more: that it is `weight(a[i])`, and below 256 (hence `acc <= 255 * i`, not `99 * i`). So test `w`, not the byte again: the specification's `weight(a[i]) == 255` is the code's `w == 255`, with no `def` to open. Call a helper once for each use of its `def` and keep the result in a variable. Where bytes are kept out of the trace, the helper's body uses `select` in place of `if` under the same `returns`.

**Calls.** A plain `fn` needs no C-ABI boilerplate: when one Ode function calls another (same file or a `use`d one, in any order), the compiler derives the callee's exact `preserves` set, so the caller's registers stay live across the call. Only the boundary packed with `ode pack --c-abi` follows System V AMD64 (`rdi..r9`, return `rax`) / AAPCS64 (`x0..x7`, return `x0`). On a private non-recursive helper omit `stack N`: the compiler computes the exact frame.

**Direct self-recursion:** a recursive function declares `decreases arg` (a parameter listed in `trace depends on`) and a stack bound linear in it, `stack C + D * arg` (for example `stack 64 + 64 * depth`), or logarithmic, `stack C + D * bits(arg)`:

```ode
fn rec_all_zero(a: n bytes, n: u64, d: u64) -> u64
    requires d <= n, n <= 65536
    returns zero_prefix(a, d)
    decreases d
    trace depends on a, n, d
    stack 32 + 32 * d
{
    if d == 0 { return 1 }
    if a[d - 1] != 0 { return 0 }
    return rec_all_zero(a, n, d - 1)
}
```

---

## 6. Target Blocks and Typed SIMD (`u32x4`, `u32x16`)

Portable functions use a single `{ ... }` body. For architecture-specific vector widths, CPU feature gates (`needs avx`, `needs avx512`), or per-machine preconditions (`requires aligned(rows, 64), disjoint(rows, steps, 64)` on `x86_64`, with `128` on `arm64`), write target blocks `for x86_64 [needs ...] [stack ...] [requires ...] { ... }` and `for arm64[:variant] [needs ...] [stack ...] [requires ...] { ... }`:

| SIMD Operation | Syntax (`u32x4` on both arches; `u32x16` on `x86_64 needs avx needs avx512`) | Lowering (`x86_64` / `arm64`) |
|---|---|---|
| Unaligned vector load | `let v: u32x4 := inp.u32x4(off)` / `inp.u32x16(off)` | `vmovdqu` / `vmovdqu32` (`x86_64`); `ldr qN, [base, off]` (`arm64`) |
| Unaligned vector store | `out.u32x4(off) := v` / `out.u32x16(off) := v` | `vmovdqu` / `vmovdqu32` (`x86_64`); `str qN, [base, off]` (`arm64`) |
| Vector scalar load / broadcast | `u64_to_vec(x)`, `const_u32x4(data_label)` (`x86_64`), `broadcast_u32x16(w)` (`x86_64`) | `vmovq` / `fmov dN, r`; `vmovaps [rip + #label]`; `vpbroadcastd` |
| 32-bit lane add / xor / and / or | `a +% b` (or `a +%= b`), `a ^ b`, `a & b`, `a \| b` | `vpaddd`, `vpxord`, `vpand`, `vpor` / `add.4s`, `eor.16b`, `and.16b`, `orr.16b` |
| 32-bit lane shift & 1-insn rotate | `a >> k`, `a << k`, `vprord(a, k)` (`x86_64 needs avx512`), `rev32_16(a)` (`arm64`) | `vpsrld`/`vpslld`, `vprord` (`x86_64`); `ushr.4s`/`shl.4s`, `rev32.8h` (`arm64`) |
| 128-bit lane rotate / align | `ext4(a, b)`, `ext8(a, b)`, `ext12(a, b)` | `vpalignr` (`x86_64`) / `ext.16b` (`arm64`) |
| 32-bit lane shuffle / unpack | `unpacklo32/hi32(a, b)`, `unpacklo64/hi64(a, b)`, `uzp1_32/uzp2_32(a, b)`; `x86_64` only: `shuf32(a, imm)`, `shufps(a, b, imm)`, `blend32(a, b, imm)`, `shufi32x4(a, b, imm)` | `vpunpckldq`/`hdq`/`lqdq`, `vshufps`, `vpshufd`, `vpblendd`, `vshufi32x4` / `zip1.4s`/`zip2.4s`/`zip1.2d`/`zip2.2d`/`uzp1.4s`/`uzp2.4s` (`arm64`) |
| SHA-256 (`arm64`) | `x := sha256h(x, y, wk)`, `x := sha256h2(x, y, wk)`, `x := sha256su0(x, y)`, `x := sha256su1(x, y, z)` | `sha256h`/`sha256h2 qX, qY, vWK.4s`, `sha256su0`/`sha256su1 vX.4s, ...`: one instruction each; the variable assigned is the one given first |

On AArch64, `u32x4` uses 22 caller-saved NEON regs (`v0..v7, v16..v29`; `v8..v15` stay preserved). On x86-64, `u32x4` uses `xmm1..xmm14` and `u32x16` uses `zmm1..zmm30` (emitting `vzeroupper` automatically). A `for <target> { ... }` block may hold raw `x86.tab`/`arm64.tab` instructions instead (never both kinds).

**SIMD lane semantics and hardware SHA-256 layouts:**
- For `a = [a0,a1,a2,a3]`, `b = [b0,b1,b2,b3]` (lane 0 = low 32 bits): `unpacklo32 = [a0,b0,a1,b1]`, `unpackhi32 = [a2,b2,a3,b3]`, `unpacklo64 = [a0,a1,b0,b1]`, `unpackhi64 = [a2,a3,b2,b3]`, `uzp1_32 = [a0,a2,b0,b2]`, `uzp2_32 = [a1,a3,b1,b3]`, `ext4 = [a1,a2,a3,b0]`, `ext8 = [a2,a3,b0,b1]`, `ext12 = [a3,b0,b1,b2]`, `shuf32(a,imm) = [a[imm&3],a[(imm>>2)&3],a[(imm>>4)&3],a[(imm>>6)&3]]`, `shufps(a,b,imm) = [a[imm&3],a[(imm>>2)&3],b[(imm>>4)&3],b[(imm>>6)&3]]`, `blend32(a,b,m)` picks `b[i]` when bit `i` of `m` is 1.
- **Permuted round schedules:** derive each round's gather indices from the previous round's (or factor into `inline fn` / `for r in 0..N unroll`), not by hand.
- **Hardware SHA-256:** On **AArch64**, `abcd := sha256h(abcd, efgh, wk)` runs four rounds and gives the new `abcd`; `efgh := sha256h2(efgh, old, wk)` gives the new `efgh` from the `abcd` of **before** `sha256h` (copy it first: `let old: u32x4 := abcd`); `w0 := sha256su0(w0, w1)` then `w0 := sha256su1(w0, w2, w3)` give the next four schedule words. On **x86-64**, `sha256rnds2`, `sha256msg1`, `sha256msg2` are written as instructions; `sha256rnds2` packs `abef = [F,E,B,A]` and `cdgh = [H,G,D,C]` (consuming the two low 32-bit sums in `xmm0`). Neither needs a `needs` clause of its own.

### `inline fn` and the `std/` Library

To share repeated straight-line sequences (round functions, bit-packing steps, target-specialized rotates) with zero call overhead, define an `inline fn` with by-value, `var`, or compile-time `const` parameters, an optional return type (`-> ty`), optional contract clauses (`requires` is checked at every call site), and optional per-target `for <target>[:variant]` arms:

```ode
use vec = "7zpczpzr6tshzr6ew4fnhluakp3vs4q3xu4pndhflmztv6rdpqra"  // std/vec.ode

inline fn mix_step(var a: u32x4, var b: u32x4, c: u32x4) {
    a +%= b
    b := vec.rotr32(b ^ a, 8)
    a +%= c
}
```

At each call site `mix_step(v0, v1, m0)`, `var` params alias the caller's variables (zero copies), `const` params fold at compile time, and value params bind fresh locals. The body is pasted into the caller and verified there: it hides nothing, so a helper that follows a `def` with `if`s belongs in a `fn`.

Helper modules in `std/` have no compiler privilege: import by 52-char BLAKE3-256 digest (`ode hash std/*.ode`) with `--store std`:

| Module | BLAKE3-256 digest (`ode hash`) | Helpers (exact signatures) |
|---|---|---|
| `std/vec.ode` | `7zpczpzr6tshzr6ew4fnhluakp3vs4q3xu4pndhflmztv6rdpqra` | `rotr32(v: u32x4, const k: u64) -> u32x4` (`vprord` on `x86_64:avx512`, `rev32_16` on `arm64` when `k == 16`, shift-or otherwise), `rotl32(v: u32x4, const k: u64) -> u32x4`, `rotr32_x16(v: u32x16, const k: u64) -> u32x16`, `rotl32_x16(v: u32x16, const k: u64) -> u32x16`, `pack_u64x2(lo: u64, hi: u64) -> u32x4`, `const_u32x4(const a, const b, const c, const d) -> u32x4`, `rot_lanes(v: u32x4, const k: u64) -> u32x4` (1-insn lane rotate left by `k` in `1..3`: `[v[1],v[2],v[3],v[0]]`, etc.), `transpose_4x4(var r0, var r1, var r2, var r3)` (in-place 8-insn transpose using only 2 temporary registers) |
| `std/bytes.ode` | `ozgki74ogmdvuzubstiqnse5xlh2guawnta5dmhrmaqokwp3dfqa` | `load_u16_le(buf, i)`, `load_u16_be(buf, i)`, `store_u16_le(out, i, v)`, `store_u16_be(out, i, v)` |
| `std/int.ode` | `raeybpdavam7upiziaktzghulvfgv6er54pcn6xjgiq7uuoc6kvq` | `mul_const(x, const k)`, `min_u64(a, b)`, `max_u64(a, b)`, `clamp_u64(x, lo, hi)` (`requires lo <= hi`; spec `def min2`, `max2`, `clamp`) |

---

## 7. Static Performance Analysis (`ode advise --asm`)

Without running the binary, `ode advise --asm --all-archs` prints each variable's register or stack slot, the lowered assembly, and a calibrated pipeline simulation (`cyc/iter`, `cyc/B`, critical paths, `locality`, and hints `stlf-width`, `line-split`, `stream-count`, `stride-4k-alias`); `--lanes` traces SIMD shuffles word by word. Once the code is shown: keep hot state in caller-saved registers, resolve the hints, and run 2–4 independent chains side by side.

---

## 8. Release and Audit Checklist

1. **Contract:** every `def` terminates; `requires` states every bound; `trace depends on` names only what branches and addresses may depend on.
2. **Pack and audit:** `ode pack ... --c-abi` prints `VERDICT: shown`; `ode audit ... --expect-contract EXPECTED_ID` prints `shown` with 100% coverage of `.text`, `EXPECTED_ID` coming from the specification, audited independently.
