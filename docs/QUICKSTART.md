# Ode Quickstart

*For the complete High-Level Ode design, see [`paper/HIGH-LEVEL-ODE-SPEC.md`](../paper/HIGH-LEVEL-ODE-SPEC.md); for the core language and formal semantics, see [`paper/ODE.pdf`](../paper/ODE.pdf).*

When you write performance-critical code in C or assembly, you rely on an optimizing compiler or manual review not to introduce an out-of-bounds read, integer overflow, missed edge case, or data-dependent branch. An Ode source file (`.ode`) pairs a short mathematical specification (`def`) with structured, deterministic systems code (`fn`) that lowers 1-to-1 in written statement order to exact machine instructions. A prover searches for a `.proof` file (relied on for nothing), and a standalone verifier checks the compiled ELF object bytes directly against the contract.

---

## 1. A First Program: `all_zero`

Consider a function `all_zero` that tests whether every byte of an `n`-byte buffer is zero: on `[0, 0]` it returns `1`; on `[0, 7]` it returns `0`; on `[]` it returns `1`. One portable `.ode` file defines the specification (`def`), the contract (`fn`), and a single structured body that compiles and verifies for both `x86_64` and `arm64`:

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

- Every `def` is a pure mathematical definition evaluated over exact integers; `fn` binds that specification to native machine code.
- `a: n bytes` grants read-only access to `n` bytes at `a` (`n` is a `number`, an unsigned 64-bit integer; `u64` is a synonym for `number`, and `u8` adds `0 <= x <= 255`). Without an `out` buffer, any write to caller memory is refused.
- `returns zeros(a)` obliges the compiled machine code to return the exact value of `zeros(a)`.
- `trace depends on a, n` permits branches and memory addresses to depend on both the length `n` and the bytes of `a` (allowing early exit on the first nonzero byte).
- `stack 0` promises zero local stack workspace beyond the caller's return mechanism (when omitted on non-recursive functions, the compiler computes the exact stack budget automatically).
- Inside the body, `for i in 0..n` automatically tracks `0 <= i <= n` and `decreases n - i`, and lowers deterministically to exact machine code on both `x86_64` and `arm64` with zero spills.

---

## 2. Checking, Packing, Auditing, and Instant Assembly Feedback

Run all commands from the repository root (`python3 lang/ode_tool.py ...`, abbreviated `ode ...`):

```sh
# Development: compile, prove, and verify one target
python3 lang/ode_tool.py check paper/examples/all_zero_hl.ode --target arm64

# Instant (< 50 ms) register/spill map, exact lowered assembly, and static pipeline sim
python3 lang/ode_tool.py advise --asm paper/examples/all_zero_hl.ode --target arm64 --all-archs

# Release: emit ELF64 object (.o with embedded .ode.ocl) + separate .proof
# Pass --c-abi when linking against a legacy C or Rust caller; --verifier both runs
# both Lean odeverify and standalone Rust ode-verify2 (proof-core/verify2-rs)
python3 lang/ode_tool.py pack paper/examples/all_zero_hl.ode --c-abi --target arm64 \
  --verifier both --out /tmp/all_zero.o --proof /tmp/all_zero.proof

# Audit: verify 100% of .text against an independently expected contract ID
# (pass --verifier verify2 to audit with Rust ode-verify2 alone, without Lean installed)
python3 lang/ode_tool.py audit /tmp/all_zero.o --proof /tmp/all_zero.proof --verifier both \
  --expect-contract jbqyjqpese4s4cq35qxlhaevjvzuaqznquqw6mtlaqleluc25ika
```

The auditor obtains `--expect-contract` independently from the published specification—never from the object file under audit. `ode audit` checks that 100% of `.text` bytes belong to verified functions, no external relocations remain, `.ode.ocl` hashes to the expected 52-char base-32 BLAKE3 ID, and every requested verifier accepts `.proof`. `--verifier both` cross-checks the same `.statement` and order-independent (`r ...`) `.proof` with Lean 4 `odeverify` and standalone Rust `ode-verify2` (`proof-core/verify2-rs`).

### The Four Outcomes

| Tool outcome | Meaning | Next action |
|---|---|---|
| **`shown`** | Verified: every path of the compiled machine bytes meets the contract. | Ship the `.o` object file together with its `.proof` file. |
| **`refused with a proof`** | Counterexample: a concrete input shows the machine code violates the contract. | Fix the code or contract using the printed failing input. |
| **`no proof found`** | Inconclusive: no counterexample was found, and the prover could not close an obligation. | Strengthen loop `maintains` / `writes` / `join` facts or fix unintended branches. |
| **`run`** | Execution without a proof (concrete test or benchmark, not a verification verdict). | Verify with `ode check` or `ode pack` before shipping. |

---

## 3. Structured Language Summary

High-Level Ode lowers statements in exact written order with lexical block scoping and deterministic register allocation (check the exact variable-to-register mapping and spill count any time in `< 50 ms` via `ode advise --asm`):

| Construct | Syntax | Deterministic lowering & proof semantics |
|---|---|---|
| Immutable / mutable scalar | `let x := expr`, `var i: u64 := 0`, `var b: u8 := 0`, `{ ... }` | Allocates a register (`u8` records `0 <= b <= 255`); lexical `{ ... }` blocks and dead parameters reuse registers immediately. |
| Explicit stack variable | `stack var x: u64 := 0`, `stack let v: u32x4 := expr` | Places the variable in an explicit aligned stack slot instead of a register (avoids register pressure with no hidden spills). |
| Local stack buffer | `buf tmp[64] align 16` (or `align 64`) | Fixed aligned stack frame slot; no dynamic allocation. On `x86_64`, leaf frames using `align >= 16` or `u32x16` pad to keep `rsp` 16-byte aligned. |
| Exact arithmetic (default) | `a + b`, `a - b`, `a * K` (`K` a constant), `x += k`, `x -= k` | Verifier proves no 64-bit unsigned overflow or underflow. |
| Explicit wrapping mod $2^{64}$ | `a +% b`, `a -% b`, `x +%= k`, `x -%= k` | Emits hardware wraparound (`wrap` proof marker); enables single-compare unsigned range checks like `(c -% 65) <= 25`. |
| Bitwise & shifts | `a & b`, `a \| b`, `a ^ b`, `a << k`, `a >> k` | Exact bitmask (`& (2^w - 1)`), contiguous bitfields, power-of-two shifts (`<< k` / `>> k`). |
| Branchless select | `select(cond, then_expr, else_expr)` | Lowers directly to `cmov*` (x86-64) / `csel` (AArch64); safe on data kept out of the trace (`trace depends on ...`). |
| Scalar memory loads/stores | `a[i]`, `a.u16(i)`, `a.u32(i)`, `a.u64(i)`, `out[i] := v`, `out.u32(i) := v`, `out.u64(i) := v`, `buf.u32(i) := v`, `buf.u64(i) := v` | 1-, 2-, 4-, or 8-byte little-endian loads and 1-, 4-, or 8-byte stores uniformly across read-only, in-out (before and after partial writes), and stack buffers (`frameW`); pure write-only `out` buffers stay unreadable before write. |
| Bounded scalar types | `v: u32`, `v: u8`, `fn f(...) -> u32`, `-> u8`, `returns E below N` | Parameter types `u8` (`0..255`) and `u32` (`0..2^32-1`) add bounds automatically; bounded returns prove `ret < 2^32` / `256` / `N` at every `ret` in the callee and supply the exact upper bound to every caller (enabling exact `+` on helper results without opening the helper's spec). |
| Cache-line & page contracts | `requires aligned(x, A)`, `requires disjoint(a, b[, ...], G)` | `aligned(x, A)` (any power-of-two `A >= 2`, on pointers or numeric parameters) simplifies `x & (A-1) == 0` and `x & ~(A-1) == x`; `disjoint(..., G)` (explicit power-of-two granule `G >= 1`: `1` byte, `64`/`128` cache line, `4096`/`16384` VM page) prevents false sharing and propagates across runtime and constant arena sub-slices (`(arena, split)` and `(arena + split, n - split)`). |
| Prefetch & streaming stores | `prefetch_l1(p, off)`, `prefetch_nta(p, off)`, `stream_u32x4` / `stream_u32x16` (`x86_64`), `stream_u64x2` / `stream_u32x4x2` (`arm64`) | Explicit 1-to-1 lowering (`prefetcht0`/`prefetchnta`/`prfm`, `vmovntdq`/`stnp`); prefetch addresses are trace-checked (`touch(...)`) and x86-64 streaming stores enforce verified 16 B / 64 B alignment. |
| Branches | `if cond { ... } else if cond2 { ... } else { ... }` | Exact comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`) and short-circuit `&&`, `\|\|`, `!`. |
| Counted loop | `for i in lo..hi [step k] [maintains ...] [writes ...] { ... }` | Auto-tracks `lo <= i <= hi`, step alignment, `decreases hi - i`, and inherits all invariant dominating outer `if`-guards and `let` equalities automatically. |
| Compile-time unroll | `for i in 0..N [step k] unroll { ... }` | Expands straight-line at compile time with constant folding on `i` (zero loop overhead). |
| General loop | `while cond [maintains ...] [writes ...] decreases E { ... }` | Explicit termination measure `decreases E`; inherits invariant outer facts automatically. |
| Acyclic branch merge | `join maintains fact1, fact2` | Emits a `place` without `decreases` to merge `k` sequential `if/else` diamonds in linear `2k` steps instead of `2^k` paths; automatically inherits enclosing `while`/`for` `maintains` and earlier `join` facts for variables not written since (place `join` before updating a `while` `decreases` variable). |
| Calls & tail calls | `let r := helper(a, b)`, `return helper(a, b)` | Plain `fn` uses Ode's fast calling convention (auto-derived exact `preserves`, up to 12 register parameters on private helpers on both `x86_64` and `arm64`; C-ABI entry `fn`s take up to 6 on `x86_64`, 8 on `arm64`); `return helper(...)` lowers to a verified tail jump (`jmp`/`b`). |

**Output-buffer loop invariants (`writes`):** For `out: N bytes` with `ensures out = f(args)`, declare `writes out[.. j] = f(args)` on a loop that counts up (the bytes before `j` are written) or `writes out[j ..] = f(args)` on one that counts down (the bytes from `j` on), where `def f(args) { [ E for k in 0..N ] }` makes the list byte by byte.

**Loop invariants for scans, accumulators, and fixed rounds:**
- **Inductive bounds (not fixed caps):** Write `maintains acc <= K * i` (scales with `i`, not a fixed cap `acc <= K * N` which fails on the back-edge), and `s * g <= n` for stride `s` (not `s * g + s <= n`, false at exit `s * g == n`).
- **Progress relations:** Carry `maintains pred(buf, 0, n) == pred(buf, i, n)` so the return value follows at exit (never assert `pred(buf, i, n) == 1` before inspecting `i..n`).
- **Fixed rounds over vector `buf`s:** Mark fixed-bound round loops `for r in 0..N unroll` so stack-buffered vector words stay known across iterations (runtime loop headers generalize the frame).
- **Scalar stack variables are variables like any other:** a `u64`/`u8` `stack var` may be named in `maintains`/`writes`/`decreases`/`join`, may change inside a loop, and keeps its value across a `join`. A vector (`u32x4`) does not survive a `join`, in a stack slot or in a register: load or compute it after the `join`.

---

## 4. Multi-File Namespaces (`use`) and Trace Policies (`trace depends on`)

In Ode, the **trace** of an execution is the sequence of instruction addresses executed and memory addresses accessed. Given fixed buffer addresses and lengths, two executions whose inputs agree on everything listed in `trace depends on` are proved to follow the exact same instruction and address trace. (Physical effects outside the architectural trace—speculative execution, power draw, and variable instruction latency—are not modeled.)

- Omitting `trace depends on` (or writing `trace depends on nothing`) keeps every input value and every buffer byte out of the trace.
- `trace depends on n` permits branches and memory addresses to depend only on `n`, never on any byte in memory.
- `trace depends on a, n` permits dependence on both `n` and the bytes of `a`.

Import another `.ode` file under a closed local alias using its 52-character lowercase base-32 BLAKE3-256 digest (`ode hash eq_spec.ode`) and refer to its definitions or functions as `alias.name`. Below is a complete constant-time byte-slice comparison using `select` so no branch ever depends on input bytes:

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

Because `select(va != vb, 1, diff)` lowers directly to `cmp` + `cmovne` (x86-64) or `cmp` + `csel` (AArch64) with zero conditional jumps on `va` or `vb`, the verifier approves `trace depends on n` on both architectures.

---

## 5. Helper Functions, Recursion, and Calling Conventions

Every plain `fn` in `.ode` stays free of C-ABI boilerplate. When one Ode function calls another (in the same file or across `use`-imported files, written in any order), the compiler automatically derives the callee's exact `preserves` set so caller registers stay live across the call with minimal or zero stack spills. Only the exported boundary packed with `ode pack --c-abi` follows System V AMD64 (`rdi..r9`, return `rax`) / AAPCS64 (`x0..x7`, return `x0`). For private non-recursive helper `fn`s, omit `stack N` — the compiler computes the exact stack frame automatically so you never understate a callee's saved-register slot by 16 bytes.

**Direct self-recursion:** A recursive function declares a `decreases arg` clause (where `arg` is a parameter listed in `trace depends on`) and a linear stack budget `stack C + D * arg` (for example `stack 64 + 64 * depth` for frame size `<= 64` bytes per recursive level) or logarithmic `stack C + D * bits(arg)`:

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

Portable functions use a single `{ ... }` body. When you want architecture-specific vector widths, CPU feature gates (`needs avx`, `needs avx512`), or hardware-specific cache-line/page preconditions (`requires aligned(rows, 64), disjoint(rows, steps, 64)` on `x86_64` vs. `requires aligned(rows, 128), disjoint(rows, steps, 128)` on `arm64`), write target blocks `for x86_64 [needs ...] [stack ...] [requires ...] { ... }` and `for arm64[:variant] [needs ...] [stack ...] [requires ...] { ... }`:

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

**SIMD lane semantics and hardware SHA-256 layouts** (run `ode advise --lanes FILE.ode --target TARGET` to trace vector lanes concretely):
- For `a = [a0,a1,a2,a3]`, `b = [b0,b1,b2,b3]` (lane 0 = low 32 bits): `unpacklo32 = [a0,b0,a1,b1]`, `unpackhi32 = [a2,b2,a3,b3]`, `unpacklo64 = [a0,a1,b0,b1]`, `unpackhi64 = [a2,a3,b2,b3]`, `uzp1_32 = [a0,a2,b0,b2]`, `uzp2_32 = [a1,a3,b1,b3]`, `ext4 = [a1,a2,a3,b0]`, `ext8 = [a2,a3,b0,b1]`, `ext12 = [a3,b0,b1,b2]`, `shuf32(a,imm) = [a[imm&3],a[(imm>>2)&3],a[(imm>>4)&3],a[(imm>>6)&3]]`, `shufps(a,b,imm) = [a[imm&3],a[(imm>>2)&3],b[(imm>>4)&3],b[(imm>>6)&3]]`, `blend32(a,b,m)` picks `b[i]` when bit `i` of `m` is 1.
- **Permuted round schedules:** Derive each round's gather indices mechanically from the previous round (or factor into `inline fn` / `for r in 0..N unroll`) rather than copying indices by hand.
- **Hardware SHA-256:** On **AArch64**, `abcd := sha256h(abcd, efgh, wk)` runs four rounds and gives the new `abcd`; `efgh := sha256h2(efgh, old, wk)` gives the new `efgh` from the `abcd` of **before** `sha256h` (copy it first: `let old: u32x4 := abcd`); `w0 := sha256su0(w0, w1)` then `w0 := sha256su1(w0, w2, w3)` give the next four schedule words. On **x86-64**, `sha256rnds2`, `sha256msg1`, `sha256msg2` are written as instructions; `sha256rnds2` packs `abef = [F,E,B,A]` and `cdgh = [H,G,D,C]` (consuming the two low 32-bit sums in `xmm0`). Neither needs a `needs` clause of its own.

### Zero-Overhead Helpers (`inline fn`) and the Ordinary `std/` Library

To share repeated sequences (round functions, bit-packing steps, target-specialized rotates, constant-multiplier expansions) with zero call overhead and without losing surrounding path facts across a call boundary, define a hygienic `inline fn` with by-value, `var`, or compile-time `const` parameters, optional return type (`-> ty`), optional contract clauses (`requires` checked strictly at every call site via a non-generalizing `check`), and optional per-target `for <target>[:variant]` arms:

```ode
use vec = "7zpczpzr6tshzr6ew4fnhluakp3vs4q3xu4pndhflmztv6rdpqra"  // std/vec.ode

inline fn mix_step(var a: u32x4, var b: u32x4, c: u32x4) {
    a +%= b
    b := vec.rotr32(b ^ a, 8)
    a +%= c
}
```

At each call site `mix_step(v0, v1, m0)`, `var` params alias caller variables directly (zero copies), `const` params fold at compile time, and value params bind fresh locals verified in place. If an `inline fn` has multiple `select`s/branches and is called repeatedly inside a loop, add `returns <spec_expr>` (triggering an automatic `join` merge) or factor it into a separate `fn` so paths stay linear.

Auditable helper modules in `std/` carry zero special compiler privilege — import by 52-char BLAKE3-256 digest (`ode hash std/*.ode`) with `--store std`:

| Module | BLAKE3-256 digest (`ode hash`) | Helpers (exact signatures) |
|---|---|---|
| `std/vec.ode` | `7zpczpzr6tshzr6ew4fnhluakp3vs4q3xu4pndhflmztv6rdpqra` | `rotr32(v: u32x4, const k: u64) -> u32x4` (`vprord` on `x86_64:avx512`, `rev32_16` on `arm64` when `k == 16`, shift-or otherwise), `rotl32(v: u32x4, const k: u64) -> u32x4`, `rotr32_x16(v: u32x16, const k: u64) -> u32x16`, `rotl32_x16(v: u32x16, const k: u64) -> u32x16`, `pack_u64x2(lo: u64, hi: u64) -> u32x4`, `const_u32x4(const a, const b, const c, const d) -> u32x4`, `rot_lanes(v: u32x4, const k: u64) -> u32x4` (1-insn lane rotate left by `k` in `1..3`: `[v[1],v[2],v[3],v[0]]`, etc.), `transpose_4x4(var r0, var r1, var r2, var r3)` (in-place 8-insn transpose using only 2 temporary registers) |
| `std/bytes.ode` | `ozgki74ogmdvuzubstiqnse5xlh2guawnta5dmhrmaqokwp3dfqa` | `load_u16_le(buf, i) -> u64`, `load_u16_be(buf, i) -> u64`, `store_u16_le(out, i, v)`, `store_u16_be(out, i, v)` |
| `std/int.ode` | `raeybpdavam7upiziaktzghulvfgv6er54pcn6xjgiq7uuoc6kvq` | `mul_const(x: u64, const k: u64) -> u64`, `min_u64(a, b) -> u64`, `max_u64(a, b) -> u64`, `clamp_u64(x, lo, hi) -> u64` (`requires lo <= hi`; also exports spec `def min2`, `def max2`, `def clamp`) |

---

## 7. Static Performance Analysis (`ode advise --asm`)

Without running the binary, `ode advise --asm --all-archs` prints the exact `variable -> reg/[sp+off]` table, source-to-assembly lowering, and a calibrated pipeline simulation (`cyc/iter`, `cyc/B`, bottlenecks, critical paths, `locality`, `memory_footprint`, and hints `stlf-width`, `line-split`, `stream-count`, `stride-4k-alias`). Pass `--lanes` to trace SIMD vector shuffles word-by-word against the contract.

Key levers visible in `ode advise --asm`:
- **Eliminate spills and callee-saves:** shrink live ranges or `unroll` so hot state stays in caller-saved registers.
- **Avoid cache/forwarding hazards:** resolve `stlf-width`, `line-split`, `stream-count`, and `stride-4k-alias`; declare `aligned(buf, 64)` / `disjoint(a, b, 64)` for partitioned buffers.
- **Interleave chains & widen loads:** compute 2–4 independent lanes/blocks side by side, widen reads (`.u32`/`.u64`/`.u32x4`/`.u32x16`), and keep hot checks branchless with `select` and `(c -% lo) <= hi - lo`.

---

## 8. Release and Audit Checklist

1. **Contract:** Every `def` terminates; `requires` states every buffer bound, `aligned(x, A)`, and `disjoint(a, b, ..., G)` precondition; `trace depends on` names only inputs permitted in branches and addresses.
2. **Verify and pack:** `ode pack FILE.ode --c-abi --target TARGET --out FILE.o --proof FILE.proof` prints `VERDICT: shown`.
3. **Independent audit:** `ode audit FILE.o --proof FILE.proof --expect-contract EXPECTED_ID` prints `shown` with 100% coverage of `.text`, where `EXPECTED_ID` comes from the independently audited specification.
