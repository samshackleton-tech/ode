# Ode Quickstart

*Language Report: [`paper/ODE.pdf`](../paper/ODE.pdf); printable edition: [`paper/quickstart.pdf`](../paper/quickstart.pdf); auditor guide: [`docs/ODE-FOR-AUDITORS.md`](ODE-FOR-AUDITORS.md).*

Start with three questions. What is the mathematical answer? How will the machine compute it? Why do those instructions give that answer? In one Ode file (`.ode`), write a pure specification (`spec fn`) beside the implementation (`fn`). A loop invariant records the key step of the argument. The prover fills in details; the auditor need not rely on it.

---

## 1. A First Program: `all_zero`

`all_zero` tests whether every byte of a slice `a: &[trace u8]` is zero: on `[0, 0]` it returns `true` (`1`); on `[0, 7]`, `false` (`0`); on `[]`, `true`. One portable `.ode` file (`paper/examples/all_zero_hl.ode`) holds the specification (`spec fn`), the contract (`extern "C" fn`), and a single structured body that compiles and dual-verifies for both `x86_64` (13 instructions, 48 B) and `arm64` (13 instructions, 52 B):

```ode
spec fn zero_from(a: &[u8], at: nat) -> bool
    requires at <= a.len
    decreases a.len - at
{
    if at == a.len { true }
    else if a[at] != 0 { false }
    else { zero_from(a, at + 1) }
}

spec fn zeros(a: &[u8]) -> bool { zero_from(a, 0) }

extern "C" fn all_zero(a: &[trace u8]) -> trace bool
    ensures result == zeros(a)
    stack(0)
{
    for i in 0..a.len
        invariant zeros(a) == zero_from(a, i)
    {
        if a[i] != 0 { return false }
    }
    return true
}
```

**Why the loop works.** Initially the invariant is the definition of `zeros`. A nonzero byte settles the answer: `false`. A zero byte makes `zero_from(a, i)` equal to `zero_from(a, i + 1)`, preserving the invariant. At `i == a.len` no bytes remain, so the answer is `true`.

Check each `spec fn` against its argument and result types and show that it terminates on its domain. Here `a.len - at` decreases at every recursive call. The verdict `shown` concerns the decoded statement, which omits the types of specification formals and results.

- `=` binds immutable definitions (`const`, `type`, `let`, `use`), `:=` mutates (`var`, assignment, stores), and `==` tests equality everywhere including `ensures` and `invariant`.
- `a: &[trace u8]` passes a read-only byte slice (`a` pointer + `a.len` unsigned 64-bit length) and marks its bytes `trace`-visible to allow early exit (§4 covers trace-equal code). Without `&out` or `&mut`, any write to caller memory is refused.
- `ensures result == zeros(a)` fixes the return value; `stack(0)` caps stack use below the caller's return slot (inferred automatically when omitted on non-recursive `fn`).
- With identical canonical contracts (`stack(0)`, no `needs`), x86-64 and AArch64 share the exact same 52-char contract ID (`yxweman3yfmy4c5jsrwog5ipwi7px4lmmzse4admez72yn2zrcra`)—matching the hand-written assembly `paper/examples/all_zero.ode` byte-for-byte.

---

## 2. Checking, Packing, and Dual Auditing

Run all commands from the repository root (`python3 lang/ode_tool.py ...`, abbreviated `ode ...`). `--target` selects the target ISA (`x86_64` or `arm64`); `--arch NAME` or `--all-archs` selects calibrated pipeline models for static advice:

```sh
# Development: type-check, compile, prove, and verify one target
python3 lang/ode_tool.py check paper/examples/all_zero_hl.ode --target arm64

# Instant variable-to-register map, lowered assembly, and static pipeline advice (no Lean)
python3 lang/ode_tool.py advise --asm paper/examples/all_zero_hl.ode --target arm64 --all-archs

# Release: one ELF64 library with .ode.ocl and .ode.proof inside
# --fn defaults to the last fn in SRC; --c-abi exports the C ABI; --verifier both runs Lean + Rust
python3 lang/ode_tool.py pack paper/examples/all_zero_hl.ode --c-abi --target arm64 \
  --verifier both --out /tmp/all_zero.o

# Audit (mode 1: match independently expected contract ID obtained from your spec/registry, never the .o)
python3 lang/ode_tool.py audit /tmp/all_zero.o --verifier both \
  --expect-contract yxweman3yfmy4c5jsrwog5ipwi7px4lmmzse4admez72yn2zrcra
```

Recorded output of `ode audit --verifier both --expect-contract ...`:

```text
BINARY:   /tmp/all_zero.o
  AUDIT MODE:        match independently expected contract
  TARGET:            arm64
  ABI:               AAPCS64 (arm64 C ABI)
  BLAKE3(binary):    i55jndng5tudp7wbmy6vroa7jpupmjnghrcivaeael7u3jbedzjq
  BLAKE3(contract):  yxweman3yfmy4c5jsrwog5ipwi7px4lmmzse4admez72yn2zrcra  (embedded .ode.ocl)
  SYMBOL:            ode_yxweman3yfmy4c5jsrwog5ipwi7px4lmmzse4admez72yn2zrcra
  OBLIGATIONS:       requires=0, needs=none, stack=0
  TRACE POLICY:      a0, a0.len
  COVERAGE:          100% of .text (1 function, 13 instructions, 52/52 B; 1 exported symbol, 0 extra exec sections, 0 hooks, 0 external undefs)
  PROOF:             1467 B in .ode.proof
  FRONT END:         ELF64 + decoder (Python)
  VERIFIERS:         odeverify (shown), verify2 (shown)
  VERDICT:           shown
```

Distribute source or send the `.o` library from `ode pack`. `ode audit` requires its embedded proof and never searches for one. Choose the mode that answers your question:

- **Match:** `--expect-contract ID` or `--contract FILE` checks against your choice.
- **Review:** `--show-contract` alone prints the embedded contract. Add `--glossary` for local display names.
- **Validate:** With neither, the audit checks internal consistency, not whether the contract is the one you wanted.

Rust alone (`--verifier verify2`) needs no Lean installation. The Lean soundness proof covers the Lean verifier, not Rust.

**Inspect a deduction.** Run `ode advise /tmp/all_zero.o`. Add `--line 12` to see why adding the address and index gives a nonnegative sum. In this build lines 12–17 contradict the negated goal; use your listing's line numbers. For discovery attempts instead, add `--show-search` to `pack`.

### What the verdict covers

To conclude that the ELF64 object meets the contract you ordered, check three things:

1. **Verification.** If a sound verifier accepts the embedded proof for the decoded statement, the decoded instructions meet that statement's contract under the instruction-table semantics.
2. **Binding.** With either verifier you rely on the same Python front end for the link to the object. It checks the ELF64 subset, resolves the contract, translates export and helper contracts, binds calls and accounts for all of `.text`, including padding. Lean's proof does not cover that translation.
3. **Expectation.** Match the contract against an independent choice (`--expect-contract` or `--contract`). Also check `TARGET` and `ABI`.

The audit stops at `.o`. Linking relies on the linker and loader for placement, direct in-range relocations, entry resolution and W^X. The proof does not cover contract omissions, post-link changes or microarchitectural channels.

For C/Rust callers, pass capabilities as pointers (`const uint8_t *`/`uint8_t *`, `*const u8`/`*mut u8`); `&[T]` adds a trailing `uint64_t` length. Declare scalar arguments and returns as `uint64_t`/`u64`, even for narrow types. Supply values in `[0, 2^w - 1]` for width `w`. Use `void`/`()` for no result.

### Verifier Verdicts, Tool Outcomes, and Exit Statuses

Use the outcome and exit status to decide what to check next.

| Outcome | Tool(s) & exit | Meaning | Next action |
|---|---|---|---|
| **`shown`** | `audit`, `pack` (`0`); `check` (`0`, or `2` if budget exceeded) | Every selected verifier accepted every path of `.statement` under the contract and table semantics. | Run `ode audit OBJ --expect-contract EXPECTED_ID --verifier both`; confirm `TARGET`, `ABI`, `COVERAGE: 100% of .text`. |
| **`refused with a proof`** | `check`, `refute` (`1`) | Concrete table-semantics execution on an admissible input disagrees with the contract. | Fix code or contract using the printed failing input. |
| **`no proof found`** / `refused` | `check`, `pack`, `audit`, verifiers (`1`) | Search stop (not a counterexample) or `audit` rejected proof/ELF/ID. | Read the obligation site first. A required bound must hold on this path; a specification condition may need proof cases (proof cases never permit new trace dependencies). |
| **Budget / CLI or syntax error** | `check`, `advise`, parser (`2`) | Syntax/type/register/CLI error, or author `--max-*` exceeded. Never alters `ode audit`. | Fix syntax/flags or adjust limits (raising contract `stack` changes `.ode.ocl` ID). |
| **`run`** / sampled check | `spec-test` (`0`), `refute` no-hit (`0`) | Concrete execution without a proof (never a verification verdict). | Verify with `ode check` and `ode pack` / `ode audit`. |

---

## 3. Structured Language, Types, and Memory Model

Specifications and machine code share one expression grammar. The table relates each construct to its effect. The compiler lowers instructions in written order without adding spills. `ode advise SRC --asm` shows each register or stack slot.

| Construct | Syntax | Deterministic lowering & proof semantics |
|---|---|---|
| Bindings & blocks | `const K: u64 = e`, `let x = e`, `var i: u64 := 0`, `var w: u32 := 0`, `{ ... }` | `const` requires a type; `let` binds immutably (`=`); `var` mutates (`:=`). `{ ... }` and `drop x` release registers immediately. |
| Refinements & capabilities | `u64<lo..hi>`, `&[T]`, `&[T; N]`, `&out [T; N]`, `&mut T ~> U`, `&Struct`, `old(x)` | `hi` is **exclusive** (`u64<0..B>` means `< B`). Refinement returns and refined struct fields (`&out Struct` / `&Struct` / `Fe[B]`) propagate bounds across calls. `&out` writes disjoint memory; `&mut` reads/writes; `&Struct` passes read-only structs (1 reg). |
| Explicit stack frames | `frame var st: S`, `frame(x86_64) var x: u64`, `frame(x86_64) p: u64`, `var tmp: [u8; 64] align(64)` | Zero hidden spills (`frame(arch)` works on locals and parameters and is stripped from `.ocl`). Regs: `x86_64` 12 scalar (6 CS), 14 `u32x4`; `arm64` 22 (10), 22. |
| Exact & wrapping arithmetic | Exact: `+`, `-`, `a * K` (`K` const); Wrapping mod `2^w`: `+%`, `-%`, `*%` | Exact ops prove no overflow/underflow. Wrapping ops (`+%`, `-%`, 1-insn `imul`/`mul` `*%`) work identically in `spec fn` and `fn`. |
| Bitwise & shifts | `a & b`, `a \| b`, `a ^ b`, `a << k`, `a >> k`, `a >>> k` | Scalar `&`, `\|`, `^` and constant shifts `k` in `0..63` work in code and specs (`>>>` rotates 32-bit `u32` words). |
| Branchless select | `select(cmp, t, f)` | Lowers to `cmp` + `cmov*`/`csel` (one comparison; **eager:** both arms must be safe to evaluate and do not hide addresses/trip counts; bind runtime calls first with `let`, or use `if`/`else` when `trace`-authorized). |
| Scalar & strided memory | `a[i]`, `a.u32(i)`, `a.u64(i)`, `out[i] := v`, `out.u32(i) := v`, `out.u64(i) := v`, `[Struct; N]` | Read-only `&[u8]` accepts dynamic length `a.len` (fixed `&[u8; N]` coerces to `&[u8]` at calls); `&out`/`&mut` take fixed `N`. `[Struct; N]` lowers to SoA strided `le_bytes`. |
| Contracts, prefetch, streams | `requires ...`, `ensures ...`, `aligned(x, A)`, `disjoint(a, b, G)`, `prefetch_*`, `stream_*` | `requires`: linear comparisons over scalar params, `.len`, `const`s, or constant bounds `p.f < CONST` on fixed `&Struct` (never field-to-field or `spec fn` calls). Non-void `fn` uses `result == E` for `-> T`, or `r == E` for `-> (r: T)`; outputs use `out == E`, every `out.f == E`, and optional `out.f < B`. Keep `<= 6` ABI args on C-ABI `x86_64` fns (`&[T]` takes 2). |
| Runtime loops | `for i in lo..hi [step k] invariant ...`, `while cond invariant ... decreases E` | `for` proves `lo <= hi` and auto-tracks `lo <= i <= hi` and `decreases hi - i`. Prefix writes on contract parameter `out` use `invariant out[0..i] == f(...)[0..i]` or `invariant out[0..i] == [expr for j in 0..i]`. |
| Compile-time replication | `unroll i in lo..hi { ... }`, `proto` / `mixin` / `fix`, `inline fn` | Expands straight-line before lowering (`proto`/`mixin`/`fix` resolve `self`/`super`/`override` with contravariant `needs(...)`). `ODE_PROVE_MAX_FACTS` (default `1600`; `=0` disables cap) reports the `.ode` line when hit. |
| Acyclic branch merge | `join invariant fact1, fact2` | Merges `k` `if`/`else` diamonds into `2k` segments; pre-join output writes, completed ranges, and vector/slot bindings survive `join` cleanly. |
| Calls & tail calls | `let r = helper(a, b)`, `return helper(a, b)`, `calling { preserves_all }` | Private calls derive exact `preserves` (`calling { preserves_all }` preserves every non-return GPR). Byte-output callees support strided `le_bytes(1\|2\|4\|8, ...)` runs and combined `&out` + scalar returns; `return helper(...)` tail-jumps when frame/ABI match. |

**Output loops:** Specify the whole result with `ensures out == [expr for i in 0..N]` or `le_bytes(eb, [...])`. A prefix invariant describes one already-written, zero-based prefix of a writable contract parameter; express its value using contract inputs and supported scalar bindings, not a local scratch buffer. Pass several words between helpers in a stack array such as `var tmp: [u64; 4] align(8)`.

---

## 4. Multi-File Namespaces (`use`) and Trace Policies

The **trace** is the sequence of executed instruction addresses and accessed memory addresses (including prefetches). For any linked program `p` and contract accepted by `verdictAll` (`shown`), and two valid entry states agreeing on `rip`, `.rodata` bases `data`, initial `trace`, `rsp`/`sp`, return address (`[rsp..rsp+8)`/`x30`), pointers, lengths, and every `trace`-typed input or `reveal` expression, `verify_all_trace` proves both plain terminating runs emit identical traces. (Speculation, power draw, and variable latency lie outside this model.)

- **Default is trace-equal:** Omitting `trace` keeps every scalar parameter and buffer byte out of the trace (only fixed entry pointers and declared slice lengths `a.len` may appear in the trace).
- **Explicit disclosures:** Mark a contract argument `trace` (e.g., `a: &[trace u8]`, `c: trace u8`) or add `reveal pred(want, tag)` on the contract to permit trace dependence on that value. A local `trace` annotation never expands what the entry contract permits.

Every `.ode` file is a closed local namespace. Use `ode hash file.ode` to obtain the 52-character BLAKE3 digest of the source. Write `use alias = "DIGEST"` and refer to a definition as `alias.name`. The default store includes `std/`; add other stores with `--store DIR`. A module digest identifies source, not a contract or an object.

Below is a dual-verified, constant-time example importing `std/xxh64.ode` (`cglbp4jzo2nh57oz6xmauss2j7r42nc2zzmidijrxurjnmtnfzya`). Neither `seed` nor `lane` is marked `trace`, so `shown` proves the instruction stream and memory addresses are independent of both inputs:

```ode
use xxh = "cglbp4jzo2nh57oz6xmauss2j7r42nc2zzmidijrxurjnmtnfzya"  // std/xxh64.ode

struct MixState { acc: u64, }

extern "C" fn xxh_pack(out: &out [u8; 8], seed: u64, lane: u64) -> (h: u64)
    ensures h == xxh.xxh64_avalanche_spec(xxh.xxh64_step(seed, lane)),
            out == [u8((seed +% i) & 255) for i in 0..8]
    stack(192)
{
    frame(x86_64) var st: MixState
    let m = xxh.xxh64_mix_lane(seed, lane)
    st.acc := xxh.xxh64_avalanche(m)
    for i in 0..8
        invariant out[0..i] == [u8((seed +% j) & 255) for j in 0..i]
    {
        out[i] := u8(seed +% i)
    }
    return st.acc
}
```

For a slice-length-only trace policy (bytes kept out of the trace while the loop runs to `a.len`), pass `a: &[u8]` without `trace` and avoid data-dependent branches:

```ode
spec fn count_from(a: &[u8], b: &[u8], i: nat, acc: nat) -> nat
    requires i <= a.len, a.len == b.len
    decreases a.len - i
{
    if i >= a.len { acc }
    else { count_from(a, b, i + 1, acc + (((a[i] + 256 - b[i]) % 256) + 255) / 256) }
}

spec fn count_diff(a: &[u8], b: &[u8]) -> nat { count_from(a, b, 0, 0) }

extern "C" fn ct_count_diff(a: &[u8], b: &[u8]) -> u64
    requires a.len == b.len, a.len < 4294967296
    ensures result == count_diff(a, b)
    stack(0)
{
    var acc: u64 := 0
    for i in 0..a.len
        invariant acc <= i, count_diff(a, b) == count_from(a, b, i, acc)
    {
        let diff: u64 = (a[i] + 256 - b[i]) & 255
        acc := acc + ((diff + 255) >> 8)
    }
    return acc
}
```

---

## 5. Helper Functions, Calling Conventions, and Direct Recursion

`weighted_sum` stops at the first weight of 255. Give the caller a helper contract so it need not inspect the branches in `weight` (`paper/examples/weighted_sum.ode`):

```ode
spec fn weight(c: u8) -> nat { if c < 100 { c } else { 255 } }

spec fn sum_from(a: &[u8], i: nat, acc: nat) -> nat
    requires i <= a.len
    decreases a.len - i
{
    if i >= a.len { acc }
    else if weight(a[i]) == 255 { acc }
    else { sum_from(a, i + 1, acc + weight(a[i])) }
}

spec fn weighted(a: &[u8]) -> nat { sum_from(a, 0, 0) }

fn weight_of(c: trace u8) -> trace u8
    ensures result == weight(c)
{
    if c < 100 { return c }
    return 255
}

extern "C" fn weighted_sum(a: &[trace u8]) -> trace u64
    requires a.len <= 1000
    ensures result == weighted(a)
{
    var acc: u64 := 0
    for i in 0..a.len
        invariant acc <= 255 * i, weighted(a) == sum_from(a, i, acc)
    {
        let w: trace u8 = weight_of(a[i])
        if w == 255 { return acc }
        acc := acc + w
    }
    return acc
}
```

Expand `sum_from` **once at the current state**. By the helper contract, `w == weight(a[i])`. If `w == 255`, the result is `acc`. Otherwise finish from `i + 1, acc + w`: precisely the next loop state. Since `w <= 255`, the sum is at most `255 * (i + 1)`. The bound and the result equality do different jobs.

**Calls and direct self-recursion:** Between private Ode helpers (in any source order, same file or `use`-imported), the compiler derives exact `preserves` sets automatically (`calling { preserves_all }` preserves all non-return GPRs) and verifies bottom-up; `extern "C" fn` (or `--c-abi`) exports System V AMD64 / AAPCS64. A directly self-recursive `fn` declares `decreases d` (`d` must be `trace`-typed) and a linear (`C + D * d`) or logarithmic (`C + D * bits(d / K)`) stack bound; `return rec_all_zero(...)` lowers to recursive `call`/`bl` + `ret` (never a tail jump):

```ode
spec fn zero_prefix(a: &[u8], d: nat) -> bool
    requires d <= a.len
    decreases d
{
    if d == 0 { true }
    else if a[d - 1] != 0 { false }
    else { zero_prefix(a, d - 1) }
}

extern "C" fn rec_all_zero(a: &[trace u8], d: trace u64) -> trace bool
    requires d <= a.len, a.len <= 65536
    ensures result == zero_prefix(a, d)
    decreases d
    stack(32 + 32 * d)
{
    if d == 0 { return true }
    if a[d - 1] != 0 { return false }
    return rec_all_zero(a, d - 1)
}
```

---

## 6. Target Blocks, Raw `asm`, Typed SIMD, and `std/`

Portable functions use one `{ ... }` body. For target SIMD widths or CPU feature gates (`needs(sse41)`/`needs(avx)`/`needs(avx2)`/`needs(avx512)`/`needs(sha)`; `arm64` `needs(sha2)`/`needs(sha3)`), nest target blocks inside the function body: `fn ... { for x86_64 [needs(...)] { ... } for arm64 [needs(...)] { ... } }`. Mark hand-scheduled assembly explicitly as **`for x86_64 [stack(N)] [calling { ... }] asm { ... }`** or **`for arm64 ... asm { ... }`** (refusing HL statements).

| SIMD Operation | Syntax (`u32x4` both arches; `u32x16` `x86_64 needs(avx, avx512)`) | Representative lowering (`x86_64` / `arm64`) |
|---|---|---|
| Vector load / store | `inp.u32x4(off)` / `out.u32x4(off) := v` (and `.u32x16`) | `vmovdqu` (128b) / `vmovdqu32` (512b); `ldr qN`/`str qN` (fixed-count reads use const 4-aligned offsets; output stores accept moving offsets) |
| Scalar/const/broadcast | `u64_to_vec(x)`, `const_u32x4(label)` (`x86_64`), `broadcast_u32x16(w)` (`x86_64`) | `vmovq`/`fmov dN, r`; `vmovaps [rip+#label]`; `vpbroadcastd` |
| Lane ALU & shifts | `a +% b`, `a ^ b`, `a & b`, `a \| b`, `a >> k`, `a << k`, `vprord(a, k)` (`avx512`), `rev32_16(a)` (`arm64`) | `vpaddd`/`vpxord`/`vpand`/`vpor` (`vpandd`/`vpord` on `zmm`)/`vpsrld`/`vpslld`/`vprord`; `add.4s`/`eor.16b`/`and.16b`/`orr.16b`/`ushr.4s`/`shl.4s`/`rev32.8h` |
| Shuffles & align | `ext4`/`ext8`/`ext12`, `unpacklo32/hi32/lo64/hi64`, `uzp1_32/uzp2_32`; `x86_64`: `shuf32`, `shufps`, `blend32`, `shufi32x4` | `vpalignr`, `vpunpck*`, `vpshufd`, `vshufps`, `vpblendd`, `vshufi32x4`; `ext.16b`, `zip1`/`zip2`, `uzp1`/`uzp2` |
| SHA-256 (`arm64`) | `x := sha256h(x, y, wk)`, `sha256h2`, `sha256su0`, `sha256su1` (`needs(sha2)` auto-added) | One instruction each (`x` must be the first argument; copy `abcd` before `sha256h` for `sha256h2`) |

On `arm64`, `u32x4` uses 22 caller-saved NEON registers (`v0..v7, v16..v29`; AAPCS64 preserves the low 64 bits of `v8..v15`, which the allocator excludes). On `x86_64`, `u32x4` uses `xmm1..xmm14` and `u32x16` uses `zmm1..zmm30` (emitting `vzeroupper` automatically on exit). `x86_64` `sha256rnds2` (round-key sum in `xmm0`), `sha256msg1`, and `sha256msg2` are raw `asm` (`needs(sha)`).

### `inline fn` Templates and the `std/` Library

A callable `fn` requires `ensures`. Use `inline fn` for small straight-line templates: a void `inline fn` is called as a statement, while a value-returning template declares `-> ty` and returns a value (`comptime` binds compile-time constants):

```ode
use vec = "iezlfxtua3vrjr4qolftf352l5tib24uzusoykw5cwe4aqjgujqa"  // std/vec.ode

inline fn mix_step(a: u32x4, b: u32x4, c: u32x4, comptime r: u64) -> u32x4 {
    let t = a +% b
    return vec.rotr32(b ^ t, r) +% c
}
```

`std/` modules have zero compiler privilege and sit in the default hash-matched store (`ode hash std/*.ode`); structurally identical `spec fn`/`const` blocks unify across imported modules:

| Module | BLAKE3-256 digest (`ode hash`) | Exports / helpers |
|---|---|---|
| `std/vec.ode` | `iezlfxtua3vrjr4qolftf352l5tib24uzusoykw5cwe4aqjgujqa` | `rotr32`, `rotl32`, `rotr32_x16`, `rotl32_x16`, `pack_u64x2`, `const_u32x4`, `rot_lanes`, `transpose_4x4` |
| `std/bytes.ode` | `feh6v66ebp3y36zbrcyshtulwhxci6tawnettunnblze7pz4x45q` | `load_u16_le`, `load_u16_be`, `store_u16_le`, `store_u16_be` |
| `std/int.ode` | `gap3ykvwrtmec7kso6mbalcgatkhox4lgx4j4jszzqkgl2bej7ia` | `mul_const`, `min_u64`, `max_u64`, `clamp_u64` (`spec fn min2`, `max2`, `clamp`) |
| `std/xxh64.ode` | `cglbp4jzo2nh57oz6xmauss2j7r42nc2zzmidijrxurjnmtnfzya` | `xxh64_mix_lane`, `xxh64_avalanche` (`*%`, `+%`, `calling { preserves_all }`) |

---

## 7. Static Advice (`ode advise`) and Budgets

`ode advise SRC --asm --target T --all-archs` (no Lean) prints registers/stack slots, lowered assembly, and pipeline estimates (`cyc/iter`, `cyc/B`, hazards); `--lanes` traces SIMD flow. `--max-bytes`, `--max-insns`, `--max-stack`, and `--max-cyc` exit `2` on `advise` or after `shown` on `check` without altering emitted bytes or `ode audit`. Once `shown`, keep hot state in caller-saved registers, avoid stack traffic, and interleave 2–4 chains.

---

## 8. Release Checklist

1. **Contract:** Check types, definedness and termination for each reachable `spec fn`. Confirm `requires` and refinements cover caller duties, `trace` types and `reveal` clauses admit only intended trace dependencies, and `ode spec-test` matches concrete vectors (`run`).
2. **Dual pack:** Run `ode pack SRC --c-abi --target T --verifier both --out OBJ` (`--store DIR` for `use`); confirm `VERDICT: shown`.
3. **Release audit:** Run `ode audit OBJ --verifier both --expect-contract EXPECTED_ID` (from reviewed spec/registry, never `OBJ`); confirm `AUDIT MODE: match independently expected contract`, `TARGET`, `ABI`, `OBLIGATIONS`, `TRACE POLICY`, `COVERAGE: 100% of .text`, and `VERDICT: shown` (linking relies on the linker/loader per §2; `--verifier verify2` runs Lean-free via the shared Python front end).
