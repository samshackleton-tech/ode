# Ode Quickstart

*Language Report: [`paper/ODE.pdf`](../paper/ODE.pdf); printable edition: [`paper/quickstart.pdf`](../paper/quickstart.pdf); auditor guide: [`docs/ACCORD-FOR-AUDITORS.md`](ACCORD-FOR-AUDITORS.md).*

Write the mathematical answer (`spec fn`) beside the implementation (`fn`) in one `.ode` file. A loop invariant explains why the code works. The recipient checks the proof, and does not rely on the prover that found it.

---

## 1. A First Program: `all_zero`

`all_zero` tests whether every byte of a slice `a: []vartime u8` is zero: on `[0, 0]` it returns `true` (`1`); on `[0, 7]`, `false` (`0`); on `[]`, `true`. One file, `paper/examples/all_zero_hl.ode`, holds the specification (`spec fn`), the contract (`extern "C" fn`) and one body. It compiles to 13 instructions on each target: 48 bytes for `x86_64` and 52 for `arm64`. Two verifiers, one in Lean and one in Rust, accept the proof for each:

```ode
spec fn zero_from(a: []u8, at: nat) -> bool
    decreases a.len - at
{
    if at >= a.len { true }
    else if a[at] != 0 { false }
    else { zero_from(a, at + 1) }
}

spec fn zeros(a: []u8) -> bool { zero_from(a, 0) }

extern "C" fn all_zero(a: []vartime u8) -> vartime bool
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

**What `ode` asks of the contract itself.** Each `spec fn` gets and gives values of the types it declares, and it ends: where `zero_from` calls itself, `a.len - at` is above zero, and it is smaller in the call. If `ode` does not see that, it says where, and you add the bound that is missing: a wider type, `u8(e)`, or one more comparison.

- `=` binds immutable definitions (`const`, `type`, `let`, `use`), `:=` mutates (`var`, assignment, stores), and `==` tests equality everywhere including `ensures` and `invariant`.
- `a: []vartime u8` passes a read-only byte slice (`a`, `a.len`) and marks its bytes `vartime` to permit early exit (§4). Without `out` or `mut`, a function that writes through its argument is refused.
- `ensures result == zeros(a)` fixes the return value; `stack(0)` caps stack use below the return slot. (`extern "C" fn` exports declare explicit `stack(...)` and `needs(...)`; private `fn` helpers may omit them for compiler inference.)
- With identical canonical contracts (`stack(0)`, no `needs`), x86-64 and AArch64 share one 52-char contract ID, `chubsm3wrbbzmwij4gafzmqowxygmnl6kr3qzke7s7ss4iadlfda`. So does `paper/examples/all_zero.ode`, which meets the same contract with other instructions.

---

## 2. Checking, Packing, and Dual Auditing

The author checks a function and packs the proof with the code. The recipient audits that object. Run these commands from the repository root. `--target` selects `x86_64` or `arm64`; `--arch NAME` or `--all-archs` selects pipeline models for advice.

`check` covers every body by default. `ode check SRC --fn NAME --verifier both` checks any selected `extern "C" fn` (under C ABI) or private `fn` helper (under its private Ode ABI) together with its dependencies. `advise` and `refute` accept the same selection. Here and below, `ode` stands for `./ode`; `./ode` runs that.

```sh
# Development: type-check, compile, prove, and verify one target
./ode check paper/examples/all_zero_hl.ode --target arm64

# Optional: inspect registers, instructions and static estimates without Lean
./ode advise --asm paper/examples/all_zero_hl.ode --target arm64 --all-archs

# Release: write an object that carries its contract and its proof
# pack defaults to the last fn. --verifier both runs Lean + Rust.
./ode pack paper/examples/all_zero_hl.ode --target arm64 \
  --verifier both --out /tmp/all_zero.o

# Match the ID you chose before receiving the object.
./accord verify /tmp/all_zero.o --verifier both \
  --contract chubsm3wrbbzmwij4gafzmqowxygmnl6kr3qzke7s7ss4iadlfda
```

This is its report:

```text
BINARY:   /tmp/all_zero.o
  TARGET:            arm64
  ABI:               AAPCS64 (arm64 C ABI)
  BLAKE3(binary):    6xijan2w3cfx46weej3v43y2ue5nrm3vaip3oqrvsalhtbb2xjgq
  BLAKE3(contract):  chubsm3wrbbzmwij4gafzmqowxygmnl6kr3qzke7s7ss4iadlfda
  SYMBOL:            accord_chubsm3wrbbzmwij4gafzmqowxygmnl6kr3qzke7s7ss4iadlfda
  OBLIGATIONS:       requires=0, needs=none, stack=0
  RESULT TYPE:       vartime bool
  TRACE POLICY:      a0, a0.len
  CODE:              1 function, 52 B
  PROOF:             746 B in .accord.proof
  VERIFIERS:         lean (shown), rust (shown)
  VERDICT:           shown
```

The audit takes the proof that is in the object, and no other. `--contract ID` is required: it names the contract you chose, and an object with any other is refused (`--show-contract` also prints the verified contract; add `--glossary` for local display names). To read an object's embedded contract ID and metadata without running any verifier, run `accord inspect FILE [--show-contract]`.

`--verifier both` is the default across all verification commands. Rust alone (`--verifier rust`) needs no Lean installation. The Lean soundness proof covers the Lean verifier, not Rust.

**Inspect a deduction.** Run `accord verify /tmp/all_zero.o --contract chubsm3wrbbzmwij4gafzmqowxygmnl6kr3qzke7s7ss4iadlfda --line 16` to see why adding the address and index gives a nonnegative sum (line 16 here; use your listing). Add `--show-search` to `pack` for discovery attempts.

### What the verdict covers

`accord verify` asks a verifier: `accord-verify-lean ID FILE`. You can ask it yourself. It reads the contract, the instructions and the proof in the file. `shown` means that the instructions meet that contract under the instruction-table semantics, and that the file holds nothing else that a linker acts on. If you gave an ID, the contract has this ID. A theorem in Lean says all this of `accord-verify-lean`, starting from the bytes of the file. What is left to you:

1. **The contract.** Name one that you have read, with `--contract ID`. Check that it says all that you want.
2. **The machine.** Check `TARGET` and `ABI`. You rely on the processor to do what the instruction tables inside the verifier say.

The verdict stops at `.o`. Linking relies on the linker and loader for placement, direct in-range relocations, entry resolution and W^X. The proof does not cover contract omissions, post-link changes or microarchitectural channels.

For C/Rust callers, pass aggregates by pointer (`const uint8_t *`/`uint8_t *`, `*const u8`/`*mut u8`; `out`/`mut` are writable pointers); `[]T` adds a trailing `uint64_t` length. A number that an `extern "C" fn` takes is a `u64`, with a range if it needs one (`count: u64 in 0..4294967296`), so declare it `uint64_t`/`u64`, and a returned number or truth value too. Use `void`/`()` for no result. So the declaration of `all_zero` in C is `extern uint64_t SYMBOL(const uint8_t *a, uint64_t len);`, with the symbol that the audit prints: the result is 0 or 1, and not a C `bool`.

### Verdicts and exit statuses

Read the verdict separately from the exit status.

| Outcome | Tool(s) & exit | Meaning | Next action |
|---|---|---|---|
| **`shown`** | `accord verify`, `pack` (`0`); `check` (`0`, or `2` if budget exceeded) | Every selected verifier accepted the file: the code meets the contract under the table semantics. | For delivery, pack the entry and audit the object against your chosen ID. |
| **`conditional`** | `check`, `pack`, `accord verify --requires` (`0`) | As `shown`, if each function that is called and not there keeps the contract listed for it. | Not a release. Join the objects with `accord link`, and audit the result. |
| **`refused with a proof`** | `check`, `pack`, `refute` (`1`) | On an admissible input, execution under the instruction tables contradicts the contract. | Inspect the input and the violated clause. |
| **`no proof found`** | `check`, `pack` (`1`) | The prover stopped. The code may be correct. | At a search limit read the counters; the question shown is one of many. For large expansions try a loop with an invariant. Otherwise inspect the named obligation. |
| Rejected evidence | `accord verify`, verifiers (`1`) | It does not search. | Check the contract ID, binary and embedded proof. |
| **Budget or source error** | `check`, `advise`, `compare`, parser (`2`) | Syntax, type, register, command or `--max-*` error. | Check the diagnostic. Changing `stack` changes the contract ID. |
| **`run`** | `accord eval` (`0`), `refute` (`0` without mismatch) | A test, not a proof. Zero cases give no result. | Use `ode pack` and `accord verify` for delivery. |

---

## 3. Structured Language, Types, and Memory Model

Statements run in source order. You decide what goes on the stack. `ode advise SRC --asm` shows registers and stack slots. The table pairs each example with its obligations.

| Construct | Example | Effect and proof obligations |
|---|---|---|
| Bindings & blocks | `const K: u64 = e`, `let x = e`, `var i: u64 := 0`, `var w: u32 := 0`, `{ ... }` | Declare typed `const` at file scope. A local `let x` can use an outer `x`. Assign to `var`. Blocks release registers. |
| Refinements & parameter modes | `u64 in lo..hi`, `a: []T`, `a: [N]T`, `out dst: [N]T`, `mut a: []T`, `mut x: T`, `r: Rec`, `old(x)` | `hi` is **exclusive** (`..=` inclusive). `u64 in 1..9` bounds a parameter or result to 1..8 (constant result/field bounds). Unmarked aggregates are read-only; `out` writes disjoint memory; `mut` reads/writes; `Rec` reads (1 register). |
| Stack frames | `frame(x86_64) var x: u64`<br>`var tmp: [64]u8 align(16)` | `frame(arch)` selects stack storage for that target only, on locals or parameters. Frame buffers support alignment of 1, 2, 4, 8 or 16 bytes. For more, use a parameter and `requires aligned(p, 64)`. |
| Exact & wrapping arithmetic | Exact: `+`, `-`, `a * K` (`K` const); wrapping: `+%`, `-%`, `*%`, `~` | Exact ops prove no overflow/underflow. A wrap works at its operands' width: for `x, y: u32`, `x +% y` is `(x + y) mod 2^32` and one 32-bit instruction. For `u8` and `u16`, cut the result: `u8(x +% y)`, a store or a mask. |
| Bitwise & shifts | `a & b`, `a \| b`, `a ^ b`, `a << k`, `a >> k`, `a >>> k` | In code and in specs. `<<` and `>>` take a constant from 0 to 63. `>>>` rotates a `u32` or `u64` right by a constant from 0 to its width (0 and the full width are the identity). To rotate left by `k`, write `>>> (32 - k)` for `u32` or `>>> (64 - k)` for `u64`. |
| Branchless select | `select(cmp, t, f)` | Lowers to `cmp` + `cmov*`/`csel` (one comparison; **eager:** both arms must be safe to evaluate and do not hide addresses/trip counts). |
| Constant dispatch | `case x { 0 => { ... } 1, 2 => { ... } else { ... } }` | Distinct constant labels + final `else { ... }` on an integer local/param; expands in order to `if`/`\|\|` (no jump table). |
| Scalar & strided memory | `a[i]`, `a.u16(o)`, `a.u32(o)`, `a.u64(o)`, `dst[i] := v`, `dst.u16(o) := v`, `dst.u32(o) := v`, `dst.u64(o) := v` | Each is one load or store of its width, lowest byte first; `o` counts bytes. A `[]T` has any number of elements, `a.len`, in each mode. For an `a: []u8` that is read, a call may pass a `[N]u8`. |
| What stays known | `clear(b)`<br>`b[0] := 0x80`<br>`b.u64(56) := n` | A byte holds what was written there last. A store of any width changes its own bytes, and what is known of the others stays, also past a loop or a `join` that writes elsewhere. After a store at `i`, a read at `j` needs to know which of the two comes first, or that they are one. |
| Contracts, prefetch, streams | `requires ...`, `ensures ...`, `aligned(x, A)`, `disjoint(a, b, G)`, `same_or_disjoint(a, b)`, `may_overlap(a, b)`, `prefetch_*`, `stream_*` | `requires`: linear comparisons on scalar params, `.len`, `const`s, or constant bounds `p.f < CONST` on fixed `record`. Non-void `fn` uses `result == E` (`-> T`); outputs use `dst == E`, every `dst.f == E`, or the parts of an array in order (`dst[0..8] == E, dst[8..16] == F`, or `a[0..n] == E, a[n..a.len] == old(a)[n..a.len]`). Beside these, promise anything that is true or not, of what is given, of `result`, and of what is left at a constant place of an output: `result <= h[3]`, `dst[0] <= x`, `m[1] <= old(m)[1]`, `result == x \|\| result == h[3]`. What is written overlaps nothing else, unless the contract says so of a `mut a` and a `b` that is only read: `same_or_disjoint(a, b)` allows one array for both, `may_overlap(a, b)` any overlap. Then `b` in `ensures` is what it held at entry, and a loop that reads `b[i]` says that `a[i..a.len]` is still `old(a)[i..a.len]`. To choose a direction, compare `a.start < b.start`. Keep `<= 6` ABI args on C-ABI `x86_64` (`[]T` takes 2). |
| Runtime loops | `for i in lo..hi [step k] invariant ...`, `while cond invariant ... decreases E` | `for` proves `lo <= hi` and auto-tracks `lo <= i <= hi` and `decreases hi - i`. A number that a loop changes keeps the range of its type (`var s: u32`, `var n: u64 in 1..9`): write no invariant for that. What a loop has written of an array, an output or a local one, is said of a range of it: `a[0..i] == f(...)[0..i]` or `a[0..i] == [expr for j in 0..i]`. A loop that comes from the end says `a[i..N] == f(...)[i..N]`. Where a loop reads what it will change, say what it has left as it was: `a[i..a.len] == old(a)[i..a.len]`. |
| Compile-time replication | `unroll i in lo..hi { ... }`, `inline fn` | Expands before lowering. |
| Acyclic branch merge | `join invariant fact1, fact2` | Every path must establish both facts. Retained writes, ranges and bindings must agree across paths and refer only to values in their shared scope. |
| Calls & tail calls | `let r = helper(a, b)`<br>`dst[i] := r` | Bind a call before storing its result. Private calls derive `preserves`; `calling { preserves_all }` preserves every general register except the result. A helper can fill `out` and return a scalar. `return helper(...)` tail-jumps when frame and ABI match. |

**Loops that fill an array:** `ensures dst == le_bytes(8, [base + k for k in 0..4])` describes four words. After `i` words, use `invariant dst[0..i*8] == le_bytes(8, [base + j for j in 0..i])`. A loop that copies says `dst[0..i] == src[0..i]`. The same can be said of a local array, and what a loop has put into it can be read after the loop: `t[0..i] == [expr for j in 0..i]` makes `t[k]` the value of `expr` at `k`. Describe an array by inputs and scalars. Give a local array `vartime` elements if what is in it may show in the trace. A contracted helper can fill a local array too.

**Arrays and records changed in place:** `mut b: [8]u8` may be read and written. In its contract and in the invariants of its loops `old(b)` is what `b` held at entry, and `ensures b == ...` says what all of it becomes: `[u8(old(b)[j] +% 1) for j in 0..8]`, `f(old(b), k)` with a `spec fn f`, or `old(b) with [i: 3]`, where byte `i` becomes 3 and the others stay. In a loop, say which part is done and which is as it was: `invariant b[0..i] == [u8(old(b)[j] +% 1) for j in 0..i], b[i..8] == old(b)[i..8]`. For a `mut` record, say what every field becomes, even one that stays: `ensures p.n == 0, p.m == old(p).m`. A range in the type of a field, as in `n: u64 in 0..65`, may be relied on at entry and must hold again at the return. Where a loop takes the same step again and again, as the rounds of a cipher are, a definition that uses itself says what `n` steps give: `spec fn steps(b: [4]u32, n: nat) -> [4]u32 decreases n { if n == 0 { b } else { one(steps(b, n - 1)) } }`, and the loop is `for i in 0..10 invariant b == steps(old(b), i) { step(b) }`, with `ensures b == one(old(b))` for `step`. In the body, `step(b)` hands `b` on to a function that changes it (`mut`), and `fill(out b)` to one that fills all of it and does not read it (`out`).

---

## 4. Multi-File Namespaces (`use`) and Trace Policies

The **trace** is the sequence of executed instruction addresses and accessed memory addresses (including prefetches). For any linked program `p` and contract accepted by `verdictAll` (`shown`), and two valid entry states agreeing on `rip`, initial `trace`, `rsp`/`sp`, return address (`[rsp..rsp+8)`/`x30`), pointers, lengths, and every `vartime`-typed input or `reveal` expression, `verify_all_trace` proves both plain terminating runs emit identical traces. (Speculation, power draw, and variable latency lie outside this model.)

- **Default is trace-equal:** Omitting `vartime` keeps every scalar parameter and buffer byte out of the trace (it may still depend on where the arguments lie and on the lengths of slices).
- **Explicit disclosures:** Mark an argument `vartime` (`a: []vartime u8`, `c: vartime u8`) or add `reveal pred(want, tag)`. A local `vartime` never widens the entry contract.

Every `.ode` file is a closed local namespace. Use `ode hash file.ode` to obtain the 52-character BLAKE3 digest of the source. Write `use alias = "DIGEST"` and refer to a definition as `alias.name`. Ode looks for a file with that digest in the folder of the source and in the stores: `std/`, and any that you name with `--store DIR`. A path in its place is refused, since then whoever can change the folder could change what the source says. After you edit a module, the message for its old digest gives you the new one. A module digest identifies source, not a contract or an object.

To call a function that is not written yet, declare it by the ID of its contract, which `accord id` prints: `extern "C" fn answer = "em5gufx4…"`. The text, a file `FILE.acc`, has to be in the same folders. `answer` is your own name for it, and `answer(x)` is a call like any other. `ode pack` then reports `conditional` and lists the contract, and `accord link bob.o answer.o --out both.o` later makes one object of the two.

Both verifiers accept this equal-trace example importing `std/xxh64.ode` (`cglbp4jzo2nh57oz6xmauss2j7r42nc2zzmidijrxurjnmtnfzya`). Neither `seed` nor `lane` is marked `vartime`, so `shown` proves the instruction stream and memory addresses are independent of both inputs:

```ode
use xxh = "cglbp4jzo2nh57oz6xmauss2j7r42nc2zzmidijrxurjnmtnfzya"  // std/xxh64.ode

record MixState { acc: u64, }

extern "C" fn xxh_pack(out dst: [8]u8, seed: u64, lane: u64) -> u64
    ensures result == xxh.xxh64_avalanche_spec(xxh.xxh64_step(seed, lane)),
            dst == [u8((seed +% i) & 255) for i in 0..8]
    stack(192)
{
    frame(x86_64) var st: MixState
    let m = xxh.xxh64_mix_lane(seed, lane)
    st.acc := xxh.xxh64_avalanche(m)
    for i in 0..8
        invariant dst[0..i] == [u8((seed +% j) & 255) for j in 0..i]
    {
        dst[i] := u8(seed +% i)
    }
    return st.acc
}
```

For a slice-length-only trace policy (bytes kept out of the trace while the loop runs to `a.len`), pass `a: []u8` without `vartime` and avoid data-dependent branches:

```ode
spec fn count_from(a: []u8, b: []u8, i: nat, acc: nat) -> nat
    decreases a.len - i
{
    if i >= a.len { acc }
    else { count_from(a, b, i + 1, acc + (((a[i] + 256 - b[i]) % 256) + 255) / 256) }
}

spec fn count_diff(a: []u8, b: []u8) -> nat { count_from(a, b, 0, 0) }

extern "C" fn ct_count_diff(a: []u8, b: []u8) -> u64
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

spec fn sum_from(a: []u8, i: nat, acc: nat) -> nat
    decreases a.len - i
{
    if i >= a.len { acc }
    else if weight(a[i]) == 255 { acc }
    else { sum_from(a, i + 1, acc + weight(a[i])) }
}

spec fn weighted(a: []u8) -> nat { sum_from(a, 0, 0) }

fn weight_of(c: vartime u8) -> vartime u8
    ensures result == weight(c)
{
    if c < 100 { return c }
    return 255
}

extern "C" fn weighted_sum(a: []vartime u8) -> vartime u64
    requires a.len <= 1000
    ensures result == weighted(a)
    stack(16)
{
    var acc: u64 := 0
    for i in 0..a.len
        invariant acc <= 255 * i, weighted(a) == sum_from(a, i, acc)
    {
        let w: vartime u8 = weight_of(a[i])
        if w == 255 { return acc }
        acc := acc + w
    }
    return acc
}
```

Expand `sum_from` **once at the current state**. By the helper contract, `w == weight(a[i])`. If `w == 255`, the result is `acc`. Otherwise finish from `i + 1, acc + w`: precisely the next loop state. Since `w <= 255`, the sum is at most `255 * (i + 1)`. The bound and the result equality do different jobs.

**Calls and direct self-recursion:** Between private Ode helpers (in any source order, same file or `use`-imported), the compiler derives exact `preserves` sets automatically (`calling { preserves_all }` preserves all non-return GPRs) and verifies bottom-up; `extern "C" fn` exports System V AMD64 / AAPCS64. A directly self-recursive `fn` declares `decreases d` (`d` must be `vartime`) and a linear (`C + D * d`) or logarithmic (`C + D * bits(d / K)`) stack bound; `return rec_all_zero(...)` lowers to recursive `call`/`bl` + `ret` (never a tail jump):

```ode
spec fn zero_prefix(a: []u8, d: nat) -> bool
    decreases d
{
    if d == 0 { true }
    else if a[d - 1] != 0 { false }
    else { zero_prefix(a, d - 1) }
}

extern "C" fn rec_all_zero(a: []vartime u8, d: vartime u64) -> vartime bool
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

Use one body for portable code. For different instructions, put `for x86_64 needs(avx) { ... }` and `for arm64 { ... }` inside it. For assembly, write `asm` before the opening brace.

`let v = inp.u32x4(0)` keeps the load width. Both targets support `u32x4`. The table pairs vector operations with instructions.

| Operation | Example | Instructions (x86-64 / Arm) |
|---|---|---|
| Load / store | `inp.u32x4(off)`, `dst.u32x4(off) := v` (also `.u32x16`) | `vmovdqu` (128 bits) or `vmovdqu32` (512 bits); `ldr qN` or `str qN`. Offsets count bytes. |
| Scalar / broadcast | `u64_to_vec(x)`, `broadcast_u32x16(w)` (`x86_64`) | `vmovq`/`fmov dN, r`; `vpbroadcastd` |
| Indexed add (`u32x16`) | `vpaddd(a, inp.u32x16(i + k))` | One `vpaddd` adds from memory. `a` and `i` occupy registers; `k` is a constant byte offset. |
| Lane arithmetic | Both widths: `+%`, `^`, `vprord(a,k)` (`avx512`). Four lanes only: `&`, `\|`, `>>`, `<<`, `rev32_16(a)` (`arm64`) | `vpaddd`/`vpxor`/`vpxord`/`vprord`/`vpand`/`vpor`/`vpsrld`/`vpslld`; `add`/`eor`/`and`/`orr`/`ushr`/`shl`/`rev32` |
| Shuffles & align | `ext4`, `ext8`, `ext12`, `unpacklo32`, `unpackhi32`, `unpacklo64`, `unpackhi64`, `uzp1_32`, `uzp2_32`; `x86_64`: `shuf32`, `shufps`, `blend32`, `shufi32x4` | `vpalignr`, `vpunpck*`, `vpshufd`, `vshufps`, `vpblendd`, `vshufi32x4`; `ext.16b`, `zip1`, `zip2`, `uzp1`, `uzp2` |
| Byte shuffle (x86-64) | `pshufb(data, selectors)` | One `vpshufb` on `u32x4`. The proof follows constant selectors rotating each word by the same byte count. |
| SHA-256 (`arm64`) | `x := sha256h(x, y, wk)`, `sha256h2`, `sha256su0`, `sha256su1` (`needs(sha2)` auto-added) | One instruction each (`x` must be the first argument; copy `abcd` before `sha256h` for `sha256h2`) |

`u32x4` uses `v0..7, v16..29` on Arm or `xmm1..14` on x86-64. With `needs(avx512)`, `u32x16` can use all 32 `zmm` registers. A temporary needs a free register only at its own statement. Each `xmm` overlaps the corresponding `zmm`. Ode emits `vzeroupper` on exit from code that uses `zmm`. The x86-64 SHA instructions use `asm` and `needs(sha)`.

### `inline fn` Templates and the `std/` Library

A callable `fn` requires `ensures`. A template (`inline fn`) can take constants (`comptime`) and callbacks (`f: inline fn(x: u64) -> u64`). Pass a named function or an inline lambda. Call a void template as a statement. Here a template returns a vector:

```ode
use vec = "josbuj3ycbq375ahvlrk2xriujgsphdy2bxicdk35dupip6wldla"  // std/vec.ode

inline fn mix_step(a: u32x4, b: u32x4, c: u32x4, comptime r: u64) -> u32x4 {
    let t = a +% b
    return vec.rotr32(b ^ t, r) +% c
}
```

The default store contains these ordinary modules. Each digest identifies a file, not a contract. To share a definition, import the same module.

| Module | BLAKE3-256 digest (`ode hash`) | Exports / helpers |
|---|---|---|
| `std/vec.ode` | `josbuj3ycbq375ahvlrk2xriujgsphdy2bxicdk35dupip6wldla` | `rotr32`, `rotl32`, `rotr32_x16`, `rotl32_x16`, `pack_u64x2`, `const_u32x4`, `rot_lanes`, `transpose_4x4` |
| `std/bytes.ode` | `2hu6sohlge22h54jx3mwvyuigzrh6olkpxdvp4robckutmo54mja` | `load_u16_be`, `store_u16_be` |
| `std/int.ode` | `gap3ykvwrtmec7kso6mbalcgatkhox4lgx4j4jszzqkgl2bej7ia` | `mul_const`, `min_u64`, `max_u64`, `clamp_u64` (`spec fn min2`, `max2`, `clamp`) |
| `std/xxh64.ode` | `cglbp4jzo2nh57oz6xmauss2j7r42nc2zzmidijrxurjnmtnfzya` | `xxh64_mix_lane`, `xxh64_avalanche` (`*%`, `+%`, `calling { preserves_all }`) |

---

## 7. Optional performance advice

Which variant should you measure? `ode advise SRC --asm --target T --all-archs` shows registers, instructions and static estimates. `--lanes` traces SIMD words. Use [`--arch NAME --trace`](../advice/README.md) to simulate one call including helpers. `ode compare A B` compares sources. Exceeding `--max-bytes`, `--max-frame-bytes` or `--max-loop-cycles` gives exit `2` for `advise`, `check` or `compare`. Estimates affect neither the code nor `accord verify`.

---

## 8. Release Checklist

1. **Contract:** Read each `spec fn` that it uses: does it say what you want? (`ode` has checked its types, and that it ends.) Confirm `requires` and refinements cover caller duties, `vartime` types and `reveal` clauses admit only intended trace dependencies, and `accord eval` matches concrete vectors (`run`).
2. **Dual pack:** Run `ode pack SRC --target T --verifier both --out OBJ` (`--store DIR` for `use`); confirm `VERDICT: shown`.
3. **Release audit:** Run `accord verify OBJ --verifier both --contract EXPECTED_ID` (from reviewed spec/registry, never `OBJ`); confirm `TARGET`, `ABI` and `VERDICT: shown`. What the caller owes and what the trace may show is in the contract with that ID, which you have read; the lines `OBLIGATIONS` and `TRACE POLICY` repeat a part of it. (Linking relies on the linker and loader, §2. `--verifier rust` needs no Lean.)
