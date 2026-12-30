# Proposal: a number given to an exported function is a `u64`

## The broken step

A contract may say `contract (count: u32, ...)`. A C caller reads that and declares `uint32_t count`. Both verifiers take the whole 64-bit register to be below 2^32. The conventions for C (SysV AMD64, AAPCS64) leave the upper half of the register open. Clang, for x86-64 and for AArch64, compiles

```c
uint64_t call_f(uint64_t a) { return f((uint32_t)a); }
```

to a jump: the upper half of `a` arrives in the register. The caller has kept the contract as he read it, and the function gets a number that its proof excludes. With `uint64_t` in the declaration of `f` the compiler clears the upper half.

The report has a sentence that warns of this. A contract should not need one.

## The change

A number in the parameters of a `contract` is a `u64`, with a range or a condition where one is needed:

```text
contract (count: u64 in 0..4294967296, key: [32]u8, out o: [64]u8) { ... }
contract (s: []vartime u8, b: vartime u64 in 0..256) -> vartime bool { ... }
```

`u8`, `u16`, `u32` and `bool` are no longer types of a number that a caller gives. The type that is read is the type that C and Rust declare, `uint64_t` and `u64`, and the compiler of the caller then gives the whole register.

- **Results stay as they are.** The function fills the register: `retbelow` is shown of all 64 bits. A caller that declares `uint32_t`, `uint8_t` or `bool` reads the low bits of a number that has no others.
- **Arrays stay as they are.** Their elements lie in memory, each in its own bytes.
- **Definitions (`spec fn`) stay as they are.** Nobody calls them.
- **Functions inside a file stay as they are.** Ode's own calls give the whole register, and each caller is shown to do so.
- An `extern "C" fn` in Ode source has the same rule, since its text is the contract. Its code writes `u32(count)` where it needs the width.

Both verifiers' readers refuse a narrow number and name the parameter. The compiler and `accord id` also say what to write: `count: u64 in 0..4294967296`. The rule that a type says a bound (`x < 2^w` without a range) goes out of both readers. (They read public contracts only. The contract of a private function comes to them as registers and bounds, `below c 256`, which the compiler writes out from its type.)

## What it costs

- 7 of the 89 exported functions in `examples/` and `paper/examples/` have such a parameter: `b3_side64` (twice), `blake2s_compress`, `chacha20_block`, and `find`, `contains` and `choose` of the report. Each gets another ID.
- No instruction at the entry of a function. A caller's compiler clears the upper half where it has to. Of the 1,943 functions that the compiler makes of the examples for the two machines, 1,941 have the instructions that they had, and the other two (`chacha20_block`, once for each machine) as many as before. For that, `u32(x)` of a number whose type already says that it is below 2^32 became no instruction, as `u64(x)` is none.
- A sum of two such numbers wraps at 64 bits. Where 32 are meant, the contract says `u32(x) +% u32(y)`, which is what it computes.

## What was weighed against it

**The low half is the argument.** `x: u32` could mean the low 32 bits of the register, and the function clears the rest: any declaration in C works. This is what the conventions say. It costs an instruction for each such argument. A condition such as `x + y <= a.len` would be about parts of registers. And the upper half may hold what the caller keeps out of the trace, so a function whose trace may depend on `x` must be shown not to let it depend on the rest of the register: a second kind of argument, half shown and half not.

**A generated header.** A tool could write `uint64_t` for the caller. Who reads the contract and writes the declaration himself still falls.

**The sentence in the report.** It helps those who read it.

## What must hold

- Every example is shown again, by both verifiers, on both machines. Each contract without a narrow number keeps its ID.
- Both readers refuse each of `u8`, `u16`, `u32`, `bool`, with a range, a condition or `vartime`, and accept the `u64` in their place.
- `accord id` says what to write.
- The sentence about `uint64_t` leaves the report; the row about arguments says only that a number is a `u64`.

## Dual-Wirth Review

Two models reviewed this twice each, once with the rules of the repository and once with a fresh mind. All four accept the rule. What they found, and what came of it:

- **"The rule cannot leave the readers, since private functions keep narrow parameters"** (all four). It can: the readers never see the contract of a private function as text. `fn step(x: vartime u8, ...)` is in the proof as `arg x number`, `below x 256`, and each call is shown to keep it. The proposal says so now.
- **"The refusal must not be in the reader of types"** (all four): arrays, results and conditions share it. It is in the reader of parameters, and in Lean in `Param.ok`.
- **"The count of functions"**: it was wrong (9 of 98); it is 7 of 89.
- **"No instruction" says too much** (two): it now speaks of the entry of a function only.
- **"One more way: narrow types in source, `u64` in the canonical text"** (weighed by three, taken by none): the source of an export is its contract, so the reader would still be misled.
- **"No narrow number anywhere, private functions too"** (weighed by two, taken by none): inside a file the bound is shown at each call, so a narrow type says something true there.
- **A result**: it stays as it is, since the function fills the register. A caller declares it `uint64_t`, like every number.
