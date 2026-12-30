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

Both verifiers' readers refuse a narrow number with one sentence: `a number is given as a u64: count: u64 in 0..4294967296`. The rule that a type says a bound (`x < 2^w` without a range) goes out of both readers.

## What it costs

- 9 of the 98 exported functions in `examples/` and `paper/examples/` have such a parameter, among them `find`, `contains` and `choose` of the report. Each gets a range, and another ID.
- No instruction: the callers' compilers clear a register that they load anyway.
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
