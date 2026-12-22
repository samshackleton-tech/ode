# 32-bit arithmetic in general registers

*December 22, 2026. Built.*

For `x, y: u32`, the contract language has always said that `x +% y` is the sum modulo 2³². Both
processors have an instruction for exactly that. Ode's instruction tables did not, so a program had to
add 64-bit registers and then cut the result: `u32(x +% y)`, two instructions where one would do. A
sum of three took four. A program without the cut was refused.

Now `x +% y`, `x -% y` and `x *% y` on `u32` values are one instruction each:

```ode
extern "C" fn add3(x: u32, y: u32, z: u32) -> u32
    ensures result == x +% y +% z
    stack(0)
{
    return x +% y +% z
}
```

| Processor | Before, with the cuts | Now |
|---|---|---|
| x86-64 | `mov rax, rdi; add rax, rsi; mov eax, eax; add rax, rdx; mov eax, eax` | `mov rax, rdi; add eax, esi; add eax, edx` |
| AArch64 | `add x0, x0, x1; mov w0, w0; add x0, x0, x2; mov w0, w0` | `add w0, w0, w1; add w0, w0, w2` |

`u32(x +% y)` still means the same and adds no instruction. There are no such instructions for 8 and
16 bits, so there the source still says where the result is cut.

## What changed

- **Tables.** Five rows on each processor: a sum and a difference, each with a register or a number, and
  a product. A row says that the result is the low 32 bits of the 64-bit result, `D = low32(add64(D, S))`.
  The verifiers already had rules for both parts, so no rule of a step changed.
- **One place in both verifiers did change.** Code for `x +% k +% 5` now wraps twice, and the contract says one
  sum. Where a number is taken as a word of 32 bits, a remainder by 2^32 inside it is now written as the number
  it is the remainder of (`dropRems` in `Core.lean`, with its proof; `w_atom_k` in Rust). Before, that was done
  only for a remainder standing alone, and a program that used to be shown was refused.
- **Evidence for the rows.** Every row was run on processors against what the table says, from random
  states: 22,000 cases of the new x86-64 rows and two older ones on an AMD Zen processor, and 144,000 of
  all AArch64 rows that can be run this way on an Apple M6. None differed. The AArch64 rows are also
  proved in Lean to agree with an independent model of the architecture, Google DeepMind's
  `arm64-semantics`.
- **Compiler.** It takes the width of a wrap from the types of its operands.
- **Contracts.** A product of two `u32` variables is translated as the product modulo 2⁶⁴, cut to 32
  bits. That is the same number, and the form in which the verifiers know a product of two unknowns.
- **The decoder examples** in `examples/decode` were proved for a fixed list of instructions. That list
  now lies beside them. They refuse code that uses newer instructions.

## What is left

A `u32` in a general register is followed as a number through these operations. Through `^`, `&`, `|`
and rotations it is not yet followed as a word, which a hash function in general registers needs. Beside the
words of an array, `a[i] -% b[i]`, `a[i] *% 3` and `a[i] +% k +% k` for a number `k` are not followed either:
the sum of the code and the sum of the contract come to different terms.
