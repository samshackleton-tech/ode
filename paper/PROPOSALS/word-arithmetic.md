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

## Words through general registers

*Built later the same day.*

The first version followed a `u32` in a general register as a number. That is enough for sums. It is not
enough for `^`, `&`, `|` and shifts beside the words of an array, which every hash function mixes with
them. We wrote down what a newcomer would try, 50 expressions, as contract and as code. Of the 27 on
an array of words only plain sums such as `a[i] +% b[i]` were shown. One gap was worse than that: a function that
returns `a[0]` of an `a: [2]u32` could not be proved at all, though the same function on `u8`, `u16` and
`u64` could.

Now all 50 are shown, the 27 also for a returned element of an array, on both processors and by both verifiers. `lang/test_words.py` has them, each
beside a contract that differs in one place and must not be shown.

```ode
extern "C" fn mix(out d: [2]u32, a: [2]u32, b: [2]u32, k: u32)
    ensures d == [((a[i] +% b[i]) ^ k) >>> 16 for i in 0..2]
    stack(0)
{
    unroll i in 0..2 { d[i] := ((a[i] +% b[i]) ^ k) >>> 16 }
}
```

- **A turn in code.** `x >>> k` of a `u32` is one instruction, `ror`, by a new row in each table. The Arm
  row is proved to agree with the model of the architecture; both rows were run on processors. For the
  effect there is a new primitive, `ror32`: the low half of a register, turned.
- **What the verifiers note.** They already recorded that an unknown is `x ^ y`, `x & y`, `x | y`, a
  quotient or a remainder. Where the contract promises words, they now also give such an unknown the term of
  its word, as they do for vector registers (`noteWord` in `Core.lean`, proved in `SoundNote.lean`;
  `note_word` in Rust). What a register is known to hold does not change.
- **One form for a sum.** Two sums that are equal could have different terms, depending on where their
  plain numbers were added. Now the plain numbers of a sum are one row. `a[i] +% k +% k` was refused for
  this reason.
- **The words of a contract** are terms and a row, so a number of the contract needs no term in the code.
  `-%`, `*%`, `|` and `u32(x << k)` are worked out on words as well.
- **Three obligations left the verifiers.** The rules for `^`, `&` and `*%` asked that each operand is not
  below zero. A register never is, and the proofs did not use it.
- **Arrays.** Where a contract writes no array, a `[N]u32` is held as its bytes, as an array of any other
  width is. That is what makes `a[0]` provable.

## What is left

- Shifts and turns by a number that is not constant.
- In a contract with both an array of words and a returned number, the returned number cannot speak of
  the array.
- `if` as a value in code. The language has `select` for it.
