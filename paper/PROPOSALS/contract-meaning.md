# Proposal: A Contract Means What Its Text Says

*Status: implemented beside this file. §2.3 changes the language: it refuses programs that compiled before.*

## 1. Motivation

Three programs turn the text of a contract into the statement that the verifiers check:
`lang/ode2_ocl.py` for the contract of a function, and `proof-core/ExecRead.lean` and
`proof-core/verify2-rs/src/exec_read.rs` for the contract of an executable. A mistake in any of them is
the worst kind of mistake Ode can make. The proof goes through, but about another statement than the
one Carol read.

Until this change, the width of a wrapping operation came from where its result was used, not from its
operands. With this contract, both verifiers said `shown` of a program that returns zero:

```
extern "C" fn go(x: u64, y: u64) -> u32
    ensures result == u32((x +% y) >> 40)
    stack(0)
{
    return 0
}
```

The front end read `x +% y` at 32 bits because of the `u32(...)` around it, and 32 bits shifted right by
40 are always zero. The text speaks of the sum of two `u64` values, which is often not.

Random contracts showed more mistakes of this kind. Of 3,000 small ones, 645 (21%) were translated into
another statement than their text:

- `u64(~x)` with `x: u32` complemented 64 bits;
- an element or the length of a definition's `[N]u32` or `[N]u64` value was read from its bytes:
  `f(x)[1]` was byte 1 of `f(x)`, and two words had the length 8;
- an `out a: [N]u16`, `[N]u32` or `[N]u64` promised by a list written out, a name or an `if` was read as
  bytes, which gave a right program a false counterexample.

The compiler made the matching mistake. It compiled `x +% y` on two `u32` values to a 64-bit `add` and
left bit 32 in the register, so `let s: u32 = x +% y` and then `return u64(s)` could return a 33-bit
number. With the contract `result == u64(x +% y)`, both that program and the right one were `shown`.

No published contract is affected. All 762 contract texts in the repository give the same statements as
before, and the 1,456 contract IDs of its functions on the two machines (649 different ones) are the
same. 453 of the contracts were also compared value by value on random inputs, and none differs. No
`.ode` file in the repository relied on the missing cut. One program inside a test did: in
`lang/test_ode2.py`, `(x *% 10) + d` with `x: u32` was promised as the exact product. It now says
`u64(x) *% 10`.

## 2. Design

### 2.1 What an expression means

These rules say what each operation of a specification means. A number is a natural number, and an
array is the list of its elements.

- `+`, `-` and `*` are exact, and `a - b` needs `a >= b`.
- `+%`, `-%`, `*%` and `~` work at the width of their operands, the wider one if they differ. A literal or
  a `nat` has no width of its own and takes the other operand's; where neither has one, it is 64 bits.
- `x << k` is `x * 2^k`, as exact as `*`. `x >>> k` rotates the 32 bits of a `u32`.
- `u8(e)`, `u16(e)`, `u32(e)` and `u64(e)` keep that many low bits of `e`.
- An array of wider elements given to a definition that takes an array of `u8` stands for its bytes, the
  low byte first. A promise about an array may give its elements or its bytes.
- An `if` or a `select` has the type of both its arms, the wider if they differ.
- A value that does not fit the type it was declared with has no meaning, and an array has fewer than
  2^63 elements.

`lang/meaning.py` states these rules as an evaluator of 262 lines. It shares only the parser with
`ode2_ocl.py`, and nothing with the verifiers' readers. No prover and no verifier uses it.

### 2.2 Types and forms in the three translations

Each translation now gives every value a type and a form. The type says what the value is. The form
says how a verifier holds it: a number, a 32-bit word or a 64-bit counter; an array as numbers, words,
counters or bytes. Whoever uses a value asks for the form it needs, and a change of form never changes
the value. The width of an operation comes only from the types of its operands.

A counter keeps only 64 bits, so it is used only where 64 bits are enough: under `lo`, `hi` and
`counter`, with numbers added, and for the parameters of definitions that do no more with them.
Elsewhere a sum is exact, as the text says.

The three translations follow the same rules and name their helper values in the same way, so their
output can be compared term by term.

### 2.3 The source says where a narrow wrap is cut

Registers hold 64 bits. A wrapping operation on narrower values now needs its cut in the source:

```
let s: u32 = u32(x +% y)
```

A store of that width or a mask such as `& 255` cuts as well. Where nothing cuts the result off, the
compiler refuses and says what to write:

```
`x +% y` on `u32` values leaves more than 32 bits in the register, and nothing here cuts them off;
write `u32(x +% y)`
```

The cut is one instruction that the source shows: `mov eax, eax` on x86-64 and `mov w0, w0` on AArch64
for `u32`.

## 3. Alternatives

1. **Take the width from where the value is used**, as before. That is the mistake.
2. **Let the compiler cut without being asked.** It would add an instruction that the source does not
   show, and there would be two ways to write one program.
3. **Use 32-bit instructions for `u32` values.** The tables would need new rows, and their size is
   capped. That decision belongs with a larger one: following word operations in general registers.
   (Done since: see [32-bit arithmetic](word-arithmetic.md). `u32` sums need no cut any more.)
4. **Let the verifiers read the contract of a function themselves**, as they read an executable's. Then
   nobody would rely on `ode2_ocl.py` for what a contract means. The typed readers are most of that
   work, which is left for another proposal.

## 4. Size

The table gives the lines of the files that grew most, before and after.

| File | Before | After |
|---|---:|---:|
| `lang/ode2_ocl.py` | 1,006 | 1,157 |
| `lang/ode2_type.py` | 1,676 | 1,874 |
| `proof-core/ExecRead.lean` | 728 | 1,109 |
| `proof-core/verify2-rs/src/exec_read.rs` | 1,195 | 1,571 |
| `lang/meaning.py` | | 262 |
| `lang/test_meaning.py` | | 454 |

`proof-core/Core.lean` is the same. The readers grew most, because the old ones kept no types.

## 5. Tests

`lang/test_meaning.py` holds all three translations against `lang/meaning.py`:

1. expressions worked out by hand;
2. 11,000 random contracts of functions, up to three operations deep;
3. 1,000 random contracts of executables, read by both verifiers (`odeverify --read`,
   `ode-verify2 --read`);
4. the contracts in the repository, value by value where their inputs are short enough;
5. 13 pairs of a right and a wrong program, each through both verifiers for both machines: the wrong
   one is not `shown` (several were before), and the right one is `shown`. One right program is not
   `shown` yet: neither verifier can take an element of an array that a definition writes out as a list
   (`two(x)[1]` with `two(x) = [x, x +% 1]`), and the test says so;
6. the compiler's rule and its message.

Before this was published, 33,000 random contracts of functions and 13,000 random executables for each
verifier gave no differences.

## Dual-Wirth Review

Four reviewers with no history read the draft ($0.87: `openai/gpt-6.2-sol` and
`anthropic/claude-sonnet-5.5`, each once with the recent changes and once without). All four accept the
rule of §2.1. What changed, and what is left for a decision:

1. **An `if` with one arm held as a word (2 of 4).** `u64(if c { lo(x) } else { y })` held both arms
   as words even where the `if` is 64 bits wide, which lost the high half of `y`. That was a mistake in
   the new code. All three translations now choose the word form only where the joined type allows it,
   and an array whose elements have another width than the joined type is first brought to numbers.
   The random tests now give `if` and `select` arms of different widths.
2. **The type of an `if` in the evaluator (1 of 4).** `meaning.py` gave an `if` the type of the arm it
   took. It now gives it the type of both arms, as the translations do.
3. **The cut in the source or in the compiler (2 of 4 each).** The two reviewers who saw the recent
   changes keep §2.3. The two who did not would let the compiler add the cut, one instruction, as it
   adds the comparison for `select`. That would be a new lowering of more than one instruction, which
   needs a decision of its own; §2.3 refuses only programs that would otherwise compile to wrong code.
4. **Let the verifiers read the contract of a function (4 of 4).** All four would make Alternative 4
   the next step, so that nobody relies on `ode2_ocl.py` for what a contract means. It is the next
   proposal.
5. **Bytes written out (3 of 4).** Three reviewers would drop the rule that an array of wider elements
   stands for its bytes, and ask for `le_bytes` or `bytes_of` wherever bytes are meant. That changes
   what such contracts mean, so it belongs to the next proposal. One case does not follow the rule
   today: a promise `o == [x, y]` with `x, y: u32` for an `out o: [8]u8` is refused, although its text
   gives eight bytes. A right program is refused; no wrong one is `shown`.
6. **The counter form (3 of 4).** Holding a number as two words is a choice made for the prover, and
   its rule is written three times. It stays for now, because published statements use it.
7. **Smaller points.** `meaning.py` now remembers the value of each definition for each list of
   arguments, so contracts with deep recursion are checked in seconds. It states that an array has
   fewer than 2^63 elements, which the translations assume. A shift by more than 64 bits has no value
   in the translations: a refusal, not a wrong statement. So is a named list of `counter(...)` values
   given where bytes are expected; the message says how to write it.
