# Proposal: an array of any length that may change

Status: accepted. Stages 0 to 2 (Section 7) are built, with both verifiers and the theorems. Sections 1 to 6 are the proposal as it was decided: "today" in them is the day before.

## 1. Motivation

This is `memset`, as a function in Ode. It cannot be written today.

```ode
extern "C" fn fill(out a: []u8, b: u64)
    ensures a == [u8(b) for i in 0..a.len]
    stack(0)
{
    for i in 0..a.len
        invariant a[0..i] == [u8(b) for j in 0..i]
    {
        a[i] := b
    }
}
```

An array parameter says three things: how long it is, what its elements are, and whether the function reads it, changes it (`mut`) or fills it (`out`). The table says which combinations Ode has today.

| | read | `mut` | `out` |
|---|---|---|---|
| `[8]u8`, `[8]u16`, `[8]u32`, `[8]u64` | yes | yes | yes |
| `[]u8` | yes | no | no |
| `[]u16`, `[]u32`, `[]u64` | no | no | no |

The gaps are where ordinary programs are. Three language models were asked for Accord contracts of procedures that people ordinarily write: search, compare, copy, sort, encode, and so on. They wrote 109. Each row counts contracts, and a contract can be in several rows.

| | contracts |
|---|---|
| all | 109 |
| take an array of any length | 76 |
| change an array of any length | 30 |
| take an array of any length whose elements are wider than a byte | 14 |
| one of the last two, or both | 41 |

So 41 of the 109 ask for a parameter that Ode does not have. No other gap in Ode is as large. Accord can say all of these already. What is missing is in Ode and in its verifiers.

## 2. Design

**An array parameter can have any length, any element and any mode.** The first table then has "yes" in each place. There is no new notation, and there is one exception less to learn.

**`[]T` is an address and a number of elements,** as C has it: `uint32_t *a, size_t n`. It takes two registers. In a contract `a.len` is the number of elements. A `[]u32` has `4 * a.len` bytes, which is a whole number and does not wrap around, and it begins at a multiple of 4, as a `[8]u32` does. The caller sees to it that the address and the number of bytes together are at most 2^64, and that an array that is written shares no byte with another. An array of no elements has such an address too. How long an array is may show in the trace, and whether its elements may is said as it is now, `[]vartime u32`. All of this is so today for the arrays that Ode has.

**A promise speaks of the elements from one number to another,** and these numbers can be given too.

```ode
    ensures a == [u8(b) for i in 0..a.len]                       // all of it
    ensures dst[0..n] == src[0..n], dst[n..dst.len] == old(dst)[n..dst.len]
```

**The promises about an array make up all of it, or the contract says what it leaves open.** That is today's rule, and the clause for an open part is Accord's `leaves open`. Where two parts meet, the source has the same expression twice, `n` above, so nobody needs a proof to see that nothing lies between them. Of the 30 contracts that change an array of any length, 27 say what every element becomes. The compiler sees to this rule, and so does `accord id`, which gives a contract its name and refuses one that breaks the rule. Today both verifiers check it as well. They drop it: what a contract means does not depend on it.

**Inside of a function nothing changes.** A loop says what it has done so far: `invariant a[0..i] == [...]`. It says it in the same words for an array of 64 bytes and for one of any length.

## 3. What was tried

Stages 1 and 2 (Section 7) are there for functions that call none that writes such an array: in the compiler, in the prover and in both verifiers. The theorems about the verifier in Lean are proved of them. This table counts the lines that each stage adds and takes away, without tests and samples.

| | stage 1, bytes | stage 2, wider elements |
|---|---|---|
| compiler and prover | +130, −58 | +29, −38 |
| verifier in Lean | +319, −267 | +108, −76 |
| verifier in Rust | +503, −442 | +191, −137 |
| theorems | +1,844, −1,615 | +403, −312 |

The next table has the size of each program's proof in bytes, for x86-64 and for AArch64, with elements of one byte and of four. The prover takes at most 0.13 seconds for one of these, and a verifier about 0.01. A proof about wider elements is longer because each byte of an element is read by itself.

| program | what it does | `[]u8` | `[]u32` |
|---|---|---|---|
| `fill` | the same number everywhere, as above | 493, 528 | 904, 895 |
| `copy` | from one array to another of the same length | 658, 673 | 1,272, 1,187 |
| `copy_n` | the first `n` elements; the others stay | 798, 813 | 2,128, 2,034 |
| `add1` | each element becomes one more | 561, 580 | 1,465, 1,394 |
| `xor_into` | each element with that of another array | 742, 742 | 1,812, 1,662 |
| `reverse` | in place, from both ends | 1,618, 1,540 | 4,702, 4,463 |
| `shift` | `k` places down, and zeros behind: two loops | 1,563, 1,606 | 3,423, 3,311 |

Each of these, with one thing in it made wrong, is refused. `reverse` needs an invariant that an author may not think of at first, `2 * i <= a.len`: the two halves do not cross. Two programs are not shown yet: one that swaps the elements `i` and `j`, whose order is not known, and one that writes two hexadecimal digits for each byte.

The two verifiers were written apart, and have to answer alike. They were asked about 82,000 questions that were made by changing the statements and the proofs of these programs, and of two that hand on an array, at random, and about 43,000 contracts that were made at random. They gave the same answer to each.

**Contracts in Accord can promise such arrays too.** This is the whole contract of `reverse`:

```
accord 1

procedure spec
    takes a: []u8
    may change a
    ensures every i in 0..<len(a) has a[i] = old a[len(a) - 1 - i]
```

Ode says the same with one list, as in the table. That both say the same is found element by element: two arrays are equal if they are as long as each other and each element is the same. Of the 109 contracts of Section 1, 58 are written as the grammar of Accord has it today. (Most of the others leave out parentheses that it asks for.) For 24 of the 58 the compiler can write today what the verifiers need, and both recognise it. With arrays of any length that may change it is 42.

## 4. What changes in the verifiers

The rules of proof stay as they are. No kind of proof line is added, and no kind of fact. Most of what is needed is there already, because a loop speaks today of a part of an array whose end is a variable.

1. *One kind of array in a contract.* `Contract.lean` has four today: an array that is read, of a length that is given (`bytes`) or written out (`bytesConst`), and one that is written, of a length that is written out, in two modes (`out`, `inout`). They become one, with a mode, a length and the size of an element. This comes first. It changes no contract, no ID and no proof, and every later step is then made in one place and not in four.
2. *The length of an array that is written can be given.* What is known of memory is a list of stretches, and their ends are sums of unknowns already.
3. *A list that is made element by element can go up to a number that is given.* `[E for i in 0..a.len]` is held as a list that is long enough, of 2^64 bytes, which is as many as memory has. What has to be shown is its part from 0 to `a.len`, which both verifiers compare with the length. That is how the invariant of a loop is held today.
4. *One element stands for all others of a part, and is read there.* A loop says that the rest of an array is as it was. What is known of that part is its bytes, and the promise speaks of elements of four. So one element whose place is not known is read from that part, and compared. Two lists of elements of one size are compared like this today, by their texts.

How many bytes an array has is worked out in one place, as the number of its elements times the size of one. The eleven theorems that say what a verdict means keep their statements. Under them, the part of `Contract.lean` about arrays changes, and a reader of the theorems has to read it again. An argument is a number or an array (`Kind`), and a contract has one list of its arrays (`runs`). With them change what holds before a call (`pre`), what the promises mean (`post`), and which registers may show in the trace (`cleanIn`).

## 5. What this does not do

Of the 30 contracts that change an array of any length, 3 sort it, 3 swap two of its elements, and 2 need a definition that uses itself. These stay out of reach for now.

- **Order.** `every i in 1..<len(a) has a[i - 1] <= a[i]`, said of what an array holds at the end, is not a list that can be written down element by element. After each store it has to be shown that what was so of the other elements is still so, and that takes a fact by induction. So does a loop that looks for the largest element, where what was compared with the largest so far has to be compared with the new one. It is a proposal of its own.
- **Calls.** A function can hand on such an array to one that reads it. Handing it on to be written, or a part of it, comes with stage 3.
- **Vectors.** A load or store of 16 or 64 bytes at a place that is no number comes last. It makes a copy fast. It adds no program that could not be written.

## 6. Alternatives

- **A capacity that is a number, and a length beside it:** `mut a: [4096]u8, n: u64`. The caller then has to own 4,096 bytes, whatever `n` is. `memset` has no such number.
- **A promise by recursion over the elements that are there at the end:** `ensures filled(a, b, a.len) == 1`. This can also say that an array is in order. But each step of each loop needs a fact by induction, also for `fill`, and the prover has none today. A list says the same and is shown element by element.
- **A second kind of parameter for what is written.** The verifiers would need a second set of rules for loads, stores, promises and calls. Ode had two kinds of arrays once, and it took a proposal to get rid of one.
- **What no promise speaks of stays as it was.** Each contract would then promise more than its text says, and the prover would have to show it of every part that is left out.

## 7. Stages

Each stage ends with both verifiers, the theorems, and programs that are shown.

0. One kind of array in the contract. Every contract keeps its ID, and every proof its bytes.
1. `mut a: []u8` and `out a: []u8`: loads and stores of 1, 2, 4 and 8 bytes, loops, promises.
2. `[]u16`, `[]u32` and `[]u64`, in each mode. Programs: `sum`, `widen`, `prefix_sum`.
3. Calls.
4. Vector registers.

What has to be refused, by both verifiers, is tested in each stage: a loop, an invariant and a promise that go one element too far; a store through an array that is only read; an element of four bytes that is counted as one; `4 * a.len` where it wraps around; two arrays that share a byte; a length that is said to be kept out of the trace; a list of contracts written by hand, which no compiler has seen, with parts that overlap, run backwards or go beyond the end. An array of no elements at the last address is accepted.

## 8. What was decided

Should every array parameter take any length, any element and any mode? Yes.

## Dual-Wirth Review

Two reviewers read this text beside the code, twice. One knew the recent changes, and the other had only what it was given. (Both are `anthropic/claude-sonnet-5.5`; no other model could be reached that day.) Both found the design of the parameters right, and the alternatives rightly rejected. This is what they asked for first, and what became of it.

1. *One kind of array in `Contract.lean`, and not a fifth path beside four.* Both. It is stage 0 now.
2. *A number of elements that is given has to be followed through every change of state.* Both. That does not arise: a list keeps a number of elements that is written out, and it is large enough.
3. *May a promise leave a part of an array out?* The first version dropped the rule that the promises make up all of it. One reviewer wanted it dropped for every array alike. The other wanted to keep it, because a caller does not see what is missing. Section 2 keeps it, and moves it to the compiler.
4. *The length of an array that is written must show in the trace.* One. The prototype has it (`Contract.isRegionLen`).
5. *`a.len` counts elements, and a `[]u32` begins at a multiple of 4.* One. Section 2 says both.
6. *`reverse` decides whether stage 1 works.* One. It is shown.

They read the corrected text too, and both would adopt it. What they asked for then is in the text: `accord id` sees to the rule about parts, the number of bytes is worked out in one place, contracts that are written by hand are tested, and Section 5 says what stays out of reach. Both insist that stage 1 is not finished before the verifier in Rust has it.
