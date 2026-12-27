# Proposal: One Line for What an Array Holds at a Loop

- **Date:** 2026-12-27
- **Status:** Accepted on 2026-12-28. Built in both verifiers, its soundness proved in Lean, and published (after three rounds of review). Below, "today"
  and "published" are before this change, and "the branch" is after it.
- **What is asked.** May the line `array` take the place of the lines `wrote` and `mut` in a proof? It says of any part of an array which bytes it holds at a
  loop, by any expression that gives an array.

## 1. Right programs that have no proof today

Three loops: one copies an array, one changes an array in place, and one takes the same step again and again. (The function `turn` takes one step of that
kind, and `turned(b, n)` is what `b` becomes in `n` of them.)

```
extern "C" fn copy(out o: [4]u32, a: [4]u32)
    ensures o == a
{ for i in 0..4 invariant o[0..i] == a[0..i] { o[i] := a[i] } }

extern "C" fn mask(mut b: [16]u8, k: u8)
    ensures b == [old(b)[j] ^ k for j in 0..16]
{ for i in 0..16 invariant b[0..i] == [old(b)[j] ^ k for j in 0..i], b[i..16] == old(b)[i..16]
  { b[i] := b[i] ^ k } }

extern "C" fn rounds(mut b: [4]u64)
    ensures b == turned(old(b), 5)
{ for i in 0..5 invariant b == turned(old(b), i) { turn(b) } }
```

All three are right, and they are among the first loops that anyone writes. The third is how the rounds of a cipher or a hash look. With these invariants the
published version shows none of them.

The table has one row for each kind of loop that was tried. Each cell says how many programs both verifiers show, of those tried: for elements of 8, 16, 32
and 64 bits where that makes sense, and for x86-64 and AArch64 each.

| What the function does | published version | branch |
|---|---|---|
| copies an array, element by element | 0 of 8 | 8 of 8 |
| changes an array in place; the invariant says which part is done and which is as it was | 0 of 8 | 8 of 8 |
| the same; the invariant says all of the array at once, with an `if` | 0 of 8 | 8 of 8 |
| fills an array eight bytes at a step: `for at in 0..32 step 8 invariant o[0..at] == f(k)[0..at]` | 0 of 2 | 2 of 2 |
| two branches fill an array; where they meet, it is said to be a list written out, or another array | 0 of 4 | 4 of 4 |
| takes the same step again and again, in an array that is changed in place or in a local one (`u8` and `u64`) | 0 of 8 | 8 of 8 |

Each kind has a twin with one change that makes it false, such as `a[0]` for `a[i]`, or a round too few. No twin is shown by either verifier.

## 2. Why they have none

A proof says at a loop what is known each time round. For an array it has two lines today:

```
wrote o (num 0) (name x8) (call f (name a))
mut b (call g (name b) (name x8))
```

The first says that elements 0 to before `x8` of `o` are those of the list that the definition `f` gives of `a`. The second says that all of `b`, an
array that is changed in place, is the value that `g` gives. Three things stand in the way of the programs above.

- **Only a definition may stand in the first line.** Another array, a part of one, or a list that is written out may not, although both verifiers know
  what to do with any of these at a return and at a call.
- **Its two numbers count elements of the list.** How large these are depends on how the definition is written: `le_bytes(4, ...)` has four bytes to an
  element, and the same bytes given one by one have one. So the compiler has to find out in advance how a verifier will read the list. It has three
  functions for that, which divide the bounds that the coder wrote, and an error message for where they fail: "write the bound as an explicit
  multiple of 8".
- **The compiler has to choose the line** by how the invariant looks, before it is known which of the two leads to a proof.

## 3. The change

```
array o (num 0) (bin * (name x8) (num 4)) WHAT
array b (num 0) (num 32) WHAT all
```

**The line means one thing: each byte of the array, from the first number to before the second, is the byte with the same number of `WHAT`.** In the first
example these are the bytes of `o` from 0 to before `4 * x8`. `WHAT` may be any expression that gives an array: a definition, a parameter, a list made or
written out there, an `if` between two of these. The name of an array that is changed in place stands there for what it held when the
function was entered, as `old(b)` does in the invariant.

**The word `all` says besides that `WHAT` ends there.** The compiler writes it where an invariant speaks of whole arrays, `b == X`, and leaves it out where
it speaks of parts, `b[0..i] == X[0..i]`. So the line alone says what it means, as the invariant does.

A verifier shows such a line in one of two ways, and says why where neither will do.

- **A list** is compared element by element, so any part of it may be said. For that the two bounds have to fall between two of its elements. A verifier
  sees it from the form of a bound (`4 * x8`), or from what is known at the loop: `at == i * 8`, or `at % 8 == 0`, which a `for` with `step 8` says
  by itself.
- **One value** is what a definition gives that uses itself, or an array with some places replaced (`old(b) with [i: x]`). It is compared with the value
  that the array is known to hold. Where the array was filled in parts, the value is followed until it is a list. Such a value has to be said as a whole,
  with `all`.

What the line means does not depend on the way, so another way can be added later without a change of the format.

The compiler now writes down what the coder wrote, times the size of an element. It asks that both sides fit: they are as long, their elements are of
one size, and where the left side is a part, the right side names its part too: "say which part of `a` that is: `o[0..i] == a[0..i]`". Invariants are
written as before. In a raw assembly block the line is `array o[0 .. i * 4] = f(a)`.

The word `array` is new on purpose. A proof in the old form is refused at its first such line, so that nobody can read it as something else.

## 4. What it costs

- **Proofs.** A proof that says something of an array at a loop has to be made again. To see what that does, the 35,273 questions that were put to the
  verifiers so far, each a statement and a proof, were put to them again. In 1,000 of them there is such a line, and it was rewritten with nothing else
  changed. The verifiers in Lean and in Rust agree on all 35,273. The table says how the answers to the 1,000 compare with those of the published version.

  | Answer after the rewriting | Questions |
  |---|---|
  | as before | 978 |
  | not shown until new steps of arithmetic are found, because the bounds count bytes now | 18 |
  | shown, where the published version refused it though it is right | 2 |
  | refused: files of a form that Ode no longer writes, which the rewriting does not carry over whole | 2 |

- **Contracts and their IDs** stay as they are: a contract says nothing of loops.
- **Size.** Lines more or fewer than in the published version.

| Compiler | Prover | Verifier in Lean | Its proof | Verifier in Rust |
|---|---|---|---|---|
| -82 | -12 | -20 | -13 | -26 |

- **Time.** Finding the proofs of all programs in the repository took 801 s and 804 s before, and takes 805 s and 803 s now. The two verifiers needed 35.1 s
  and 34.4 s for them before, and need 34.9 s and 34.3 s now. (Each was measured twice, on an Apple M6 that did nothing else.) The proofs are 0.04% longer.

## 5. Soundness

The statement of the main theorem does not change, and no axiom is added. What the line means is `ArraySays` in `proof-core/SoundLoop.lean`, a formula of
six lines: the array is one given to write, or lies in the frame; it has room for the bytes; each of them is `ByteOf` the expression with that number; and
where the line says `all`, the expression has as many bytes. How a verifier shows it is not part of the formula. It is shown on every arrival at the loop
(`arrayShown_sound`) and taken as known in the body (`supposeArray_sound`).

- A range that ends before it begins has no bytes: the line then says of no byte what it is.
- Two lines may speak of the same bytes. Each has to be shown; in the body the later one is what is known.
- A name of a register stands for the same number in all lines of one loop: what the register holds on coming there.

## 6. What was left out

- **Bounds inside an element.** The line may say them, but no verifier shows them. No program was found that needs it.
- **A part of one value**, `b[0..2] == turned(old(b), i)[0..2]`. The line can say it, and no verifier shows it yet. That needs a way to read one element of
  what a definition gives.
- **The rounds of an array of `u32`.** The last row of the table counts `u8` and `u64` only. An array of `u32` is held as words, and what a definition gives
  that uses itself is not yet followed where that is words. It can be added without a change of the format.
- **An `if` between two arrays** in an invariant needs its condition to be known at the loop. With the `if` inside, `[if c == 0 { a[j] } else { b[j] } for
  j in 0..4]`, it does not.
- **Counting the array's own elements** instead of bytes would also be independent of how a definition is written. But a verifier knows an array as so
  many bytes, and would need its element size for this line alone.

## Dual-Wirth Review

Two language models judged the change by Niklaus Wirth's principles of simple design, in three rounds. In each round either model gave two reviews: one of the
change alone, one of the whole.

**First round**, of a form with two lines, `bytes` and `value`. All four reviews asked for one line, since both say what an array holds. That is the second form.

**Second round**, of one line whose meaning was said in two formulas: one for a list, one for a value, chosen by how the text looks. All four
reviews asked to keep the line and to give it one meaning. What they found, and what was done:

| Remark | What was done |
|---|---|
| The meaning depends on a test of the text | One meaning, byte by byte, proved for both ways. |
| "All of an array that is changed in place" is a rule to stumble over | It is gone. One value may be said of any array. |
| A range may end before it begins | It says nothing, and that is proved. No check was added. |
| The names of a place could mean something else after an earlier line | They are worked out once and handed to every line. |
| `o == a` with a longer `a` must not become `o == a[0..4]` | The compiler refuses it, and so with elements of another size. |
| After `invariant b == old(b)` the array was no longer known as one value (found by a test for this remark) | A list of an array's own bytes is kept as that array. |
| The compiler still compares the bounds of a list with those of the part | Yes, for a list made in the invariant itself, `[... for j in 0..i]`. It is said here, and it was so before. |

**Third round**, of one line with that one meaning. All four reviews found a rest of the old fault: of one value the formula said besides that it has no more
bytes, and it went by the text of `WHAT` whether that was said. But whole arrays and parts of arrays are different claims, and the invariant says which it
means. Now the line says it too, by the word `all`. What else they asked:

| Remark | What was done |
|---|---|
| Two lines may speak of the same bytes, and in the body the later one counts | Kept. Each line has to be shown, so nothing false can follow. To refuse it would take a check in both verifiers, against something that nobody has a reason to write. |
| A bound that is `8 * 2` and not `16` is refused where all is said | Kept. The compiler works such numbers out. |
| Do both verifiers look at the facts in the same order? | Yes: the newest first. They gave the same answer to all 35,273 questions. |

Not done after any round: a way to show bounds inside an element. No program was found that needs it.
