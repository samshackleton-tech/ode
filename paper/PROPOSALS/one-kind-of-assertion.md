# Proposal: a contract asks and promises assertions

- **Status:** amended after its four reviews (Section 8). Step 1 of Section 6 is built; Section 9 says what was found with it.
- **Question:** May `requires`, `ensures` and `invariant` say whatever has a truth value, by one rule, in place of the seven shapes that the verifiers know in a contract today?

## 1. Motivation

A coder writes a function that looks up a length in a header and returns how many bytes it copied. What he wants to promise is plain:

```ode
extern "C" fn copied(h: [8]u32, n: vartime u64) -> vartime u64
    requires n != 0
    ensures result <= h[3]
```

Ode takes neither line. `n != 0` is no linear comparison, and `h[3]` is an element of an array. He has to write `requires n >= 1`, and the second line he cannot write at all.

The table has 35 such lines, tried on 31 December 2026 with the parameters `a: [8]u32, b: []u8, mut m: [4]u32, out d: [4]u32, x: u64, y: u64`. All of them have a plain meaning. An invariant may say every one of them that speaks of numbers and of arrays that are only read. Of an array that is written it may say what it is equal to (`m == f(old(m))`), and not `m[1] < 9`.

| | taken | refused |
|---|---|---|
| `requires` | `x < 9`, `x >= 3`, `x + 2 * y <= 100`, `b.len > 0`, `a[3] < 9`, `m[1] < 9` | `x != 0`, `x < 5 \|\| y < 5`, `x * y < 100`, `x % 4 == 0`, `x < a[3]`, `a[3] >= 2`, `a[3] < x`, `a[3] + a[4] < 9`, `a[3] != 0`, `b[0] < 9`, `m[1] < x`, `b.u16(2) < 9`, `x == a[1]`, `if x < 5 { y < 5 } else { y < 9 }` |
| `ensures` | `result < 9`, `result <= x + y`, `result < 9 \|\| result == x`, `result * 2 <= x`, `result % 4 == 0`, `result < b.len`, `d[0] < 9`, `m[1] < 9` | `result <= a[3]`, `result == x \|\| result == a[3]`, `d[0] <= x`, `d[0] + d[1] <= x`, `m[1] <= old(m)[1]`, `b[result] == 0`, `result <= a[3] + a[4]` |

Nobody can guess which side a line is on. `a[3] < 9` is taken, and `a[3] >= 2` is not. `result % 4 == 0` may be promised, and `x % 4 == 0` may not be asked for.

The reason is history. A contract of the verifiers has seven fields for such facts, and each came when it was needed:

| Field | What it says | Asked or promised |
|---|---|---|
| `bounds` | a number that is given is below a constant | asked |
| `atLeast` | it is no less than a constant | asked |
| `preLines` | a sum of multiples of such numbers is no less than zero | asked |
| `regBounds` | an element of an array is below a constant at entry | asked |
| `outBounds` | an element is below a constant at return | promised |
| `retRange` | the result is in a range | promised |
| `postFacts` | an assertion about the numbers that are given, and the result | promised |

Each has a line of its own in what the readers hand over, a rule where a function begins or ends, another at a call, and theorems. Each is in both verifiers. The last one is the general rule, for numbers only.

## 2. Design

**`requires P` and `ensures P` take any truth value of the specification language.** `P` may use arithmetic, comparisons, `&&`, `||`, `!`, `if`, elements and parts of arrays, and `spec fn`. An invariant may use this already, but for the elements of an array that is written. It gets these too, so that there is one language for all three.

**A name is what it is where the assertion stands:** in `requires` at entry, in an invariant there and then, in `ensures` at return. `old(m)` is what `m` was at entry. A number or an array that is only read never changes, so for it there is no difference. `result` is what is returned, and only `ensures` has it. An `out` array holds nothing at entry, so `requires` may not speak of it.

**An assertion is true or it is not.** `a[x] < 9` is not true where `x` is no less than the length of `a`, since it has no value there. A caller who gives such an `x` has not done what is asked. `P && Q` is true where both are, and `P || Q` where one of them is, whatever the other is. So the order never matters: `x >= a.len || a[x] < 9` and `a[x] < 9 || x >= a.len` say the same. `!P` is written into the comparison, `!(a[x] < 9)` as `a[x] >= 9`, and `if c { P } else { Q }` is `c && P || !c && Q`. This is what `Asserts` in `proof-core/Contract.lean` says today, for invariants and for `postFacts`.

**An equation is an assertion too.** `ensures result == E`, `d == E`, `d[0..2] == E` say that two values are the same. A caller's verifier can take more from it than from an inequality: where a name or a part stands on one side, it knows the value itself. This is a way to use a fact, and gives it no other meaning.

**Alignment and separation are something else.** `aligned(p, 64)` and `disjoint(a, b, 1)` speak of addresses. The specification language has none, and should not, since what a function computes must not depend on them. So these two stay as they are, with `stack` and `needs`.

**There are two rules, and four places where they are used.** *Suppose* takes an assertion as known: it works out the numbers in it and adds the facts. *Show* works them out and asks for the facts. Both exist, for invariants.

| Where | Supposed | Shown |
|---|---|---|
| a function begins | what it asks | |
| at a call | | what the called function asks |
| after a call | what the called function promises | |
| a function returns | | what it promises |

**A fact about an element needs no field of its own.** A read of an array has one name, whoever does it: an instruction, or an assertion that is worked out. So when `a[3] < 9` is supposed at entry, the fact is about this name. A later load of `a[3]` finds the name and has the fact. This follows from "one portion has one name" (`one-kind-of-array.md`, Section 2), and it was not so when `regBounds` was made.

**A fact about what was given stays so.** What an array held at entry does not change. So what is asked holds at every place, and a loop does not have to say it again.

**A choice in an assertion** (`x < 5 || y < 5`): what follows was the plan. `a-choice-is-a-fact.md` replaces it before Step 2. It makes two paths, as in an invariant, and never more than eight. What must not show in the trace is shown to be so by following two runs side by side. If the runs could take different paths here, a register could hold 1 in the one and 2 in the other, and look like a constant in both. So the choice may only depend on what may show in the trace: at a call that is today's rule for `postFacts`, and it is the rule at entry too. `x != 0` is no such choice, since a number that is not zero is at least one. An assertion that breaks this rule is refused where it is supposed, with the name that is hidden.

**A tail jump** then needs no rule of its own. After it, what the called function promises is supposed, and what this function promises is shown. Today the verifiers refuse such a jump where either contract has a `postFacts` line, and the front end has to know that. Both go.

## 3. What goes

- The seven fields. A contract has two lists of assertions, `asks` and `promises`.
- In both verifiers: `callBoundsOk`, `callRegBoundsOk`, the first two parts of `callScalarPreOk`, `regBoundFacts`, `preLineRow`, `belowAt`, `boundsAt`, the bounds of a piece of memory (`Piece.bounds`), the test of `outBounds` at the return, and their theorems.
- In the readers: the five shapes that `statement.py` and its counterparts in Lean and in Rust look for, with a refusal for each line that has none of them.
- In the front end: the list of allowed shapes in `ode2_lower.py`, and `ensures_fact`.

A range in a type stays: `x: u64 in 0..9` and `-> u64 in 0..9` are good to read. The readers make the assertions `x < 9` and `result < 9` of them.

Contracts that are written today mean what they mean now. Their text and their IDs stay: an ID is the hash of the contract's text, `requires x < 9`, and not of what a reader makes of it.

## 4. What it costs

- An assertion is worked out by the evaluator, and `x < 9` was one line of arithmetic. For numbers alone the evaluator does little more. This has to be measured, on all functions of the examples.
- A wrong assertion is told by the evaluator's words. The messages for the old shapes were made for them, and some were good. Each refusal of today gets its case in the tests.
- A contract may now ask for something that is hard to show (`x * y < 100`), or can never be true. The first is the caller's to show, as with an invariant. Of the second, a function that asks for `x < 3 && x > 5` keeps every promise, and nobody can call it. This is so today for `requires x < 3, x > 5`. The reader of a contract has to look for it.
- An array that is handed on in part (`[32, 96)` of a record) has to be known to the called function's assertions under its own name. The environment for `ensures` does this already.

## 5. What else could be done

**Add the shapes that are missing, one by one.** `!=` first, then `>=` for elements, then an element on both sides. This is how the seven came about.

**Allow everything about numbers, and nothing about elements.** This takes most of the first row of the table and none of the coder's promise in Section 1. The two rules would still have a border that has to be learned.

**Have the function check it when it runs.** `if n == 0 { return 0 }` is often right, and then nothing need be asked. It is no answer for `ensures`.

## 6. How it is built and checked

In three steps, each of them whole, in both verifiers at once, and each with fewer lines of verifier than before it:

1. **Promises.** `postFacts` gets arrays, `old(m)`, and what is written. `outBounds` goes, and the rule against tail jumps.
2. **What is asked.** `asks` takes the place of `bounds`, `atLeast`, `preLines` and `regBounds`, and invariants may speak of the elements of an array that is written. The bounds of a piece of memory go.
3. **Equations.** `returns`, `retRange` and `ensures` become promises. What is particular to an equation is then how it is supposed.

Until Step 2, `x != 0` is still a choice between two paths, `x < 0 || x > 0`. So a promise of that form about a number that must not show is refused at a call; `x >= 1` says the same and is no choice.

The checks:

- The 35 lines of Section 1, each with a function that is right, and with one where the assertion is false by one, for a caller and for the function itself, on both processors.
- The soundness theorems, whose statements stay as they are. What a contract means is defined by `Meets`, whose parts for the seven fields become one for each list.
- The corpus of questions, with both verifiers: they must not differ.
- Random programs whose contracts ask and promise assertions made at random, run on both processors.
- Time and size of proofs for all functions of the examples, before and after.

## 7. Answers to three questions

1. *Is there a line in Section 1 that a contract should not be able to say?* None (four of four).
2. *Should what is asked be shown apart?* Yes. `accord verify` prints the assertions themselves, in their order, and no classes of them.
3. *Can more go?* Yes: the separate form for equations (Step 3).

## 8. The reviews

Four reviews (`crucible.py audit`, two readings each by `openai/gpt-6.2-sol` and `anthropic/claude-sonnet-5.5`) all advise one language for assertions, two lists in place of the seven fields, and against each of the other ways in Section 5. The table says what else they found, and what was done.

| Found | Done |
|---|---|
| What is `P \|\| Q` where `P` has no value? Say it once (four of four). | Section 2. The definition that the theorems use has no order, so no guard is needed. |
| Equations are a second kind, and the title says "one kind" (three of four). | They are assertions in meaning now, and in the verifiers with Step 3. |
| `m` has three meanings (one of four). | One rule: what it is where the assertion stands. |
| The rule about choices and the trace is not explained, and is said of calls only (three of four). | It is explained, and is one rule for all places. |
| "The IDs stay" contradicts "the readers' shapes go" (one of four). | It does not: an ID is made of the text. Section 3 says so. |
| `Piece.bounds` can only go when an invariant can speak of the elements of an array that is written (two of four). | Step 2 has both. |
| Alignment and separation are left, and nothing says why (one of four). | Section 2 says why. |
| A word is known to be below 2^32 without a proof, and a result with a name keeps it. These short ways must stay (three of four). | They are in the rules for showing and for a call, and Section 6 measures time and size. |
| Do it in steps, each with fewer lines (two of four). | Section 6. |

## 9. What Step 1 found

**What is written is read from memory, by its places.** An array that is written has an equation, `d == E`. So a promise about `d[0]` could be read as one about `E[0]`, with no rule about memory. This was built first and tried on the nine functions of `arith256.ode` that promise a bound of what they write. Eight were shown. In `mul16_u126_add` the arithmetic had to be done again, by another way than the code's, to bound a number that the function has just stored. For a cipher this would be all of its work. So a promise names the places that it speaks of: `d[3]`, or `d.u64(8)`. In the assertion each stands for the number that is there at return, which both verifiers load as an instruction would. After a call, the caller loads it from the same place.

**These places are numbers.** `d[3]` has a place, and `d[x]` and `d` alone have none. A promise with one of these is refused, with a sentence that says what to write. `d == E` and `d[0..2] == E` stay what they are, the equations of Step 3. `old(m)` is an array like one that is only read, and may be used in any way.

**More went than was planned.** The front end does not have to know any more which promises stand in the way of a jump. Both verifiers had three rules for whether the bytes of an array may show, and now have one. The verifier of programs refused to call a function that promises more than equations.

**Four more things are shown now.** They were refused before:

- An order with a definition in it, `result <= twice(x)`, also in an invariant. Before, only an equation could have one.
- What an array in the frame holds after a call that changes it, where its elements were stored one by one.
- `result == d[1]`, where `d` is written by the same function.
- `return f(x)` as a jump, where `f` promises more than an equation.
