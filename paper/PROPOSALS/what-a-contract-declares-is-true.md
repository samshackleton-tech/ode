# Proposal: What a Contract Declares Is True

- **Date:** 2026-12-25
- **Status:** Accepted on 2026-12-25. Two rounds of reviews are worked in (section 8). Below, "today" and "now" are before and after this change.
- **What was asked.** May these five changes go into the language and its tools?
  1. `ode canon` gives a contract an ID only if each value is seen to have its declared type, each recursion is seen to end, and a call is found
     that meets the `requires`.
  2. A definition (`spec fn`) has no `requires` and no ranges. Functions and contracts keep theirs.
  3. An array of `u64` never stands for its bytes. The bytes of `a` are `le_bytes(8, a)`.
  4. No two definitions call each other.
  5. `ode export-lean` leaves it to Lean to prove that a recursion ends.

## 1. What misleads a reader today

A contract says what a function has to do. Beside that it declares types, ranges, conditions and measures, and nobody checks those. Both
verifiers say `shown` for each of these:

```
spec fn index() -> u64 in 0..8 { 9 }             // declared: below 8. It is 9.
    ensures result == index()                    // shown for a function that returns 9

spec fn price(k: nat) -> nat
    requires k < 10                              // declared: used below 10. It is used with 50.
{ if k < 10 { 1 } else { 7 } }
    ensures result == price(50)                  // shown for a function that returns 7

    requires n > 10, n < 5                       // no call meets this: shown for every function

spec fn climb(n: nat) -> nat
    decreases n                                  // declared: `n` falls. It climbs.
{ if n >= 10 { 5 } else { climb(n + 1) } }
    ensures result == climb(3)                   // shown for a function that returns 5
```

The verifiers are right: each function returns what the definitions work out to. What is false stands beside that, in the contract.

The last one does more harm. `ode export-lean` believes the measure, and writes a definition for which Lean proves `climb 3 = 0`.

The language report leaves all this to the reader ("Review them separately").

## 2. Two questions, two tools

Whether a declaration is true is a question about the text of a contract, whatever file is said to keep it. So the verifiers need not ask it.

| Question | Asked of | How often | Who answers |
| :-- | :-- | :-- | :-- |
| Can this contract be chosen? | the text | once: its ID is the hash of the text | `ode canon` |
| Does this file keep it? | the file | for each file | a verifier |

`ode canon` answers a part of the first question already: it refuses a text that is not in canonical form. `ode check`, `ode pack` and `ode audit`
ask in that same place. Now it asks more there. There is no new command.

Whoever chooses a contract relies on `ode canon` for one conclusion: what the contract declares is so. An error in it cannot make a verifier accept
a file that breaks the contract. And a verifier that is run by itself says nothing about the declarations: then they have to be read with the care
that the report asks for today.

## 3. What is asked of a contract

1. **Each value has the type that is declared for it.** That is the result of a definition, each argument that it is given, a constant or a `let`
   with a type, and the length of an array.
   > `byte`: the result can be 300, and `u8` ends at 255
2. **Each recursion ends.** Where a definition calls itself, the number after `decreases` is above zero, and smaller in the call.
   > `climb`: `decreases n` is not seen to fall where it calls itself
3. **Some call meets all that the contract requires.** The tool finds one: numbers, lengths of arrays, and the bytes that the `requires` read.
   > no call is seen to meet its `requires`

**How it sees that.** The tool collects facts: the types of the names, the comparisons that guard an expression, and what holds wherever an
expression has a value (`a >= b` for `a - b`, and `i < a.len` for `a[i]`). Each fact is a linear inequality. From them it works out bounds for any
sum, by linear programming. There is no search and no time limit, so one text always gets one answer.

**When it does not see it.** The tool can miss something that is true, so it says "is not seen". Then the coder adds a comparison to the definition,
or declares a wider type (a `nat` can be any number), or cuts the value to size with `u8(e)`. The reader of the contract sees that too.

A definition may have no value for some arguments: `a[i]` past the end of `a` has none. That misleads nobody, since a verifier accepts a promise
only if it has a value for each call that the contract allows.

## 4. What leaves the language

**`requires` and ranges on definitions.** Nothing reads them today. The first example of the language report loses a line, and compares with `>=`:

```
spec fn zero_from(a: []u8, at: nat) -> bool      //  before:
    decreases a.len - at                         //      requires at <= a.len
{
    if at >= a.len { true }                      //      if at == a.len { true }
    else if a[at] != 0 { false }
    else { zero_from(a, at + 1) }
}
```

Functions and contracts keep both. There a verifier holds the caller or the code to them.

**The silent step from words to bytes.** Today an array of `u64` that is given for `[]u8` stands for its bytes. The two verifiers know that rule, and
the Lean export does not:

```
spec fn size(b: []u8) -> nat { b.len }
contract (a: [2]u64) -> u64 { ensures result == size(a) ... }      // 16 for both verifiers, 2 in the exported Lean
```

Now `size(a)` is refused, and `size(le_bytes(8, a))` is 16 everywhere. No definition here used the old rule. Our own front end did, in 54 promises.

**The way out in the Lean export.** It gave a value of its own to a call whose measure does not fall. Now Lean has to prove that it falls, or the
module does not compile. It proves this without help for all recursions here.

## 5. What it costs

The sources in this repository make 620 contracts with 1,310 different definitions. All of them pass now, in about 3 seconds. This had to change:

| What | How many | How |
| :-- | --: | :-- |
| Definitions with a type that they do not keep, or that was not seen to be kept | 71 of 1,310 | Most were written by our front end. 21 were written by hand; they said `u64` for a sum that can be larger, and say `nat` now. |
| Recursions not seen to end | 31 of 235 | 27 compare with `>=` now, not with `==`. Four got a bound. |
| Definitions with a `requires` | 104 | The line is gone. |
| Contracts with a new ID | 307 of 620 | Their proofs are made again. |

`lang/ode_fit.py` is new, with 441 lines of Python. The readers of both verifiers and the front end lost 123 lines. Section 2.3 of the language report
is new, and the report still has 16 pages.

## 6. How the tool itself is tested

An error in it could let a misleading contract pass. So what it says is compared with `meaning.py`, which works an expression out, on random texts:

- 4,000 expressions: no value is outside the bounds that the tool gives.
- 4,000 definitions: where the tool has no objection, everything has its declared type.
- 6,000 recursions: one that it says ends takes no more calls than its measure.
- 4,000 contracts: the call that it found meets each `requires`.

The definitions of this repository get the first test too, with 60,000 values. The linear programming is compared with a search of all corners, on
3,000 random cases. Then 27 mistakes are planted in the tool, one at a time, and each is found by one of these tests.

## 7. What it does not say

A contract with an ID can still ask for the wrong thing. To see what a definition gives for some values, there is `ode spec-test`. Reading stays.

## 8. What was considered, and what the reviews changed

- **Checking this in the verifiers:** a value that does not have its type is no value. That would hold even for someone who never runs `ode canon`.
  But it adds rules to both verifiers and to the theorems, and Bob would hear of a wrong type only when no proof is found for his function.
- **A value for every argument.** Two reviewers asked for this. Then `a[i]` becomes `if i < a.len { a[i] } else { 0 }`, and the 0 is an answer that
  nobody meant. That misleads more than no value does.
- **Definitions without widths.** One reviewer would let definitions take and give plain numbers only. Then no declared width can be wrong. But an
  array in memory has elements of some width, and a definition of it has to say which. That is another language, and a larger question.
- **A warning, not a refusal.** Then every reader has to know what the warning means, and decide.
- **Checking `requires` at each use of a definition.** It would have settled 11 of 18,609 questions about types. That is little for a second kind of
  duty in the language.
- **Finding the measure, or leaving it to Lean.** The coder knows it, and says it. And everyone who reads a contract sees `decreases`, not only those
  who export it to Lean.
- **The first reviews** brought: no ranges on definitions; no value of its own in the Lean export; no two definitions that call each other; a
  `requires` that the tool does not understand is refused, not passed over.
- **The second reviews** found holes in the tool, and each is a test now. A constant lost its declared width. The length of an array that a definition
  gives was believed, not checked. Two reads of the same bytes in a `requires` could have different values. And our front end still promised 16
  bytes for an array of two `u64`.
