# Proposal: Proofs May Open Definitions at Call Results and List Reads

- **Date:** 2026-12-26
- **Status:** Accepted on 2026-12-26. It reopens the decision of `return-call-evidence.md` (2026-12-16), which kept the diagnostic and
  rejected a positional rule. Measured (section 5): the repository before and after, the proofs before and after, the two verifiers
  against each other, the times, and the whole suite on both machines. Below, "today" and "published" are before this change, and
  "proposed" is after it.

A proof, for the verifiers, is a list of lines such as `t hold`; each line answers one question that a verifier asks as it goes through the
machine code. Three words, as this page uses them. A value is *held* when the verifiers know of it only which use of a definition it is the
value of, such as `nth(5, k)`. Its definition is *opened* when they also know what the definition says it is, such as `k + 15`. A function
is *shown* when both verifiers accept a proof of its contract.

- **What is asked.** May this change to both verifiers be published? Today they hold two kinds of value without asking the proof anything:
  the result of a call whose contract gives it by a definition, and an element read from a list that a definition makes. They would ask the
  proof instead, as they already ask wherever else such a value is needed as a number: hold it (`t hold`), or open its definition
  (`t open`), or take a value held before (`t held K`). All proofs then have to be made again. Contracts, their IDs and the language stay
  as they are.

## 1. A right function that Ode cannot prove today

A call's contract may say what its result is by a definition. Here `fifth` promises `nth(5, k)`, which is `k + 15`, and `f` adds one:

```ode
spec fn nth(j: nat, k: nat) -> nat { 3 * j + k }
fn fifth(k: vartime u64 in 0..100) -> vartime u64 ensures result == nth(5, k) { return k + 15 }
extern "C" fn f(k: vartime u64 in 0..100) -> vartime u64 ensures result == k + 16 stack(64)
{
 let t = fifth(k)
 return t + 1
}
```

Today Ode finds no proof of `f`, on either machine. At the call the verifiers hold `t`. At the return the arithmetic knows only that `t` is
`nth(5, k)`; it cannot see that this is `k + 15`, so `t + 1 == k + 16` has no proof. Change the contract to `result == k + 17` and it is
false: `f` still returns `k + 16`. Ode then refuses `f` with a proof, which is an input on which `f` does not do what its contract says,
checked by running it; it does so today and with this change.

The same stop comes where a function reads an element of a list that a call has made. This example of 2026-12-16 has no proof today either:

```ode
spec fn elem(x: nat, i: nat) -> nat { x }
fn fill(out o: [8]u8, x: vartime u64) ensures o == le_bytes(8,[elem(x,k) for k in 0..1]) { o.u64(0) := x }
extern "C" fn entry(x: vartime u64) -> vartime u64 ensures result == (x%256) stack(64) {
    var tmp: [8]vartime u8
    fill(out tmp,x)
    return tmp.u64(0) & 255
}
```

## 2. What changes

Wherever a verifier needs the value of a use of a definition as a number, it already asks the proof which it is: a value held before
(`t held K`), the use held as a new value (`t hold`), or its definition opened (`t open`, and two forms that open an equal use). At three
places it holds the value without asking: the result of a call, a byte of a list that a definition makes, and a whole element of such a list.

At these three places both verifiers now ask the same question, with the same answers. At a call's result `t hold` keeps the value where the
call put it, as the verifiers do today; a value they know already is taken as it is, and nothing is asked. So a proof that holds every such
value says what today's proofs say, with one line `t hold` more for each. The proof of `f` opens the definition at the call instead:

```
t open
```

and then `t` is `k + 15` for the arithmetic at the return.

## 3. Why this is not the rule rejected on 2026-12-16

That review weighed `t expose K` before a return and rejected it for ownership: the line was optional, so an earlier return that needed
none could take a line meant for a later one. Here no line is optional. At each of the three places, where the value is not known already,
the proof must give exactly one answer, and at no other place is that question asked; so no other place can take it. What the proof chooses
is which answer; where it stands is fixed. The review's conditions, one by one:

- *A second composition that needs the same operation, with existing evidence tried first.* Section 5: 13 right functions that Ode cannot
  prove today, of 32 written to try such values.
- *Prefer an explicit equality goal over a positional line.* No line of position is added; the answers are those of a question that exists.
- *Ownership: two returns, a split whose first leaf takes nothing, a return through a tail call.* `test_held_values.py` has the split, the
  tail call, a call's result and a byte of a list a call made; `test_crucible30_fixes.py` returns from two paths after two calls;
  `test_crucible31_fixes.py` reads a whole element, the example above. Each right function is shown on both machines, and each has a
  wrong twin that is refused with a proof.
- *The Rust reader must open as Lean does, from one function, not a second copy.* At the same three places, in the same order as Lean, it
  calls the one function of every such question.

## 4. What the prover does

The prover first makes its two searches of today, quick and long. In both it answers `t hold` at each such place and does not come back to
that choice, so they are today's searches with one question more for each such value. If both find no proof and the function has such a
value, a third search tries `t open` there; where no proof follows from `t open`, it goes back and answers `t hold`. In an earlier trial the
prover came back to each such choice in every search; in loops that multiplied its work, and two programs of the repository went without a
proof, out of their search budget. That was taken out.

## 5. What was measured

The table compares the change with Ode as published. The first row counts the right functions of a folder written to try this change, 32
of them, with five wrong twins: it shows what the change reaches, not how often a program needs it. The next rows count all `.ode` files of
the repository, 214 pairs of a file and a machine, each checked by both verifiers; none of them needs the change, so they show its cost.

| | published | proposed |
|---|---|---|
| right functions written to try this, shown (of 32) | 13 | 26 |
| pairs of the repository shown (of 214) | 84 | 84 |
| bytes of the proofs of those 84 pairs | 3,471,448 | 3,500,897 |
| lines of `Core.lean`, the rules of the Lean verifier | 7,723 | 7,732 |
| lines of its soundness proof | 52,018 | 52,070 |
| lines of the Rust verifier, without its tests | 18,887 | 18,908 |
| lines of the prover | 3,477 | 3,512 |

The change shows 13 more of the 32; the six left are in section 7. Every pair of the repository shown before is still shown, and none more.
Every wrong twin is refused with a proof by both verifiers. For each of the 84 pairs, the new proof is the old one with lines `t hold` put
in, 4,207 lines in all, and nothing else changed: so where a proof holds what it held before, it says after each `t hold` what it said
before. A test program changed the statements and proofs of 1,060 programs, the folder's among them, in one place or two, which gave
1,098,615 cases; the two verifiers agreed on every one, refusing 766,166 and showing 332,449. Four tests of the suite said that a program had
no proof; each program is shown now, and each test asks instead that it is shown and that a wrong twin is refused with a proof, or, for one,
that a failure after the call stays one where the callee's contract gives no bound. The suite and all example files pass on both machines,
x86-64 with AVX-512 and an Apple M6.

On the Apple M6, running nothing else, the two were timed in turn, two rounds each. Finding the proofs of the 84 pairs took 814.5 s today and
833.4 s with the change, 23 permille more; the change's two rounds differ by 7 percent. The cost is the one question more that the prover
asks for each of the 4,207 values, a few milliseconds each. Verifying the proofs took 34.6 s and 34.9 s, 9 permille more, as their bytes.

## 6. What it costs

All proofs have to be made again. On the 84 pairs that added 29,449 bytes, 8.5 permille; the largest proof, of 380,641 bytes, grows by 6
permille. Finding the proofs takes about 2 percent longer, by the one question more for each such value, and verifying them about 1 percent;
the prover makes its third search only for a function that its two searches cannot prove. The rules grow by 9 lines, the soundness proof by 52, the Rust verifier by 21. Nothing in a contract, in the language or in the
memory model changes.

## 7. What is still without a proof

Six of the 32 right functions: three name an element of a list a definition makes in the contract itself (`count(k)[5]`), which the
verifiers do not read yet; two read a word of an array of words that a call has filled; one reads one byte of an element of eight bytes. Each
is a question of its own.

## 8. What was considered

- *Opening before an instruction, `t here PC` and `t unfold K`* (an earlier branch). It shows the same 26 functions. It needs a line of
  position that a second arrival at the same instruction writes twice, a count shared with `clear`, and a rule that follows a value to the
  last use it was opened to. Four reviews said: not as written.
- *Openings carried by the arithmetic question that needs them.* `entail` is called in 45 functions of `Core.lean`, most of them without the
  symbolic state needed to open a definition; it would have to be passed to each. Not tried.
- *A line addressed by instruction and arrival, `t unfold PC VISIT K`.* Both readers would have to count arrivals the same way through
  splits, loops and tail calls. Not tried.
- *Opening every definition where its value becomes held, without a question.* Tried as an experiment: it reaches 25 of the 26, and every
  proof would pay for openings it does not need.

## 9. Dual-Wirth Review

Two rounds of four reviews. In each round two models each read the proposal twice: once with the change, and once without it.

The first round read the earlier branch of section 8 and asked for no line of position, no count shared with `clear`, no rule that follows
a value to its last use, and the prover's own fixes apart from the rule. This design answers the first three by asking a question that
exists at three more places; the prover's fix of a byte read was published by itself.

The second round read this design. All four kept the place where the question is asked. The table says what they asked for, and what was
done.

| What the reviews asked for | What was done |
|---|---|
| One way to hold: a call's result had its own `hold` beside the question's | the question takes the row to hold a value in; the other `hold` is gone |
| `t hold` must do exactly what the verifiers do today, even facts that add nothing | a call's result records what it records today, in today's order |
| Keep words meant only for the prover out of the rules and their proof | the three places word their question apart; the function they ask, and its proof, are as before |
| The Rust reader gives an environment at one place and none at the other | it is only passed on, never read |
| A comment in the prover claimed more than a failed search proves | corrected |

Two things were not taken. Openings carried by the arithmetic question itself, which two reviews call the strongest alternative in
principle, would need the symbolic state at each of 45 functions; they were not tried. And both verifiers accept a number after a word that
takes none (`t hold 5` as `t hold`; tried also with `t eq`, `t gt`, `t open`, `t newbyte`): that is a question of the proof's syntax, for a
change of its own.

(For the record: in `Core.lean` the three places are `assumeCallRet`, `holdBytes` and `readValue`; they call `heldNew`, which asks
`heldForWith`, the function of every such question, given at a call's result the row to hold the value in. In Rust they call `as_num_with`,
and `as_num_with_row` at a call's result.)
