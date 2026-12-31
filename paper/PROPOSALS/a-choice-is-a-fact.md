# Proposal: a choice is a fact, and the proof takes it apart where it is used

- **Status:** amended after its four reviews (Section 7); built.
- **Question:** When a verifier takes `P || Q` as known, may it keep it as it was said, instead of following the rest of the code once for `P` and once for `Q`?

## 1. Motivation

A function promises what it returns, and one of the two promises is a choice:

```ode
fn clamp(x: u64) -> u64
    ensures result <= 100, result == x || result == 100
    stack(0)
{
    return select(x < 100, x, 100)
}

extern "C" fn g(x: u64) -> u64
    ensures result <= 101
    stack(64)
{
    let r: u64 = clamp(x)
    return r + 1
}
```

The verifiers show `clamp`, and refuse `g`: "a disjunctive `postfact` may only depend on values allowed in the trace". `g` needs only the first promise. The second is what stops it, and its author did nothing wrong. If `x` is marked `vartime`, `g` is shown.

The reason is what the verifiers do with a choice. After the call they follow the code twice: once where `result == x`, and once where `result == 100`. To show that the trace does not depend on `x`, they compare two runs step by step, and two runs could take different ones of these paths. So a choice about something that is kept out of the trace is not allowed. The language report has to explain this, and a coder has to remember it.

It costs more than that. Every choice doubles the paths, so there is a limit of 8. A function that calls `clamp` four times is refused. An invariant with one choice has everything after the loop shown twice, whether it needs the choice or not.

How often this matters was counted with random programs, on 31 December 2026. In each, a function has promises that were made at random, and a second function hands on what the first gives. Of 4,470 such callers 1,134 were refused for the rule about the trace, and 16 for the limit. No function in `examples/` has a choice in a promise or in an invariant. That may be because of these rules, or because nobody needed one.

The next step of `one-kind-of-assertion.md` lets `requires` say anything that is true or false. Then a function would begin on several paths, and the rule and the limit would apply to every function that asks `x < 5 || y < 5`.

## 2. Design

**A choice that is known is kept as it was said.** Where a verifier takes an assertion as known (an invariant at the head of a loop, what a called function promises, what a function asks), it does with a comparison what it does now: it works out the numbers and adds a fact. A choice, `P || Q`, joins a list of assertions that are known to be so, together with what its names stand for. The code after it is followed once.

What a name stands for is what it stood for there: the number that was in the register, and the number that was read from memory at that moment. A later store does not change it. At the head of a loop, a choice stays only if everything that its names stand for is still known there, as with every other fact.

**The proof takes it apart where it is used.** Wherever something is to be shown, the proof may show it in two cases, one after the other. Both begin with all that is known at that place. When both are done, the verifier goes on from there with the thing shown, and with nothing else that was known in one of the cases. There are three things that can be shown so:

| What is shown in each case | Where it is used |
|---|---|
| a row that the proof wants to have as a fact (`K ROW`) | everything that needs a fact: an index inside an array, a path that cannot be |
| an assertion | an invariant, a promise, what a called function asks |
| all that the contract promises | a return |

**One rule serves all three, and it replaces the two that there are.** Today `t cases K` makes two cases inside an assertion, and `t split` with a row makes two at a return. Each has its own code and its own theorem. The new rule is told which two cases it is to make, in one of three ways:

| The proof says | The two cases |
|---|---|
| `t either K` | the first side of the choice `K` that is known, and the second. The choices are numbered in the order in which they became known. |
| `t cases K` | row `K` of the assertion to be shown is no less than zero, or it is less |
| `t split`, and a row | the row is no less than zero, or it is less |

**The trace needs no rule.** A case ends where its thing is shown. No register, no place in memory, and no path depends on which case it was. Two runs that are compared step by step stay on the same path, even if one of them is in the first case and the other in the second. What the verifiers ask of a jump or an address stays as it is: it must not depend on what is kept out of the trace. A register that holds 1 in one case and 2 in the other is not a constant after them.

**Nothing is worked out before it is needed.** In `x >= a.len || a[x] < 9` the element has a value only where `x < a.len`. The verifier looks at `a[x]` when the proof takes the second side, and has to be shown then that `x` is less than `a.len`. The proof makes cases of that first. Where `x` is no less, the first side is what is known already.

**A choice within a choice** is taken apart by a further `t either`: where a side that is taken as known is itself a choice, it joins the list. `P && Q` that is taken as known is both.

## 3. What goes

- In both verifiers: the lists of states that a call, a join and the head of a loop give, the limit of 8, the search for sides that cannot be, and the rule about names in a choice, with its three ways of asking whether a name may show.
- The theorems about these: two runs that choose the same side, at a loop, at a join and at a call.
- One of the two rules for making cases, with its theorem.
- In the language report and in the messages: the sentence that a choice may depend only on what may show in the trace.
- From `one-kind-of-assertion.md`: the paragraph "A choice in an assertion".

`t left` and `t right`, by which a choice is shown, stay. So does a limit of eight cases within one another for one thing to be shown. It is a limit of a proof, and does not count the choices that are known.

## 4. What it costs

- **A longer search.** Today each path has the facts of its side, and the prover finds them without a search. With this proposal it has to see that a fact is missing, and which choice gives it. It tries the choices that speak of the same unknowns as the thing to be shown, first one, then two together.
- **Some proofs get longer, others shorter.** A thing that needs the choice at three places takes it apart three times. A thing that does not need it is shown once and not twice.
- **What cannot be said.** Of `x == 3 || a[x] < 9`, the second side says that `x` is less than `a.len`, since otherwise `a[x] < 9` would not be so. The verifier does not conclude this. It asks for it, as it does today.
- **What a path knew without asking.** On a path where `result == 100`, the verifier can see at once that a register holds a constant, for instance as the count of a shift. After this change the proof has to show that row first, and a register whose value is one of two constants is never one constant.

## 5. What else could be done

**Leave out what may not be used.** At a call, a promise that is a choice about something kept out of the trace is dropped, and the call is not refused. `g` above is then shown. But a coder who needs the choice is told that a fact is missing which he sees in the contract, and the limit of 8 stays.

**Let two runs be on different paths.** The proof about the trace would have to show that the paths come together again, with the same instructions in between. That is a much larger theorem, for a case that this proposal avoids.

**Do nothing.** A coder writes promises without `||` and `!=`, or marks the numbers `vartime`. The second gives away what he wanted to keep.

## 6. How it is built and checked

After Step 1 of `one-kind-of-assertion.md` and before its Step 2, in both verifiers at once:

1. The list of known choices in the state, and the one rule for making cases. The soundness theorems keep their statements.
2. The paths, the limit and the rule go.

The checks:

- `clamp` and `g`, with `g` false by one, on both processors. The same with four calls, with a choice in an invariant, and with a choice whose second side has no value unless the first is false.
- A jump and an address that depend on a choice about something kept out of the trace: refused, as today.
- A choice about a register that is changed afterwards, about memory that is written afterwards, and about what a loop changes: each may only be used for what it said.
- Proofs with one case left out, with a choice that is not there, and with a row that speaks of something known in one case only: refused by both verifiers.
- The tests of today's rule become tests that the program is shown and that its trace depends on nothing.
- The random callers of Section 1, before and after: how many right ones are shown, and that no false one is.
- The corpus of questions, with both verifiers: they must not differ.
- Lines of both verifiers and of the proofs, and the time for all functions of the examples, before and after. The verifiers must get shorter.

## 7. The reviews

Four reviews (`crucible.py audit`, two readings each by `openai/gpt-6.2-sol` and `anthropic/claude-sonnet-5.5`) all advise to keep a choice as a fact, and against each of the other ways in Section 5. The table says what else they found, and what was done.

| Found | Done |
|---|---|
| `t either` would be a third way to make cases, beside `t cases` and `t split` (four of four). | One rule, which is told in one of three ways what the two cases are. |
| Say what a choice's names stand for after a store, and at a loop (four of four). | Section 2: what they stood for there. Tests for each. |
| Say what is left after the two cases (two of four). | Only the thing shown. |
| `a[x] < 9` that is taken as known says that it has a value; asking for it can fail (three of four). | Section 2 says how the proof gets by with `x >= a.len \|\| a[x] < 9`, and Section 4 names what stays impossible. A rule that concludes it can be added when a program needs it. |
| "The limit goes" is not so for the depth of a proof (three of four). | Section 3 says which limit stays. |
| The numbers of the choices must be the same in both verifiers (two of four). | In the order in which they became known. The corpus has questions with several. |
| A register that is one of two constants is no constant: make the message say so (one of four). | The message names the row that is missing, as today. No example has the case. |
