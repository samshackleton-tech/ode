# Which ladder?

An X25519 implementation stopped at a loop invariant. The [search view](results-search-view.md) had shown the prover asking for help with `start(...) == ladder(...)` over and over. The first useful question turned out to be: **which occurrence of `ladder` should we open?**

We took the independently written AArch64 program and the [frozen statement and proof head](prereg-ladder-argument.md). We kept the same machine instructions, loop invariant, helper contracts, verifier rules and execution-trace obligations. This is a partial argument on a saved example, not a new cOder trial.

## What the loop means

For each output word `w`, write `L(S,i,w)` for the answer obtained by finishing the computation from state `S` at iteration `i`. The invariant says:

```text
start(w) == L(S, i, w)
```

The loop has 16 phases per bit. At phase zero, the machine obtains the next bit `k_bit(k, 254 - i / 16)` from a helper. Call the state after that change `S'`. On the way back to the loop head the obligation is now:

```text
start(w) == L(S', i + 1, w)
```

We do not have to evaluate `start`. We do not have to complete the computation from `S'`. **The middle of the argument is the expression that no longer occurs in the goal.** It is the right side of the induction hypothesis:

```text
start(w) == L(S, i, w)          by the invariant on arrival
         == L(S', i + 1, w)     by one step of the definition
```

The loop guard gives `i < 4080`. This machine path gives `i % 16 == 0`. The helper already supplied the bit as the value of the mathematical call. The proof neither opens the division inside that definition nor claims that a bit of the scalar may determine a machine branch.

## A replayable argument

Here are the five certificate items for the first word on this particular input to the prover:

```text
t open 20
t open 29
t lt
t eq
t open 31
```

The first line opens the wrapper for the current state. The second opens the recursive computation behind that wrapper. The next two choose the guard and phase answers that the facts establish. The last line exposes the wrapper in the goal. The two expressions now agree. The numbers identify occurrences in this one evolving context. They are not the proposed vocabulary for a cOder.

The experiment starts both producers at the same 21-line proof prefix, just before the first back-edge obligation. This is a later starting point than the earlier search report, which included entry. The request counts include the first question and the reply after the last item, but not separate diagnostic replays or exploratory work used to design the schedule.

| Producer | Requests | Result at this starting point |
|---|---:|---|
| Ordinary search | 256 | Request limit, still on word 0 at byte offset +176 |
| Hand-directed | 41 | Passed all eight words for phase zero; next branch at +236 |

Of the 256 ordinary requests, 234 received specification questions involving the initial answer for word zero. There were also attempts to open definitions for other words. The hand producer used 40 items, five per word. This is not a speed ratio: the searches stopped at different points.

## What the alternatives tell us

- Opening the ladder at its **initial** state and trying the held bit requires `i / 16 <= 0`. That need not hold: iteration 16 is a phase-zero iteration too. The bit index at iteration 16 is 253, not 254.
- Opening the **successor** recursion asks about the guard on `i + 1`. It starts reasoning about the following iteration. That is not the transition just executed.
- Opening only the two wrappers leaves the first word still to show. Conversely, opening the successor wrapper first works if we then take the recursive step on the current state. It is the choice of state, not a magic sequence of opens, that matters.

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ladder_argument.py) takes `STATEMENT HEAD NEW_DIRECTORY` from the registered snapshot. Both verifiers give `shown` on the sixteen preceding functions together. With the incomplete seventeenth function included, **neither accepts the proof**. The Lean request moves from `need spec` to `need branch`; Rust reports that the proof ended early in `h16` in both cases. Only the local progress is established. No full X25519 result or benchmark changed.

## The next two questions

Can we express “open the call on the current state, take one recursive step, and expose the successor” once without embedding any of those call indices? A second phase will also have to relate a local conditional-swap definition to the one used by the mathematical ladder. These are different problems.

There is a separate defect in the supplied mathematical interface. In [the task specification](tasks/x25519_spec.ode) the third formal of `cswap_w` is written as a reference to 32 bytes, but the callers supply numbers and a branch returns it as a number. The declaration survives in the embedded contract. The first phase does not execute that swap. We did not correct the declaration under the old ID. This experiment is evidence about replay of the recorded statement, not evidence that the reference passes the static typing requirements in the language report.
