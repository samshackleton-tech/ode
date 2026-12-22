# Say which argument advances

In [Which ladder?](results-ladder-argument.md) the cOder had to say `t open 20`. That is a poor way to record a mathematical idea. The next time the same problem arises, the call at position 20 might be about a different word, or even a different function.

This time the cOder's decision was **advance on `i`**. This is the description of an experiment, not Ode syntax. The producer takes `i` as the name of a formal in the definition on the right of the equality. It has no table of ladder call numbers.

## What the decision means

Consider the invariant and the goal, respectively:

```text
start(w) == ladder(S,  i,   w)
start(w) == ladder(S', i+1, w)
```

Search among the calls already related by equality to the left operand. Require exactly one call of the right-hand definition whose `i` argument is one less than the goal's. In this experiment the linear forms must agree exactly after adding one. No search for a clever mathematical identity is involved.

Expose that call's wrapper, take one step of its recursive definition and expose the successor wrapper. The ordinary arithmetic procedures propose answers to the guard and phase questions. Every decision becomes an ordinary proof item. The procedure cannot supply a premise or override a failed verification.

## The decisive control: move the calls

We added a valid opening of another occurrence, first just before starting the induction step and then, in a separate trial, during the proof of loop entry. The latter moved even the first call of interest. The table gives the three `open` operands generated for the first output word. It omits the two arithmetic decisions, which remained `lt` and `eq`.

| Starting proof | Current | Recursive step | Successor | Requests for eight words |
|---|---:|---:|---:|---:|
| Original | 20 | 29 | 31 | 41 |
| Additional opening at the back-edge | 20 | 30 | 32 | 41 |
| Additional opening at entry | 21 | 30 | 32 | 41 |

The original 40-item hand argument failed in both changed contexts. The new producer reached the next branch at +236 in all three. At the original starting point its output matched the hand result byte for byte. The extra setup operations in the controls are not included in the 41 requests. The word number `w` gave zero predecessors. A missing formal failed selection. A synthetic ambiguity with two eligible predecessors failed in both orders.

This is still a **local advance** in the saved AArch64 loop. Both verifiers reject the partial function. Nothing here establishes a complete proof of the X25519 program.

## A different loop with complete proofs

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/advance.py) also tests a small loop that adds two to its accumulator on every iteration. Write the mathematical relation this way:

```ode
spec fn iterate(n: nat, pos: nat, acc: nat) -> nat
    decreases n - pos
{
    if pos >= n { acc } else { iterate(n, pos + 1, acc + 2) }
}
spec fn remaining(n: nat, cursor: nat, answer: nat) -> nat {
    iterate(n, cursor, answer)
}
spec fn whole(n: nat) -> nat { remaining(n, 0, 0) }
```

The loop invariant includes `whole(n) == remaining(n, i, x)`. Here the cOder names `cursor`, which is in a different argument position. The producer obtains its canonical spelling from the glossary. In this test it replaces just the inductive argument inside an otherwise complete automatic proof, locating the part by replay.

```text
ordinary:  open 4   open 3   open 6   lt
by role:   open 3   open 4   lt       open 6
```

Both complete certificates gave `shown` in both verifiers on each architecture. They have the same size, 924 bytes on x86-64 and 1,114 on AArch64. The object for each architecture was identical across proofs. The shared contract is `bfvrdkg63xr7m3jwotwpqnraljjxofuqrqpwehnksjvr5h2p2q5a`. This is a reuse test, not evidence that the recipe improves discovery on this small loop. Run it from the repository root after building the tools:

```sh
python3 paper/EXPERIMENTS/advance.py results
```

Supply the registered statement and head as two additional arguments to include the saved ladder. The [Lean experiment](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Advance.lean) reads the symbolic calls and proposes an occurrence. Neither verifier imports it.

## What stopped the next phase?

At the next back-edge the verifier first asked for four more frame marks (`-120`, `-128`, `-136`, `-144`). They record that four words may now depend on data kept out of the trace. In a separate probe we added those marks to the proof, not to the program or its contract. They do not grant the machine permission to branch on those words.

The same `i` prescription found the step but stopped at a request for a held value. We opened the eight result wrappers for the conditional swaps and tried again. They expose a local mathematical call `chosen`. The recursive ladder uses `cswap_w`. None of the 20 held values matched the requested use. Opening the mathematical conditional instead asked for the order of `kt` and 1. This phase does not fix that answer. This is a different obstacle from picking the wrong iteration.

It is tempting to use the very same mathematical definition for the helper and the ladder. Before trying that as a source design we need to address the [reference signature conflict](prereg-ladder-argument.md). The results above are for the frozen inputs. No reference or language change is part of this experiment.

## Limits

A review brought out an important distinction: an equality relating a wrapper to a recursive call is not necessarily the result of expanding that wrapper. For example, `wrap(4) == iter(2)` might be a true equation, but if `wrap(i)` is defined as `iter(i)`, the occurrence we want is `iter(4)`. The corrected selector evaluates the wrapper itself to recover the actual call with its arguments. The producer records which role it requested rather than inferring that history from the equality graph. A separate regression uses a return with only arithmetic records; the producer stops before consuming the existing return argument. The full proofs for that variant passed both verifiers on both targets too.

The recipe applies to an equality of calls, a visible increment by one, a single direct forwarding wrapper and a recursive step yielding a related call. It does not infer the invariant, discover a different state representation, or prove equivalence between separately defined functions. The [preregistered test](prereg-advance.md) establishes a useful distinction between naming a mathematical role and recording a transient position. It does not settle whether the language should have a new construct for that role.
