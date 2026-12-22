# Where did the loop schedule go?

The [first hand argument](results-ladder-argument.md) said to open calls 20, 29 and 31. The [next one](results-advance.md) said to advance on `i`. This time **neither the positions nor the name of the advancing argument were necessary** on the AArch64 ladder. The producer found one applicable step at each of 104 equalities and finished the return as well. The resulting certificate matched the hand certificate byte for byte.

What remained essential in this construction was the way the program states the problem. The cOder had already supplied a mathematical description of finishing the loop from an arbitrary state, an invariant relating that answer to the original question, and helpers whose contracts name the operations used by the mathematics. The procedure below does not invent any of these.

## One rule for every word

Write `L` for the computation of one answer from a state, `i` for an iteration index and `w` for the word of the answer being requested. On arrival at a loop head the proof has this fact:

```text
start(w) == L(state, i, w)
```

After the machine executes one iteration it needs this one:

```text
start(w) == L(next, i+1, w)
```

Look among the applications already equated to `start(w)`. Keep an application of the right-hand definition if adding one to one of its arguments gives the corresponding argument of the goal. Here the comparison is equality of linear forms, not an attempt to prove an arbitrary mathematical identity. With an explicit name, consider just that formal. Without one, consider them all. Require a single choice of formal and application.

Open the selected wrapper and find the recursive application that **its definition** produces. Take one step of that application. Use the branch facts for arithmetic decisions and the [helper policy](results-immediate-matches.md) to match the intermediate results. Expose the successor wrapper. The two sides now agree. Follow the next request, without counting words or keeping a list of phases.

At the return there is no `i+1` to look for. Use the role from the induction. Among the related calls of the same definition, look for the unique one whose advancing argument is at least as large as all the others, by the facts directly available. That distinguishes the final state from the initial one. Open its wrapper and its recursive definition, then use the resulting value if the verifier still asks for a link. This last part was exploratory.

## The starting point matters

The [trial](prereg-loop-roles.md) used the same corrected experimental copy as the [complete hand proof](results-ladder-continuation.md). The producer received the preceding sixteen functions' evidence, the loop declarations including frame and register marks, and 21 lines through entry. It did **not** receive the phase-one continuation as an argument for discovery. The previous helper experiment started later, with 196 lines already written.

These are requests to the incremental adviser, not timings. Both producers used 2,223 requests through the first output question and 56 more through the end of the function. The last two rows include a different starting prefix: one extra opening during entry. The three columns of positions report the first step's output, not instructions to the producer.

| Starting point | Supplied formal | Current | Step | Successor | Requests | Full certificate bytes |
|---|---|---:|---:|---:|---:|---:|
| Ordinary entry | `i` | 20 | 29 | 31 | 2,279 | 2,088,067 |
| Ordinary entry | None | 20 | 29 | 31 | 2,279 | 2,088,067 |
| Extra opening | `i` | 21 | 30 | 32 | 2,279 | 2,088,078 |
| Extra opening | None | 21 | 30 | 32 | 2,279 | 2,088,078 |

The shifted entry moved the current occurrence itself. The original first step failed at the first back-edge. The two role-based producers recovered and made identical new files. Giving `w` or an absent formal yielded no choice on the first request. Two synthetic controls checked ambiguity in both orders: two predecessors for one formal, and two advancing formals. The latter can happen even when both point at the same call. This procedure declines to choose. That is a restriction of the producer, not a reason to reject either mathematical argument.

Both ordinary verifiers accepted the prefix through the ladder in each successful trial. Only then did the driver read the hand certificate to reuse the inverse and export sections and compare the files. Both verifiers accepted each complete program on object `7r3i5shpa2t2o2ozmkgmryhwwqydxbssene3c2n4xhg3szb7xglq` against contract `bprjuvl3lxzuqtvenldipgttwryihhwyq7njebabag36ppinmspq`. The shifted certificate has BLAKE3 `yzoq2hlkftj4vr6oq3wc55pewnhelcm76amvjxegiaphki6n27ia`. Both verifiers rejected a rival value substituted into each proof.

## A smaller loop caught an error

On the doubling example, the first version of the driver reached `shown` and **then asked for more work**. It expected a final transfer of a value because the ladder needed one. In the smaller program the recursive definition had already returned the very row the verifier wanted. The driver now proposes a transfer only for a pending value question. It does not supply a redundant proof item.

With the original entry evidence, both a named `cursor` and automatic selection produced complete proofs on both architectures, taking eight requests each. The first three openings were 3, 4 and 6. The certificates matched the previous directed proofs: 924 bytes on x86-64 and 1,114 on AArch64. The original rejection by the driver was not a rejection by either verifier.

## Reproduce

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/loop_roles.py) builds the [role selector](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Advance.lean) into an isolated adviser, not into either verifier. With the earlier `prep` and `out/full.proof` artifacts and fresh result directories:

```sh
python3 paper/EXPERIMENTS/loop_roles.py build lab
python3 paper/EXPERIMENTS/loop_roles.py ladder lab prep out/full.proof named --formal i
python3 paper/EXPERIMENTS/loop_roles.py ladder lab prep out/full.proof inferred
python3 paper/EXPERIMENTS/loop_roles.py ladder lab prep out/full.proof shifted --early
python3 paper/EXPERIMENTS/advance.py small
python3 paper/EXPERIMENTS/loop_roles.py twice lab small twice
```

We removed a schedule for **one kind of induction**. We did not remove the entry argument, the invariant, the shared definitions, or the need for the programmer to design the representation. The procedure still expects an equality of calls, an increment by one and a direct wrapper around a recursion. It is not a new default search, a syntax proposal or a change to any live score.
