# Choose the cases, not the registers

The cOder can now give the [experimental producer](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/named_cases.py) two names:

```sh
paper/EXPERIMENTS/named_cases.py try changed arm64 trial a b
```

That is the entire proof instruction for this example. It means: when an arithmetic comparison stalls, consider `a` first, then `b`. The producer divides a return proof into cases, never the machine computation. It needs no advice about symbolic columns, instruction addresses, the number of operands to expect or where to insert a proof record.

How much did those names buy? **Taking all eligible inputs in declaration order gave exactly the same proof** on all six objects. The names let the cOder choose a different argument, but these examples give no reason to require a new language construct.

## A change of order

The [fixed program](prereg-proof-choice.md) asks whether two bits differ and computes `(a + b) & 1`. The ordinary automatic prover still gives `no proof found` when asked to decide whether `a == b` at the return. The procedure here treats the comparison as a question to settle separately in each case.

```text
                        split on a
               a = 0                a > 0
             split on b           split on b
           b = 0   b > 0        b = 0   b > 0
result       0       1            1       0
```

Both verifiers gave `shown` for both orders on both targets. Each object has four instructions, with no branch on either bit. The proof has three divisions, four leaves, 30 items and 41 arithmetic steps. The following table gives the actual columns of the first and second inputs at entry and the complete proof size in bytes. The split order affects the evidence, not the object or the contract.

| Target | `a` | `b` | Return | `a b` | `b a` |
|---|---:|---:|---:|---:|---:|
| x86-64 | 7 | 6 | +10 | 2,202 | 2,204 |
| AArch64 | 0 | 1 | +12 | 2,192 | 2,190 |

Why two bytes? The second division appears twice. A `k` record reaches as far as the column it names. Repeating the longer row instead of the shorter one costs an extra space and zero. The arithmetic records occupy the same total number of bytes in both orders.

The [earlier driver](results-proof-choice.md) offered both columns at once in the order in which it found them. That meant **opposite source orders** on the two targets. The new producer asks one question at a time, taking 31 requests instead of 29. Reversing the names on x86-64 or keeping them in declaration order on AArch64 gives the exact earlier certificate.

## Names have scope

The [entry reader](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CaseInputs.lean) asks `symEnv` for the symbolic values of the decoded machine function's arguments. Only number arguments with an explicit upper bound of 2, exclusive, qualify. The producer gets each source name from the canonical glossary. It does not look at the current contents of the input registers: on AArch64, for example, the first instruction already writes over `x0`.

We renamed the machine arguments `left` and `right`, leaving the formals `a` and `b` in the mathematical definition. The original instruction `a b` now failed at name resolution. `left right` reproduced the original proof. We also exchanged the machine argument spellings, without exchanging their positions in the calculation. Now the literal instruction `a b` reproduced the **reversed** proof. The object and decoded statement stayed identical in both tests.

Giving only `a` or only `b` left a comparison at request 6. The diagnostic named the other input. With no divisions the procedure stopped at request 4. These are limits of the argument attempted, not counterexamples.

## Which cases pay for themselves?

A proposed bit qualifies only if it occurs in the comparison's linear difference and local arithmetic has not already ruled out one of the two cases. For `either`, the machine chooses a return using `side`. Each return uses just one of the bits `c` and `d`. Even when the cOder lists `d` first, the proof divides on `c` alone at the first return and `d` alone at the second.

The table gives the number of requests in this small producer, first with no case divisions, then with the named list. The inferred lists reproduced the named results byte for byte. Inspection counts are separate prefix replays of one completed file. All counts agreed across architectures.

| Program | No divisions | Names | Named | Inspection | Divisions | Ordinary automatic |
|---|---|---|---|---:|---:|---|
| `changed` | no proof found, 4 | `a b` | shown, 31 | 27 | 3 | no proof found |
| `adjust` | no proof found, 8 | `c` | shown, 19 | 17 | 1 | shown |
| `either` | no proof found, 12 | `c d` | shown, 46 | 41 | 2 | shown |

The [registered comparison](prereg-named-cases.md) used the production tools frozen at `0bfc58e`. We repeated it after the separate repair to the quick/full handoff in `4941add`, with identical results. The six objects matched the earlier frozen ones byte for byte. In one pass including renamings, we read 10 entry environments, issued 834 discovery requests and replayed 672 prefixes for inspection. Both ordinary verifiers accepted the 24 complete directed proofs and rejected the 10 incomplete prefixes and 20 altered evidence or domain controls. Ten name controls stopped before discovery. The ordinary automatic runs are separate.

## Scope and reproduction

Run `paper/EXPERIMENTS/named_cases.py suite trials` with a fresh directory after building the ordinary tools. The script includes the three [fixed sources](prereg-proof-choice.md) by reference. The command above is for the laboratory, not an `ode` option. The shared [return driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/proof_choice.py) relies on the simple return shapes of these examples. It checks every split position by replay. A proof of a loop, a comparison of computed values rather than inputs, or a return with a different proof structure may need a different argument.

This is evidence that the cOder can direct a proof by source name. It is not evidence that cOders work faster with this tool, that every hard comparison should be divided into cases or that the verifier should know the names.
