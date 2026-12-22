# Ask the smaller question

An adviser looking for a previously computed product can ask two questions:

1. Could this be the product I need?
2. Can I already establish that it is, without asking for another deduction?

The first question rules out many candidates. But in the [previous experiment](results-operation-boundary.md) it left the producer trying as many as eight choices for one value. We had the machinery to answer the second question too. It is the same `sameUse` procedure the verifier invokes when reading a choice of value.

In the [registered experiment](prereg-immediate-matches.md), the number of interactive requests fell from **3,712 to 2,104**. The operation names were still unnecessary. The resulting certificate was identical to the one written by the hand schedule in 2,083 requests. No change to the shipped verifier or prover was needed to run this test.

## Compute a value, or identify one?

First we repeated the comparison with one change to the experimental producer. During preparation it may keep intermediate values. During matching it may expose an equality of calls, but if an opening adds a new scalar value it stops. This is a restriction on the procedure for finding a proof, not a restriction on proofs.

With ordinary advice the named and name-free versions still used 3,712 requests. When the restricted list omitted the scale operation, the producer stopped in phase 7 after 2,873 requests. An opening had increased the number of held values from 32 to 33. The earlier attempt without this guard was interrupted. This result concerns the revised procedure only.

## The local experiment

In a separate build of `odeprove`, we changed one diagnostic returned when the proposed proof runs out of items. For each candidate already on the list, apply `sameUse` with no further items. Report the indices that succeed. Return the original list too. A failed local comparison may only mean that an equality needs some arithmetic; another proof can supply it. The experiment does not discard that alternative from the proof language.

The producer uses a sole immediate match. If none exists it tries opening the definition, subject to the guard. If several exist it stops. This is deliberately much narrower than a general search. The final proof still names an ordinary `t held` item for each selected value. Neither verifier sees a statement that a candidate matched on the producer's say-so.

We first tried every candidate in context and compared the resulting list of immediate choices with the local answer. The lists agreed for **all 724 questions**: 688 had a sole answer, and 36 led to openings. Then we used the local answer directly. The table counts requests from the same 196-line starting point through the ladder return; separate controls and audits are not in the counts.

| Procedure | Requests | Result |
|---|---:|---|
| Ordinary advice, with guard, named or name-free | 3,712 | Original proof |
| Check local answers against all full trials | 3,712 | Original proof |
| Act on local answers, named or name-free | 2,104 | Original proof |
| Act on local answers after moving the call table | 2,106 | Same shifted proof as before |
| Omit the swap name | 35 | `no proof found`, phase 10 |
| Omit the scale name | 1,397 | `no proof found`, phase 7 |
| Substitute another local answer | 31 | `no proof found`, missing equality |

**The comparisons did not vanish.** In the ordinary layout, 828 replies asked for a held value. They accounted for 2,352 local comparisons: 2,296 while matching and another 56 during preparation. We avoided 1,608 requests to try choices in the surrounding calculation, a 43.3% reduction in requests. The remaining difference from the hand procedure is 21 previews of initializers. These numbers say nothing about elapsed time. Computing advice also costs work.

## Controls and scope

The new producer selected the right value after the old position had ceased to mean the same thing. Telling it to choose value 9 instead of 8 on the first match raised an equality question, and it stopped. We also tested a different candidate in each completed certificate. The control now replays the generated prefix separately to require a rival that actually asks for another argument equality, rather than assuming any discarded candidate has that property. Both ordinary verifiers rejected the altered files in `h16`.

Both ordinary verifiers accepted the successful ladder prefixes and the full programs on the [same corrected experimental object and expected ID](results-ladder-continuation.md). The inverse and export sections were reused only after generating the ladder proof. The whole certificate has BLAKE3 `rxwmo4iw4otwchvfsh5dgpv7mav3mjghylfk6ar6u27komovoifa`; with the table perturbation it has BLAKE3 `4htink3xet774mbrhuintswok647sncejj7qu7lwu5j77vygudwq`. No enrolled task, native test count or live score changed.

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/immediate_matches.py) builds only the experimental adviser. It pins the input Lean source, puts the diagnostic in a new directory, and restores the ordinary session executable before verification. Use the earlier `prep` and `out/full.proof` as in the [operation test](results-operation-boundary.md):

```sh
python3 paper/EXPERIMENTS/immediate_matches.py build lab
python3 paper/EXPERIMENTS/immediate_matches.py try lab prep out/full.proof cross --compare
python3 paper/EXPERIMENTS/immediate_matches.py try lab prep out/full.proof direct
python3 paper/EXPERIMENTS/immediate_matches.py try lab prep out/full.proof wrong --poison
```

The last command tests the producer, not the certificate. It prints `CONTROL_OK` and exits 0 only when the deliberate replacement actually raises the missing equality. No proof is produced. Run it in a different directory with only `spec.fe_mul_w` before `--poison`: this omits the swap, so the producer stops before making any substitution. That is a control setup error (exit 2), not a successful test. The original run recorded both the substitution and its resulting question. A subsequent review found that its exit status alone did not distinguish these two outcomes.

The case order, induction step and return are still supplied by a fixture. The diagnostic adds six lines to the disposable copy of `Core.lean`, zero to the shipped one. If it earns a permanent home, the candidate search belongs on the adviser's side. A single loop does not establish that doing extra local comparisons is worthwhile for every proof.
