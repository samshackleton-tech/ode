# A number at entry, two words at use

Bob reads `t: u64<1..5>` and expects a lower and an upper bound. With a mutable array of `u32` words beside `t`, neither bound reached the verifiers. Spelling out the same conditions as `requires` stopped translation instead. Both effects occurred on both architectures.

Why not simply read every scalar as a number? **That loses proofs that work today.** Here is one of them:

```ode
spec fn expected(t: u64) -> [u32; 4] { [lo(t), hi(t), 0, 0] }
extern "C" fn halves(x: &mut [u32; 4] ~> [u32; 4], t: u64)
    ensures x == expected(t) stack(0)
{
    let v: u32x4 = u64_to_vec(t)
    x.u32x4(0) := v
}
```

The instructions put the low and high halves of `t` in the first two lanes and clear the last two. On each target, both ordinary verifiers gave `shown`. The certificate is just the 61-byte function header: the verifiers can make all the deductions themselves.

## The distinction is in the statement

[The contract reader](../../lang/ode2_ocl.py) classifies this `u64` as a counter, a value with two word projections. It skips the routine that translates the scalar's declared bounds. [The statement builder](../../proof-core/statement.py) still declares the register as `arg a1 number`. But it excludes the parameter from the numbers it allows in linear preconditions, and converts the number to a counter when passing it to the word formula.

The [registered comparison](prereg-word-scalars.md) used three copies of the tools. Only **A** is the installed interpretation. **N** takes the ordinary numeric path for the scalar. **P** starts with N and supplies a counter at the point where a word expression takes a half. In abbreviated statement terms, these are the arguments and the first result lane of `halves`:

| Reader | Call | First lane inside the definition |
|---|---|---|
| A | `expected(counter(t))` | `lo(t)` |
| N | `expected(t)` | `lo(t)` |
| P | `expected(t)` | `lo(counter(t))` |

These are internal terms, not new Ode syntax. [The mathematical model](../../proof-core/Contract.lean) defines `lo` and `hi` on counters, not on bare integers. N restored the bounds but removed the argument conversion on which the original proof depended.

## Same objects, same evidence

For each source and target we froze the canonical contract, its ID and the object. After discovery, every success for that pair supplied exactly the same certificate. We then presented one copy of the object and that certificate to every reader, with proof generation barred. The table counts pairs that passed the full audit with both verifiers. It excludes the wrong-result controls.

| Family | Pairs | A | N | P |
|---|---:|---:|---:|---:|
| `bound`: compare a sum with ten | 6 | 2 | 6 | 6 |
| `copy`: scalar absent from the result formula | 6 | 4 | 6 | 6 |
| `halves`: write the two halves | 6 | 4 | 0 | 6 |
| `mixed`: compare the number and write its halves | 4 | 0 | 0 | 4 |
| `scalar`: no array | 4 | 4 | 4 | 4 |
| Total | 26 | 14 | 16 | 26 |

N gained six pairs but lost four. For `mixed`, neither always converting nor never converting worked. The same parameter had to serve both purposes in one definition:

```ode
if t < 5 { [lo(t), hi(t), 0, 0] } else { [0, 0, 0, 0] }
```

Eight A jobs stopped at the explicit preconditions, before either verifier ran. Four more stopped during discovery. On replay of the supplied certificates, both verifiers rejected the arithmetic for `bound` without its two input bounds and could not follow the word expression for `mixed`. All ten losses under N were at word expressions. No machine counterexample was reported in these 26 cases.

## Why passing the old proof is not enough

For `copy` and `halves`, A accepted both the bare scalar and the refinement. Their IDs differ, but after accounting for the export symbol the respective statements are identical. P accepted the **same bytes of evidence for the refined ID** while adding `atleast a1 1` and `below a1 5` to the statement. This time both tools accepted a proof about a different set of inputs.

Here the ordinary statement asks the instructions to work for **more** integers. The examples do not show a wrong result on a permitted input or a flaw in either verifier's theorem. They do show why Bob needs to know which statement was read from the contract. Neither a matching hash nor two positive verdicts establish that two translations agree.

For a negative control we exchanged the promised halves, kept the instructions and rebound only the certificate's export name. For `8,589,934,593`, the correct pair is `(1, 2)`, not `(2, 1)`. With A and P, both verifiers rejected the word values. With N the word formula itself failed. All 84 crossed ID checks, including those for the negative controls, stopped at the ID comparison.

Run `python3 paper/EXPERIMENTS/word_scalars.py NEW_DIRECTORY` at this study's revision after building the ordinary tools. The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/word_scalars.py) checks every difference between the statements. Two fresh runs matched across 519 files. The 78 primary discovery jobs used 26 objects but only six distinct instruction sequences. No reader change was installed. P tests direct projections; the results do not establish its behavior through wrappers, counter arithmetic, calls between functions or other uses of the same definitions.
