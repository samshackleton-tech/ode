# Each change works alone. May we ship both?

One team appends a zero to a bit. Another takes the first bit of the pair. Together they return the input.

* The first team proposes appending **one** instead. The receiver discards it, so the change works.
* The second team proposes complementing the answer when the last bit is **one**. The sender never sends one there, so this change works too.

Ship both changes and **every answer is wrong**. On input 0 the new sender produces `01` and the new receiver returns 1. On input 1 they give `11` and then 0. There is no shared state. Both individual arguments were proofs for all inputs, not just passing tests.

In the [doubling example](results-two-calls.md), separate proofs against the original partner sufficed. What made the difference?

## The exact condition

Call the original sender `f` and the original receiver `g`. Their agreement with the caller is to return `g(f(x))` on every input `x`. Compare two sets of intermediate values:

* `I` contains the values that `f` actually sends.
* `E` contains every `m` such that `g(m)` is an answer the original pair gives on some input.

`I` lies inside `E`. When the output type has at least two values, separate proofs suffice for **all** simultaneous replacements exactly when **`I = E`**.

Suppose the sets coincide. A new sender that works with `g` can send only values in `E`. But every such value was already in `I`, where a new receiver that works with `f` must agree with `g`. So the two changes work together.

Conversely, pick `m` in `E` but not `I`. There is an input `x` with `g(m) = g(f(x))`. Change only what the sender does at `x`, sending `m` there. Change only what the receiver does at `m`, returning a different answer there. Both changes work alone and fail together at `x`. [Partners.counterexample](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Partners.lean) gives this construction for arbitrary types.

A one-to-one receiver, such as exact doubling, guarantees equality of the sets. It is not necessary. In the opening example keep the original sender but take the **second** bit as the answer. Now `I = E = {00, 10}` even though the receiver is many-to-one. If the output type has just one value, there is no second answer to give and the problem disappears.

## Dividing the responsibility

Suppose we want independent replacement. An agreement for each position may allow several results per argument. Keep each original function among the choices. Require that **every** combination gives the original answer.

Choose a set `S` with `I ⊆ S ⊆ E`. The two promises are:

```text
Sender on x:    Send any m in S with g(m) = g(f(x)).
Receiver on m:  If m is in S, return g(m).
```

On inputs outside `S` the receiver can give any result. The sender must never produce those inputs. Each additional value admitted to `S` gives the sender more freedom and the receiver less.

Assume from here on that the output type has at least two values. These are **all** the maximal compatible pairs of promises: neither party can gain another choice while both keep all their current choices. To see why, take any compatible pair and let `S` contain exactly what its sender can send. The original receiver is still an option, so each of those values must give the right answer under `g`. The receiver must preserve that answer throughout `S`. The two promises above therefore include all the choices of the pair we started with.

Now cross the sender for `S` with the receiver for `T`. They work exactly when `S ⊆ T`. A sender allowed to use `m` outside `T` can actually do so, since `m` belongs to `E`. Its partner is free to give the wrong answer there. This proves maximality and explains why, when `I` and `E` differ, there is no single greatest compatible pair.

## How much must the teams agree on?

Allow a coordinator to see **both** proposals before choosing a common witness. Each team checks its own proposal using that witness and the fixed reference problem. Require that some witness passes both local tests if and only if the proposals are compatible.

A set `S` suffices. Either team can go first, provided its proposal works with the original partner. The sender can specify the set it might send. The receiver can instead specify every value in `E` on which it guarantees the original answer. In either order the other party can settle compatibility by checking its own side of the two promises.

No exact method of this form can get by with fewer different witnesses. Suppose the same witness served the maximal pairs for two sets `S` and `T`. Each local test would still pass on the two crossed combinations. We would have both `S ⊆ T` and `T ⊆ S`, so the sets would be the same.

Thus, when `E` contains **q** values outside `I`, the minimum is **`2^q` distinct witness values**. Each such intermediate can be included or excluded independently. The bound concerns the choices an exact method must be able to distinguish across proposals. It does not prescribe a message format or require an individual caller to send a list. A team can fix one agreement in advance and reject otherwise compatible proposals outside it.

## The bit example, in full

Here `I = {00, 10}` and the optional values are `01` and `11`. The rows say which optional values the sender may send. The columns say which ones the receiver must interpret as before. A **yes** means that all choices under those two agreements compose correctly.

| Sender may use ↓ / receiver covers → | Neither | 01 | 11 | Both |
|---|:---:|:---:|:---:|:---:|
| Neither | Yes | Yes | Yes | Yes |
| 01 | No | Yes | No | Yes |
| 11 | No | No | Yes | Yes |
| Both | No | No | No | Yes |

All 16 combinations pass separate comparisons with the original partners. Nine work together. The four diagonal cells give the four maximal pairs. The opening failure is at bottom left.

For any one witness, the accepted rows and accepted columns form a rectangle. A sound witness can cover only yes cells. One control removed that restriction from the enumeration and still gave the same minimum: the final test already required the union of the rectangles to equal the yes cells exactly. We therefore checked the rectangles themselves. Among all 256 pairs of local acceptance sets, 37 form nonempty safe rectangles. The maximal ones are precisely the four given by the sets `S`.

This last check suggested a further theorem. Take the union of all sender proposals accepted by a witness, and likewise for the receiver. If both sides accept at least one proposal, any actual combination in the unions comes from a crossing the witness accepts. So the unions still work together. `rectangle` proves that **one set `S` covers everything that witness accepts**, even if the original tests had a different form.

## Evidence and scope

[Partners.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Partners.lean) proves `criterion` and `deterministic`, `cross` and `maximal`, the two orders `left_first` and `right_first`, and the exact witness bound `alphabet`. The claims are mathematical. In particular, they do not give an algorithm for deciding arbitrary predicates. No language, file format or verifier rule changed.

The [finite comparison](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/partners.py) covered every pair of reference functions from two inputs through four intermediates to two outputs. Of the 256 reference pairs, 224 admitted a failure of simultaneous replacement. Across all 262,144 pairs of proposals containing their references, 19,136 passed separately and 8,312 worked together. Including smaller domains, the comparison covered 521 reference pairs and 282,229 pairs of proposals. It checked maximality by trying to add one permitted choice at a time.

Both hosts produced identical compiled modules and finite results. Of 28 axiom reports, 16 used no axioms and the rest used only the standard ones. We checked 27 changes to the proofs and 17 to the enumeration, each separately. The [registration](prereg-partners.md) distinguishes the predictions from the later results about choosing first and covering a whole rectangle.

From the repository root:

```sh
(cd proof-core && lake env lean ../paper/EXPERIMENTS/Partners.lean)
python3 paper/EXPERIMENTS/partners.py
```
