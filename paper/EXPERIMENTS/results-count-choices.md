# Which index must the caller use?

A message has 1,026 bytes. Bob asks which chunk contains byte 1,025 and learns that it is chunk one. So he returns two chunks. He could have asked about byte 1,024 instead.

Could he ask about index 1,500? That depends on the agreement. The [index operation](results-count-index.md) takes a number and returns a quotient. It gets no buffer and reads no byte. Index 1,500 also gives chunk one. But if Bob undertakes to name a byte of **this message**, only 1,024 and 1,025 qualify.

The difference changes what a caller can avoid. [CountChoices.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CountChoices.lean) gives two exact answers:

* For the numerical operation alone, **no particular index is compulsory**. Pick any one to avoid. A correct plan exists that never asks about it.
* If Bob must name a byte that exists whenever the message is nonempty, **every unit start is compulsory**, and no other index is. For the empty input take zero by convention.

In both cases Bob makes one query, adds one to the answer and must count correctly for every word length. These are mathematical alternatives, not changes to the [frozen code](results-count-client.md).

## The set of choices

Write `M = 2^64` and let `d` be 64 for blocks or 1,024 for chunks. For a message length `n`, set

```text
last  = max(n, 1) − 1
start = floor(last / d) × d
stop  = min(start + d, M − 1)
```

Every index from `start` through `stop − 1` gives the right count. No other legal index does. There are `d` choices, except in the final possible unit, where there are `d − 1`: the service excludes `M − 1`. Even that final unit has at least two choices. To avoid an index `j`, ask about `start` unless it equals `j`, in which case ask about `start + 1`. This does not give a single plan that avoids every index at once.

Requiring a byte of this message cuts the choices down to `start` through `last`. At length `k × d + 1` only `k × d` remains. Conversely, always choosing `start` works and uses only multiples of `d`.

## How small a service could suffice?

Every correct plan has to obtain each possible quotient `k`, because the length `k × d + 1` needs the answer `k`. Thus at least `M/d` distinct indices must occur. Choosing `start` attains that minimum.

The number of distinct indices and the size of an initial interval containing them are different quantities. If the input range must have the form `0 ≤ i < m`, the smallest possible `m` is `M − d + 1`. The final quotient needs at least index `M − d`, and choosing `start` never needs a larger one. Bob's original last-byte plan needs `m ≥ M − 1`.

Here are the least upper endpoints, both exclusive, and how many indices drop out of the interval when we change plans.

| Unit | Last-byte plan | Unit-start plan | Difference |
|---|---:|---:|---:|
| 64 bytes | 18,446,744,073,709,551,615 | 18,446,744,073,709,551,553 | 62 |
| 1,024 bytes | 18,446,744,073,709,551,615 | 18,446,744,073,709,550,593 | 1,022 |

The smaller endpoint is also the [first message length where rounding by word addition fails](results-count-wrap.md). It is the first length that reaches the final unit. Here it bounds the **query**, not the message. The caller still accepts every length below `M`.

The [exact agreement for the deliveries](results-count-delivery.md) was a result for a specified plan. To conclude that these instructions use that plan, the answer alone is insufficient. The [machine proof](results-count-entry.md) follows the instructions to the supplier's argument register.

## Check the mathematics

Use the tools and selected reference from the [count study](results-count-client.md). With the Lean imports through `CountClient` and `BitDelivery` built, run from `proof-core`:

```sh
src=../paper/EXPERIMENTS
lake env lean -R "$src" -o .lake/build/lib/lean/CountWrap.olean "$src/CountWrap.lean"
lake env lean -R "$src" "$src/CountChoices.lean"
```

`interval` and `size` cover the numerical choices. `inside`, `starts`, `forced` and `avoid` distinguish the two readings. `covers`, `minimum` and `original` establish the bounds. No new caller certificate is involved.
