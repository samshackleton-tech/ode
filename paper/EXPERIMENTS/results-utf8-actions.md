# The questions can disclose what the answer omits

Two byte strings start with `80`. Neither can ever be completed into a valid UTF-8 string. Dave gets the same handover message for both: permanent failure. Can a bystander distinguish the strings from the questions Bob asks the old validator while producing that message?

**Yes for the [last-byte method](results-utf8-hints.md).** When the input is `80`, Bob asks four questions and feeds three bytes. For `80 E0` he asks only two questions and feeds three bytes. A bystander need only count calls.

[Utf8Actions.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Utf8Actions.lean) proves what changes with the observation rule. The observer sees calls made during handover, not replies, the final message, or earlier traffic. Bob can use one live session destructively. The requirement is that prefixes with the same future give the observer the same record. The final message must distinguish exactly the [nine futures](results-utf8-transfer.md).

## Which calls are visible?

The table counts the minimum number of values Bob’s running record needs. Unless the last column says otherwise, Bob updates it using just its previous value and the incoming byte. It is his only other information about the old prefix.

| Observer sees | Minimum | Extra access during ordinary input |
|---|---:|---|
| Operation kinds and order | 3 | None |
| Operation kinds, order and input arguments | 9 | None |
| Operation kinds, order and input arguments | 3 | Ask before each ordinary feed |

For the first observer, add two questions to the shorter procedure and ignore the extra replies. Both paths now look like this:

```text
ask, feed, ask, feed, ask, feed, ask
```

`equal_reply` proves the result stays the same. `kinds_only` proves a single operation sequence works for all prefixes. The earlier lower bound of three still applies. But on the two failed strings above, the first feed is `80` in one case and `A0` in the other. Padding does not help with the second observer.

## Why the first test byte alone can be enough

This is not a defect peculiar to the two paths. `exposed` proves the following for **any** successful adaptive procedure whose running record by itself cannot distinguish every future.

1. There is a complete prefix and a permanently failed prefix on which Bob has the same record. This is [the earlier collision argument](results-utf8-hints.md#what-bob-keeps-while-the-stream-arrives). Appending the same byte to both leaves their records equal.
2. Append `E0` to both. Now both sessions answer no. Bob has to distinguish them: one can still be completed and one cannot. He cannot do so by asking again, stopping or starting afresh. His first feed must keep the first prefix alive. This forces a byte in `A0`–`BF` **even on the failed side**, because up to this point he has the same information on both sides.
3. Instead append `ED` to both. The same reasoning forces a first byte in `80`–`9F`, again even on the failed side.

So there are two permanently failed histories whose first test bytes lie in disjoint ranges. If the byte is visible, the requirement fails. `visible_cost` therefore requires at least nine working values. Keeping the phase itself attains the bound without asking anything during handover.

## Changing one permission

Now let Bob ask before each ordinary input. He can keep three values with a different grouping. After a no reply, record “ordinary”. After a yes, put `F0` in its own group, `E0`, `ED` and `F4` together, and everything else in ordinary. The reason is that a special second-byte restriction arises only when the leading byte arrived at a character boundary.

At handover always ask now and then after each byte of `80 80 80`. For ordinary phases the position of a yes tells how many bytes were due, with no yes meaning permanent failure. For the three-member special group, a yes after two bytes means `ED`, a yes after three means `F4`, and no yes means `E0`. For the singleton group Bob already knows `F0`. He makes exactly the same calls anyway.

`prepare` proves the update rule. `constant_path` proves the same questions **and arguments** work on all histories. The cost is one extra query per input in this construction, not a claim that this many queries are necessary.

## Scope and reproduction

This is an observation of service calls. It is **not** a result about instruction traces, elapsed time, physical storage, concurrent access or the visibility of earlier replies. It says why a contract needs to specify what an observer may see as well as what a receiver must learn.

Follow the [registered comparison](prereg-utf8-actions.md) using the [earlier modules](results-utf8-hints.md#scope-and-checks) and `utf8.log`. In `proof-core/`:

```sh
lake env lean -R ../paper/EXPERIMENTS -o .lake/build/lib/lean/Utf8Hints.olean \
    ../paper/EXPERIMENTS/Utf8Hints.lean > hints.log
lake env lean ../paper/EXPERIMENTS/Utf8Actions.lean > actions.log
python3 ../paper/EXPERIMENTS/action_controls.py utf8.log actions.log
```

Both hosts agreed on the module and output. [The independent test](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/action_controls.py) compared the three methods on all 2,304 transitions. The original made five calls in 18 cases and seven in the rest. Both later methods made seven in every case. Of the 256 possible first inputs, 32 distinguish `E0` from failure and a different 32 distinguish `ED` from failure. Eleven theorem changes and 432 observation changes failed at the intended checks. Eight axiom reports used only standard axioms.
