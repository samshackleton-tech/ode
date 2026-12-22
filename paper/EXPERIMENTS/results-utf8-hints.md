# Forgetting too soon can cost space

Suppose Bob is feeding bytes to a UTF-8 validator. Later he must hand the stream to Dave. Dave needs to know which of [nine possible futures](results-utf8-transfer.md) the stream has. He needs no separate copy of its last byte.

Should Bob discard every distinction between histories with the same future **as he works**? Here is a case where doing so requires *more* working states. If Bob can use the old validator destructively at handover, he can get by with a three-way classification of just the last input byte. If he must always forget differences between equivalent histories, he needs nine states. Both statements assume he updates his record from the previous record and the new byte alone.

## What else can Bob do?

First consider a hint available at the instant of handover, without charging for how it was computed. It is Bob’s only prior information about the stream. The table counts possible hint values, not bits, memory bytes or calls. Dave gets only the final message. He still needs nine possibilities in every row.

| Bob’s access in addition to the hint | Minimum hint alphabet | Reason |
|---|---:|---|
| None | 9 | The hint itself must distinguish all futures. |
| Ask whether the string is complete and well formed | 8 | Eight phases answer no. The single yes case can share a hint with one of them. |
| Use one live session, even destructively | 3 | A single plan can distinguish at most three of the seven cases below. |
| Use two independent sessions at the same prefix | 1 | The two earlier tests suffice. A constant hint carries no information. |

[Utf8Hints.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Utf8Hints.lean) proves the bounds. The one-session lower bound allows any finite adaptive plan, any result type and any way to compute the initial hint from the history.

**Why not two?** Set aside a complete string and the case needing just one ordinary continuation byte. The remaining seven phases all answer no. After the first test byte, only three phases are possible: permanent failure, one continuation due or two due. Earlier queries gave no distinction. Later questions cannot separate two cases that have merged. Restarting from empty does not recover the prefix. Thus each hint can distinguish at most three of those seven; two hints cannot cover them.

**Why three suffice.** Use these three groups and one of the [two paths from the previous test](results-utf8-transfer.md#what-two-sessions-can-tell-us):

- After `E0` or `F0`, use the upper path `A0 80 80`. A yes after the second or third input identifies which character length was pending.
- After `ED` or `F4`, use the lower path `80 80 80` in the same way.
- Otherwise use the lower path, asking now and after each input. The position of a yes identifies the number of ordinary bytes due, including zero.

In any group, a sequence of only “no” replies identifies permanent failure. These groups describe the phase, not a license to inspect a supplier’s storage. A simpler way of *choosing* the group turns out to matter.

## Smallest does not mean least

For a message that is all the receiver sees, the [exact nine-way distinction](results-continuation.md) can be recovered from every sufficient message. Hints that help someone choose an action are different.

Put permanent failure in the ordinary group. Or put it in the upper group. Both hints attain the minimum and neither splits a phase. A hint computable from **each** of these two must merge the ordinary and upper groups: the failed prefix links them. That leaves at most two values, too few for any one-session strategy. `no_least` proves the claim even if we change the strategy. There is no single least sufficient hint in this setting.

## What Bob keeps while the stream arrives

Assume there is no extra memory and no query during the update. Knowing the old hint and the new byte must determine the new hint. Under this condition the table’s eight-value solution for a single query at handover needs **nine** working states. After appending `C2` every prefix answers no. Appending `80` next restores the original answer. Thus two prefixes with the same running hint must already have had equal answers: otherwise their equal hints and equal no replies after `C2` could not handle the continuation `80`.

For one destructive session, **three still suffice**. Keep only the last byte’s group: `E0` or `F0`, `ED` or `F4`, or “other”. Use “other” at the beginning. On any prefix that can still be completed this picks the right test. A permanently malformed string can end in any byte, but *all* tests then give only no replies. Bob can forget the hint and give Dave just the failure message.

The same three working states must therefore sometimes distinguish histories Dave cannot distinguish. For example, `80` and `80 E0` are both beyond repair but leave different hints. Is this merely a peculiarity of this algorithm?

**No.** Here is the stronger consequence `failed_cost` of the [registered question](prereg-utf8-hints.md). Suppose the running hint suffices with one live session but cannot distinguish all nine futures by itself. Two prefixes with the same hint admit a common suffix after which one answers yes and the other no. Enter the ASCII byte `41` on both. One is back at a character boundary and the other has failed permanently. Their hints are still equal.

Now append any input to both. On the first side we have simulated ordinary use from empty. On the second we are still in failure, with exactly the same hint. So the hints on permanently failed histories alone must be numerous enough to solve the entire one-session problem: **at least three different values, even there**. The proof concerns reachable histories, not arbitrary bit patterns in a register.

`dichotomy` also proves the prediction directly. If a running hint never splits a phase, all those failed histories have one hint. The paired construction forces every history to have that same hint, unless the hint already distinguishes all nine phases. A constant hint cannot guide one session. In contrast, if Bob can ask **before each feed**, he can maintain the three groups without splitting a phase: use the incoming byte’s group only after a yes, and use ordinary after a no.

## Scope and checks

This study counts distinctions in the hint and in the message to Dave. The tests Bob chooses may themselves reveal something about the hint. No claim about the trace of the testing procedure, an ABI or a wire encoding follows.

[An independent calculation](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/hint_controls.py) tried all 21,147 partitions of the nine phases. It marked singleton and empty sets as distinguishable, then added sets when a query split them into distinguishable sets or a byte carried them without collisions into such a set. This found 212 distinguishable sets out of 512 and 972 three-group partitions that work with one session. Only the constant and the full nine-way partitions can update from the group and byte alone. This enumeration concerns partitions of phases; it deliberately excludes records that split a phase. The separate last-byte test checks all 2,304 single-byte transitions, including all three hints on failed prefixes.

Both hosts agreed on the module and output. All 17 axiom reports use only standard axioms. Fourteen theorem edits broke the intended proofs, and 216 changes to observations were detected. Build the [earlier modules](results-utf8-transfer.md#reproduction) first. From `proof-core/`:

```sh
lake env lean -R ../paper/EXPERIMENTS -o .lake/build/lib/lean/Utf8Transfer.olean \
    ../paper/EXPERIMENTS/Utf8Transfer.lean > utf8.log
lake env lean ../paper/EXPERIMENTS/Utf8Hints.lean > hints.log
python3 ../paper/EXPERIMENTS/hint_controls.py utf8.log hints.log
```
