# How much must the sender remember?

Base `382888f`. A fresh receiver needs [nine possible messages](results-utf8-transfer.md). That bound assumes the message is all the receiver learns about the prefix. Change **the sender’s** resources, not the receiver’s promise. Measure a single hint available to the sender before choosing any tests. The hint can be retained locally or supplied by an earlier party. The sender has no other record of the prefix. Count possible hint values, not memory bytes or the final message.

## Predictions for the same UTF-8 agreement

Each row specifies what the sender can do in addition to seeing the hint. Require correct continuation for all prefixes and all later inputs. Use the frozen query, ordinary feeds and the [existing model of adaptive plans](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Continuation.lean). A restart goes to empty, never back to the old prefix.

| Access to the old prefix | Predicted minimum hint alphabet |
|---|---:|
| None | 9 |
| Ask about the current prefix only | 8 |
| Use one live session, even destructively | 3 |
| Use two independent sessions at the same prefix | 1 (no information) |

Try proving both bounds in each case for arbitrary message types. For the third row, seven of the nine phases all answer no and cannot reach a complete character boundary on the first feed. Test whether this limits one adaptive plan to three different results on those seven phases. For sufficiency try a choice between the earlier low and high continuation tests. Seek two different minimum hints that identify only differences between distinct futures, yet admit no sufficient common coarsening. A minimum number of possibilities need not imply one least message when the recipient has other resources.

## When the hint must itself be a running state

The first table concerns a particular instant. Separately require that the next hint be computable from just the old hint and the next byte, with no intervening query and no additional memory. Predict that asking about the current prefix alone now requires nine hint values. For one destructive session, try a three-way classification of just the last input byte. Check whether it distinguishes histories with identical futures.

If a running hint may *never* distinguish two histories with identical futures, test a sharper prediction: for this language it must be constant or distinguish all nine phases. Try separating a pair of prefixes by a suffix, then entering an ASCII byte. Compare allowing a query before each input. Keep the information needed internally to compute a hint separate from what a receiver needs on delivery.

Use Lean before considering any interface change. Require targeted changes to break the relevant proofs and check the constructions independently on the finite transitions. State which conclusions require a mathematical function and which have a concrete implementation. No machine claim, new syntax, production change or live model trial.
