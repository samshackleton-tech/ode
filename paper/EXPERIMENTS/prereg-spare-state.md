# What can one spare state keep out of sight?

Base `ac68dec`. In the [one-bit experiment](results-two-bits.md), with
one spare storage value, two operation tables can agree on every call
in every triple yet disagree about the running law. No such pair gave
different answers to the extra two-zero question. Is there a reason?

## Prediction

Use the [same relations](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/OneAnswer.lean) on bytes. Start consumes the
first byte; each feed takes one more. The only information carried to
the next call is a storage state. There are now **257 possible states**,
not 257 bits. Some states may never arise. Operations are deterministic
where defined, and may be partial. Assume that all triples complete and
return their XOR.

Try to show:

1. Every two-byte answer exists. There is one byte `k` such that the
   answer on `(a,b)` is `a XOR b XOR k`. Thus common conversations on
   triples fix the two-zero answer even with one spare state.
2. At most one byte can give a wrong or absent immediate readout. If
   every immediate readout works, every positive length works up to
   the same error `k` on even lengths. Do not assume that arithmetic for
   longer messages if an immediate readout fails.
3. Among tests of final replies alone, the exact condition for certifying
   the [joint law](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/OneAnswer.lean) beyond the given triples is to include
   **all 256 one-byte messages and any one message of positive even
   length**. In particular the minimum is 257 additional answers. Check
   adaptive choice as well: consider the path of a decision procedure
   when every reply is the right one. A missing reply counts as a failure.

An approach: the 256 starts occupy all but at most one state. So do
the results of feeding each possible byte to a given start. Compare
the states that occur at both stages. For necessity consider one
[exceptional initial readout](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/AnswerLimits.lean) for each byte, and
an error that cancels on every odd length.

## Limits and tests

Try to break the test at **258 states** with a total table whose only
wrong answer is on a prescribed two-byte message. Distinguish a claim
about the worst case from what inspection of particular code or its
representation can tell a recipient.

Use Lean and an independent enumeration for bits. Include partial
as well as total tables. Compare the predicted tests with reachability
for every table meeting the premise. Check individual omissions, odd
versus even lengths, missing replies, and the extra-state examples.
Isolate changes to both arguments. No change to the machine model,
contracts, grammar, verification rules or tools. No new machine code,
native runs, timing or model calls.
