# Can two bits preserve the application but break the session law?

This is the supplier phase of the [one-answer study](prereg-one-observation.md),
with an additional question. The [procedure](results-answer-receipt.md)
is fixed at `20cc230`. No new supplier has yet been written for it. Keep
the same caller inputs, recipient, interpretation of the three possible reports
and all the original controls. Do not change the caller, order or verifier.

## A controlled pair

Try storing the checksum XOR 90. Keep start and readout identical between
the two new offers. Let their feeds differ only in the last constant:

    initial(x)   = x XOR 90
    absorb(s, b) = (s XOR b) XOR k
    answer(s)    = s XOR 90

Try `k = 0` and `k = 1`. Write the last XOR even for zero: the point is
to change an operand and keep the instruction sequence otherwise fixed.
Try the same proof records for both. Predict that on each target the
complete objects differ in only **two bits**, one in the instruction bytes
and one in the corresponding mathematical definition. Count all bits,
including those in metadata and padding. Report departures as such.

Both ordinary verifiers should give `shown` for both complete applications.
The additional question should give zero in one case and one in the other.
Try each one-bit change alone and both directions of each change. The
single changes should fail the verification of feed, not merely a file
identity test. Compare the reader inputs on the two hosts. Keep the
producers separate. Each gets just the tools, the commission and its
own input. The assembler gets five objects and the recipient gets one.
No native execution of supplied code.

## Is two a lower bound?

Restrict this question to a fixed carrier with two disjoint fields:
code and mathematical definitions. Hold the rest fixed. Can two accepted
libraries give distinct completed answers with only one field changed?
Changing the code alone leaves the question's mathematical value fixed.
For the other direction, try to prove something stronger in Lean:

* If each input triple has even one common conversation, including
  intermediate state bytes and final XOR, must the deterministic operations
  agree on **every** argument?
* Can the same world of programs in the [machine theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/AnswerImage.lean)
  supply two different sets of mathematical operations? Use the actual
  recorded arguments to establish or refute the common conversations.

Try the intersection of the two sets of steps. If it covers the triples,
the [byte theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/OneAnswer.lean) makes the intersection total. Check
the bit analogue independently and isolate changes to the argument.
Do not infer this lower bound for other layouts, for arbitrary differences
in ELF decoding or for a different number of storage states. This is a
question about qualifying implementations, not permission to change the
selected library during a session.
