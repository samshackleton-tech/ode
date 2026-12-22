# Which other promises can affect a verdict?

Base `3235178`. The [delay study](prereg-delay.md) asked whether the
verifier would make the same decision in the presence of additional
helper promises. The [two local deductions](results-delay-local.md) do
not permit ordinary delivery. This question about the verifier itself
needs no delivery and no supplier input.

Bob chose an import. A supplier might in turn call several other
functions. If Carol has verified those functions first, their promises
can be in scope when she checks Bob's evidence. Does she have to know
which of those extra promises Bob saw while preparing it?

## Prediction

Fix the ordered functions, including every proof item and annotation.
Keep the definitions fixed. For each function compare the environments
as they stand when the verifier reaches it. Seek equality of the entire
Lean `verdictFrom` result, including the reason and function name on
failure, provided that:

1. The duplicate-name test has the same answer.
2. Looking up any ordinary or tail call target in the function's code
   gives the same first answer, including absence. Account for the
   binding of a recursive function within its own body.
3. The function sees the same selected read-only bytes, as in the
   [earlier theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/FuturePieces.lean).

Prove a useful sufficient condition on the initial environments as
well. Cover the second pass for the result and arbitrary evidence,
including failures. Test whether a promise at a duplicate name can
change without affecting the decision, and whether an extra name with
no call to it can matter. These are sufficient conditions, not a
prediction that every changed lookup changes the result.

## Checks and limits

Use the actual definitions. Preserve the earlier selected-byte results.
Try to share the proof construction rather than maintain a second walk
through the verifier. Apply the result to the four fixed local delay
judgments. Check exact equality for additional fresh names, shadowed
entries, missing or changed bindings, duplicate names, recursive and
tail calls, and a second pass. Use small mathematical examples or
existing laboratory inputs, not new supplier objects. Include both
changes of decision and changes of diagnostic alone. Repeat on both
hosts, with isolated changes to the proofs and caching off.

Do not introduce supplier code, new evidence for a frozen caller,
proof discovery, a production change, a new file format, a live trial
or a hardware experiment. An equality of verifier results is not a
linker theorem or permission to accept any added function without
checking it. No change to the [substitution argument](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Selected.lean).
