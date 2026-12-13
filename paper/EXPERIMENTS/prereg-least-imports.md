# Does one proof have a least set of imports?

Base `6223c45`. The [scope theorem](results-verdict-scope.md) gives a
sufficient condition for two identical decisions. It considers calls
even in instructions the verifier never visits. Bob would like to keep
only the promises his particular proof needs. Is there a unique least
set, or could two incomparable sets both be minimal?

## Fix the question

Start with an ordered list of name and contract pairs under which the
verifier succeeds. Restrict by **name**: keep all entries whose names
are in a chosen set, in order. The first answer under any retained name
therefore stays the same. Do not ask for the least set of list positions
or permit replacement by a different contract. Keep the code, proof
items, annotations, definitions, pieces and verification order fixed.

Consider `verdict` on one context and `verdictFrom` on a list, with
restrictions only on the initial imports. The client functions still
supply their own earlier definitions and recursive bindings as usual.
Ask about replay, not the set of services that suffice to implement the
mathematical specification or the set of functions a processor calls.

## Prediction and tests

1. Among restrictions of a successful environment the successful sets
   form a principal filter: they are precisely the supersets of one
   least set. Try to prove closure under intersection and extension
   directly from the verifier. Account for duplicate guards, ordinary
   and tail calls, loop and join handling, the second pass and recursion.
   Do not assume that failure messages stay fixed after a deletion.
2. Test whether removing one name at a time from the original environment
   characterizes that set. If so, every name missed by this test can be
   removed simultaneously. This is a mathematical characterization, not
   a request to run a search on receipt.
3. Look for a syntactic call that costs no import, a call where removing
   its name stops the proof, and a name supplied by an earlier definition.
   Check the distinction between starting from a successful list and
   adding a conflicting name. Try a changed first answer and a restriction
   by list position instead of name. Compare exhaustive subsets with
   single deletions on small examples and on the four [local delay
   judgments](results-delay-local.md) with extra mathematical bindings.

Use Lean and the current verifier definitions. Repeat on both hosts,
check isolated changes to the proofs and keep caching off. No new proof
discovery, production rule, installed tool, supplier input, file format,
ordinary delay certificate, live trial or hardware experiment.
