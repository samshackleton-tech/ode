# When does every mixture work?

Base `85a4ee5`. Bob can choose a complete checksum library before
starting a session. Suppose instead that he wants to choose afresh at
each call. How much stronger a promise would he be asking for? Can a
future supplier prove eligibility without knowing the other libraries?

## Fix the agreement first

Use the [sequential checksum model](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/XorClient.lean). The mathematical
answer starts at zero. Feeding a byte changes it by XOR. A query returns
the current answer and changes nothing. Bob owns the storage and allows
no other writer. All implementations in a switching test use the same
set of storage states. A switch does not convert that state. Only the
selected operations see it.

Distinguish the following questions:

* Did Bob agree to use just one selected library? If so, check that
  selection throughout the session. Even a correct answer cannot
  discharge the obligation to make the agreed calls.
* Do we only know the result when Bob keeps his choice? That fact alone
  says nothing about what he may do or what will happen if he switches.
* May Bob demand the right answer after **every** choice of library for
  initialization, each update and each query, including choices based
  on earlier answers?

These are questions about mathematical agreements, not proposed syntax.
In particular distinguish selection from the equality of two mathematical
functions. Do not infer a selection from an answer.

## Predictions

1. For one choice per session, each library can have its own relation
   between storage and the checksum. The stronger guarantee holds
   exactly when one relation works for the whole family. Prove both
   directions for all finite histories. Include adaptive clients and a
   change of selection invisible in every answer.
2. Suppose at most `256 + r` storage states are available. Predict that
   if **every group of at most `max(2, r + 1)` libraries** permits all
   switches among its members, so does the whole family. Count distinct
   libraries, not calls or switches. A test of a group means a proof
   for arbitrarily long sessions, not a few example calls. Look for a
   strict increase of reachable states as more choices are allowed. Test
   the last step separately: a query might need one more library.
3. Seek matching examples for every `r`, including zero. For two spare
   states try three libraries, one placing a marker, another advancing
   it, a third giving the wrong answer on the second marker. Each pair
   must support *all* switches, not just one switch. For exactly one byte
   of storage, ask whether the stronger guarantee forces the operations
   to agree as mathematical functions. This would not imply identical
   instructions.
4. Fix a relation that at least one library satisfies. Admit every
   library satisfying the three [laws](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/XorClient.lean) for it. Predict
   that any other library fails with some single member of this class.
   Conversely, is every nonempty family that supports arbitrary switching
   and cannot be enlarged of this form? Is its relation unique? This
   concerns qualification by independent suppliers, not the information
   a client needs in order to use an opaque session.

## Checks and limits

Prove the claims in Lean or report where they fail. Independently
compute closure of the reachable pairs for a one-bit version. Enumerate
all deterministic libraries with two and three storage states and check
individual libraries, pairs and triples of correct libraries against the
common-relation test. Test the proposed maximal families by direct
extension. Exercise the marker construction with zero through eight
spare states, including each single omission. Check deliberate changes
in isolation and repeat on both hosts with caching off.

No transition in this study moves state between machines. No new source
language, machine model, proof format, verifier rule, supplier input,
proof discovery, live model trial, or hardware run. In particular, a
mathematical example of successful switching is not a release from a
caller's promise.
