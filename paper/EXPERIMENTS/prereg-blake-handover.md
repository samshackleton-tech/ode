# Can Bob give a running hash less memory, then change his mind?

Base `f264f3f`. Bob has fed bytes to a streaming BLAKE3 implementation that keeps the last chunk. He wants to change to one that keeps only the last block. The earlier input may already be gone. Can he change back? Distinguish restoring the exact state the first implementation would have reached from getting the right answers to every future question.

Bob runs both implementations. No supplier needs to receive his message or his state. The [streaming agreement](results-blake-client.md) lets him choose an implementation at the start. A transfer during a session needs its own argument.

## Fixed inputs

Use mathematics and Lean. Keep the [one-shot definition, toolchain and official vectors](prereg-blake-stream.md) at their recorded digests. Keep the client and the [whole-chunk supplier](results-blake-stream.md) fixed. These are the SHA-256 digests of the three local modules to import:

```text
21cf8963f1fd075c558d78e1b83fe41e1fad01926795aa87979f4743315fd7ba  BlakeClient.lean
75ca97b55a5e824b0e13cada93eb5880af2e1369942000f9ce7e1c7e9df046cb  BlakeTree.lean
026afdc72565f66fc82234033ad2bfd7f3089bf5abd0366023fccfb724e003a0  BlakeFeed.lean
```

Fix the starting words and mode of one session. The cumulative input length and each query length must stay below `M = 2^64`. Include empty updates and queries, replies fed back as input and repeated queries. Keep these questions separate from the proof of the [machine counters](results-count-entry.md).

## The smaller supplier

1. Keep the existing stack of earlier chaining values. Within the pending chunk, process full 64-byte blocks except the last. Keep the chaining input to that last block, the remaining bytes and counts. A full block may still be last. Seek equality with the selected `chunkNode`, including all inputs to its last compression, then equality of the entire root node. Use the original definition with its loop as the expectation, not a replacement recurrence.
2. Seek a map from the whole-chunk state to this state that commutes with byte updates, arbitrary fragments and queries. Close the existing client proof, including adaptive plans. Account for retained payload as in the earlier study, charging 32 bytes for the current chaining input even when equal to the starting words. Count neither counters, fixed parameters, allocation overhead nor temporary space. Test the prediction of **1,824 bytes** at most and identify every length attaining the maximum. This is not a minimum over all algorithms.

## Going back

Let `r` be the bytes pending in the whole-chunk implementation. It is zero at the empty input, otherwise `1 + ((n − 1) mod 1024)` at length `n`. Seek the following sharp criterion.

* A procedure that sees just the smaller state, fixed parameters and length can restore the exact whole-chunk state for **all** histories at that length if and only if `r ≤ 64`.
* Permit Bob to keep hashing in the smaller state during a handover. Give the procedure the bytes appended from the request onward, but no record of earlier bytes beyond the smaller state. For any fixed legal extension, seek a procedure restoring the exact state after that extension precisely when its length is at least

  ```text
  0           if r ≤ 64
  1025 − r    otherwise.
  ```

  In particular, test 64, 65, 1,024 and 1,025 bytes, and account for a wait that would extend past the legal input limit. The procedure may change representations partway through the extension.
* For necessity, try a counting argument: the first 64 bytes of a chunk have 512 bits, the chaining value only 256. Fix everything else. Seek a proof without finding any particular equal pair of compression outputs. For sufficiency, require an executable procedure, not the choice of an arbitrary preimage.
* For **future behavior alone**, find out what one can establish about immediate transfer. If an existence proof selects a representative, say so. Do not confuse it with an algorithm for finding that representative or with recovery of Bob's actual bytes.

## Controls and scope

On both hosts, check all 35 official lengths and all three modes, including both phases of key derivation. Compare the two representations before and after transfer at block and chunk boundaries. Try premature block completion, wrong flags, a wrong counter, a lost partial block and a handover one byte early. Distinguish a representation difference from a difference in the answer. Change proof premises and conclusions separately, check the failure sites, then replay the originals.

No new syntax, verifier rule, memory or trace semantics, file format, machine-code proof, native trial, timing measurement or live model trial. Do not assume injectivity or any security property of compression. Report which results are theorems and which are finite comparisons.
