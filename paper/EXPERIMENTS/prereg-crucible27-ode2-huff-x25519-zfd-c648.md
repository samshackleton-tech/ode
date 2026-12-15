# Pre-Registration: `crucible27-ode2-huff-x25519-zfd-c648`

## Question recorded before implementation

Can the cOder see why a proof stopped and make a deliberate repair? The
compiler should emit the program as written. The prover should follow a
predictable course and explain where it stopped. The cOder chooses the
algorithm, the calls, the facts to keep and the proof structure.

## Challenges and comparison

Repeat [Crucible 26](results-crucible26-ode2-huff-x25519-zfd-c647.json)
with [the same design](suites/crucible27-ode2-huff-x25519-zfd-c648.json).
Pair attempts by task, model, target and experience arm. Use Crucible 25
as context for how much two runs can vary, not as a second set of controls
from which to pick the more convenient baseline.

- `zstd_huffman_literals`: decode one or four streams, handle direct and FSE
  weights, construct the canonical table and reject malformed sections.
  Look for a cOder carrying a buffer bound or a helper result through a loop.
- `x25519`: implement scalar multiplication with field reduction and the
  ladder while keeping input values out of the trace. Look for a cOder
  making the missing call equality or loop step explicit.
- `zstd_frame_decode`: handle skippable frames, Raw and RLE blocks, the
  optional checksum and error outputs. Look for previously straightforward
  proofs that now require extra work.

Each task gets Astra and Sol at medium effort and Haiku at low effort,
on x86-64 and AArch64, with notes supplied or loaded on demand. That gives
36 attempts with up to five rounds each. Keep the contracts, native cases,
experience files, history policy, generation limits, 12 workers and $45
spending limit. Run once and keep the generated programs as received.
Record exact launch inputs after review, before the live run.

## What changes

Show the needed and held specification calls, the facts at a loop or join,
and concrete examples of failing helper calls when available. Simplify
speculative arithmetic search. Give inline `le_bytes` prefix comprehensions
the same meaning as in output contracts. Record other differences from
Crucible 26, including the diagnostic and classification changes in
`52f850f`. This compares two toolchains, not isolated treatments or the
same generated programs.

## How we will judge the evidence

1. **Follow the repair.** For both runs inspect each first report of a call
   mismatch, loop or join proof failure, or concrete helper failure per
   attempt and site. Read the message the cOder received, the next source
   diff and the next outcome. Count a targeted repair when the edit addresses
   the reported obligation and the next proof gets past it. Record repeats,
   earlier failures, rewrites where the site disappears and cases with no
   next round separately. A different error alone is not a repair. Report
   counts with denominators, including cases where the message was clipped.
   Show examples that helped and examples that misled the cOder.
2. **Check the result.** Count a strict pass when both verifiers accept the
   proof in the binary against the chosen contract and the native cases run
   correctly. Report gains and losses by matched attempt, including rounds
   to pass. Crucible 26 had 7/36 (0 Huffman, 1 X25519, 6 frames); Crucible 25
   had 8/36 (0, 2, 6). A concrete test is not a proof.
3. **Check the cost of the change.** Replay the six reference cases and the
   15 prior passing attempts from both runs. Investigate each lost proof.
   Compare identical saved failures too: the Huffman `tree`, `weights` and
   `offsets` helpers and the X25519 `ladder` from Crucible 26. Distinguish a
   real failing input from a search limit. Compare tool time per attempt,
   long waits and repair rounds, keeping API wait separate. Crucible 26 used
   3,341.8 summed tool seconds, with 991.8 in one attempt. These are not
   elapsed suite times. Describe the cost of reading the diagnostics and
   maintaining the implementation as well as changes in language or verifier
   size.

Evidence for the strategy is a chain from a truthful message to a deliberate
edit to progress on the intended program, with less wasted effort. Evidence
against it includes faster refusals that force guesswork, longer messages
that bury the missing fact and formerly routine proofs that now fail. If the
signals disagree, report the tradeoff and the cases that explain it. No
pass count, elapsed time or line count decides the conclusion. A small
paired rerun with fresh model outputs can also be inconclusive.
