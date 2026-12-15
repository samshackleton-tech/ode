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

## What the offline work changed before launch

- A trial cut in the per-goal retry allowance from 2,500 to 480 stopped
  both X25519 reference programs at `mont_z2`. Keep the earlier allowance.
  Instead of repeatedly widening arithmetic search on each candidate call,
  try a bounded local equality pass. This is not a claim that every old proof
  can still be found or that all long waits are gone.
- The proposed new helper probe was based on a false report. In the saved
  Huffman `tree` case, `check --fn` left out its callees and simulated the
  caller anyway. The reported mismatch on probe 7 disappeared with the
  callees present. Fix selection and decline to simulate missing code.
  `pack` already probes reachable helpers. Test this with a real helper bug.
- Diagnostic replay now shows the wanted call and the arguments and results
  held at that step. A new callback in `Core.lean` defaults to empty output.
  Only the diagnostic tool supplies it. Acceptance rules and certificate
  records do not change. Report the lexical loop or join separately from
  the verifier's arithmetic facts.
- Teach packed prefixes with a tested example in the Quickstart. Share the
  definition of a sequence between whole outputs and loop prefixes. Reject
  a right slice with no upper bound instead of silently shortening it.

## Launch inputs

The harness submits 36 attempts via `schedule_jobs_lpt` in `run_suite.py`. Its input is the suite product in task, model, target and arm order (prompt first). Submission order is not completion order. The two aggregate BLAKE3 digests cover the ordered lists of `[task, model, target, arm]` and `[system text, initial user text, files or null]` respectively. Each list uses compact JSON with sorted keys and ASCII escapes, without a trailing newline.

- Submission order: `f79748b6251613040a70e100a40bc4691db24d919109dde1b722ff963c155439`
- Initial messages and loadable files: `7f8ebe10c330464f26cc4733a2b78924e433a726c0b3f309c7030102ca1f8894`
- `paper/EXPERIMENTS/suites/crucible27-ode2-huff-x25519-zfd-c648.json`: `078b4e26aafb8df85bbc838f0246dbdd9450b5fc8dda72c4ff371c47b73d6bba`
- `docs/QUICKSTART.md`: `854b6e355b8af742741d98ed6b4363ec08c285f20d436556f2a1216ad11d7b1b`
- `paper/EXPERIMENTS/run_suite.py`: `9c3153d8e2dc82e0083cc2b10a0956fade6de4e196f23403f999d5272dfdaf8f`
- `proof-core/.lake/build/bin/odeverify`: `cd9c1a073189e418beb6add24d96913783425c4ed35910a40c311d43039579bd`
- `proof-core/.lake/build/bin/odeprove`: `a090c28945f7688d5c90d093fd8c929a5daba72185fc0fe8161700cc44f68bf4`
- `proof-core/verify2-rs/target/release/ode-verify2`: `37a9ca1008258eafa518c092f57ce4117328d844fe8bdf9d880ae63d1013e47c`
- `paper/EXPERIMENTS/experience/v5-ode2/claude-haiku-5.5.json`: `fe1004542423ddaf490c2ce83f4003537910a7f2b03f5381a04e2e9401d1c9b6`
- `paper/EXPERIMENTS/experience/v5-ode2/gpt-6.2-astra.json`: `dc9eed9e169ebb99f9985177bc2ff57809c34267c95905834cf316a97b6f7cc3`
- `paper/EXPERIMENTS/experience/v5-ode2/gpt-6.2-sol.json`: `32550faca250bfcbf43bc06d16c3589fb068628e660a9e30c88457c57fbd77a0`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals.json`: `0e960b941ac20ed32fb70dabd79480f5021363827c5a10d3be651f65406b193a`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals_spec.ode`: `241f2576477a436e9f40f4bd2f64734ccd61146191b68e5384eee68773732662`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals_native.c`: `ac4d19ea49736cfc52d98488eed27a2f135d36fb8407bf3e8ce91bde7e1c4c86`
- `paper/EXPERIMENTS/tasks/x25519.json`: `a0bed3df97e5f5a709663748e2dc4947affa8203d304efcccd1c688dc6a0a806`
- `paper/EXPERIMENTS/tasks/x25519_spec.ode`: `cbd452079d0e94593ddc62615d3ff4a740e48999516a6f80c4c7c20346a7e527`
- `paper/EXPERIMENTS/tasks/x25519_native.c`: `150b19b888d6e457054cc3437fc003d6d2a8f553c0d4286478d324a2283094b7`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode.json`: `32cbf836c917613387a6309f9734d4a32abe7d8a4a259c4b84badd63971d5718`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_spec.ode`: `589607d385ea0651146c3c794bb5fa0ff169a6861867d0f1c2897902f19897fe`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_native.c`: `0bde7c3fac0d5fd9a81bd73d50d317baa57602223730220745a251e5d6755b9b`
