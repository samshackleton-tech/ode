# Crucible 29: what does a repair suggestion add to the facts?

A prover can report the exact question it reached without knowing which
program the cOder should write. This study asks whether an automatically
generated recommendation helps when the cOder already has the evidence.
It tests these particular suggestions, not the general ability of software
to give advice.

## Intervention

Each pair receives the same failing source, factual report, specification,
contract, Quickstart, target instructions, effort and access to notes. One
fresh session sees `facts`. The other sees **those same bytes** followed by
one `hint:` line. The suite records the exact sentence and both digests.
The harness checks the append, not just the two hashes. No session sees a
label, earlier conversation, later attempt or another session's response.

We replay the original failing code with the cache off on `6ea28e2`, check
its function and program counter, and use the primary diagnostic, including
the measured search limit where applicable. Strip the existing hint and
omit secondary probes. A sampled question is not evidence of a missing
fact. Give both arms the same rule information about buffer inputs,
addressing and exact arithmetic where relevant. This is not a comparison
between an opaque error and a full explanation.

The added lines are excerpts of earlier tool diagnostics, not solutions
written by the reviewer after reading the successful edits. For held calls,
condition tests, range checks and arithmetic, use the action portion of
the archived tool hint. For local buffers use the same two-option sentence
from the Crucible 28 `decode` report, including the option to pass scalars.
Keep its rule about contracted producers in both reports. The advice arm
therefore repeats part of that explanation. In particular, the study does
not turn one alternative into an order to replace the algorithm.

## Starting programs and sites

We retain the eight files from Crucible 28 and add four distinct files.
The table states what each repair should establish. The suite identifies
source rounds, targets, function names, offsets and digests. The cases were
selected for coverage, not sampled from a population.

| Case | Task, target | Duty to follow |
| --- | --- | --- |
| words | X25519, ARM64 | Establish the first residual at ladder entry, linking the decoded input words. |
| weights | Huffman, x86-64 | Establish the tree result after the span check, including the last weight. |
| plus | X25519, x86-64 | Establish the fixed local operands used by the ladder addition. |
| decode | X25519, ARM64 | Establish the inputs to the local addition in decoding. |
| scan | Huffman, ARM64 | Prove the inner symbol lookup and its recursive equation. |
| table | Huffman, ARM64 | Establish the next symbol at the outer output-prefix step. |
| copy | Frame, x86-64 | Establish the output prefix from the parsed header and block position. |
| payload | Frame, ARM64 | Establish the zero-output prefix on the invalid-header path. |
| mul | X25519, x86-64 | Establish the local accumulator and power inputs at the call in the multiply loop. |
| rank | Huffman, ARM64 | Establish the range needed for the exact rank increment. |
| packed | Huffman, x86-64 | Show that the packed weight read stays inside the input. |
| raw | Frame, x86-64 | Establish the `start` bound on entry to the fallback byte loop. |

## How we will judge it

For each of 36 case/model pairs, give each session one submission. Review
source changes and outcomes under random neutral letters and shuffled pair
numbers before revealing assignments. The original reports and model names
are absent from the grading view. An edit or comment could still suggest
which treatment it received. Lock the 72 decisions and reasons before
opening the key. Use the same primary site categories as Crucible 28:

- **Advanced:** a targeted edit preserved and discharged the duty. Require
  evidence from the primary proof, not just a different message. A helper
  boundary may move if the corresponding duty is still clear and proved.
- **Repeated:** the same obstacle remains.
- **Blocked:** an earlier failure or ambiguous evidence prevents a verdict
  on the site. A sampled question alone does not prove progress.
- **Replaced:** the original duty disappeared or was weakened. For a
  deleted call, also inspect whether the replacement achieves the original
  enclosing function's contract. Report that separately so the local score
  does not reward retaining a bad design or punish a successful redesign.
- **Missing:** no submission. Report incomplete pairs, both with and without
  counting missing responses as no progress. Do not substitute new trials.

Report both-arm, facts-only, advice-only and neither counts for local progress
and separately for strict whole-program passes. A pass requires both
verifiers on the chosen contract and the native cases. Examine whether the
edit follows the suggestion, including counterexamples in either direction.
Report each file, the eight returning versus four additional cases, edit
size, proof stops, query effort, API and tool time, loads and cost. Treat
reads as choices after assignment, not a control variable. The same eight
files across two studies do not create another eight independent examples.
No numerical threshold decides the interpretation.

## Assignment and resources

Use Astra and Sol at medium effort and Haiku at low effort. In suite order,
for zero-based case `i` and model `j`, supply notes inline when `i+j` is
even; otherwise give both sessions the same optional index. Submit facts
first if `floor(i/2)+j` is even, advice first otherwise. This balances queue
order and access within model, not provider start time. No optimization
rounds or hedges. Disable the producer proof cache in both sessions.
The harness sends temperature 0.2 to Haiku. It omits that field for both
GPT-6 models, which do not advertise it. Use a 32,768-token response limit,
12 workers and a $45 suite spending allowance. Do not run live before the diagnostics and prompt digests are
pinned in Git and the six native reference controls have run.

## Frozen inputs

[The suite](suites/crucible29-ode2-advice-c650.json) records each file's origin,
function, instruction offset, exact hint and three BLAKE3-256 digests. All
12 replays reached the specified sites. The harness builds the second report
by appending the registered line to the first and checks the result against
the frozen digest. We checked all 36 pairs at the message level: deleting
just that line gives the same messages and the same set of loadable files.
Each treatment has 18 sessions with notes inline and 18 with the index.

The following BLAKE3-256 digests identify the inputs. The submission digest
covers the ordered list of keys `[case, model, target, feedback, experience]`.
The messages digest covers the ordered list of `[key, initial messages,
loadable files or null]`. Both use compact JSON, sorted keys, ASCII escapes
and no final newline.

- `submission`: `312688c11c37e2296e98ca8a0847bfb28411afa95b782bb0603b24040326d933`
- `messages`: `5c38c3ad9662c4683e1aa03c00992c6425d14d2a7887c1f631145b2c4daace26`
- `paper/EXPERIMENTS/suites/crucible29-ode2-advice-c650.json`: `5aea381012e5814de21d3e5d53176d344267e5cffe9dada241b23cdcdfe5d92c`
- `docs/QUICKSTART.md`: `527d9822fee02771f92470e2bd5a6c1bf8249d786601f4815a5e11daf7a163ce`
- `paper/EXPERIMENTS/run_suite.py`: `c627c21236630904af08c070a4af3ea4f08719c63b2b1d2fcd0754213c50c144`
- `proof-core/.lake/build/bin/odeverify`: `949bfa280f2466c9c85904aff85edde63571b154fef1e23cf320453dffe1fcc8`
- `proof-core/.lake/build/bin/odeprove`: `a5b80dd937ace26db065ca5cfcefafeb01c7a5171b18f6ace9edeb64ead767b4`
- `proof-core/verify2-rs/target/release/ode-verify2`: `37a9ca1008258eafa518c092f57ce4117328d844fe8bdf9d880ae63d1013e47c`
- `paper/EXPERIMENTS/experience/v5-ode2/gpt-6.2-astra.json`: `dc9eed9e169ebb99f9985177bc2ff57809c34267c95905834cf316a97b6f7cc3`
- `paper/EXPERIMENTS/experience/v5-ode2/gpt-6.2-sol.json`: `32550faca250bfcbf43bc06d16c3589fb068628e660a9e30c88457c57fbd77a0`
- `paper/EXPERIMENTS/experience/v5-ode2/claude-haiku-5.5.json`: `fe1004542423ddaf490c2ce83f4003537910a7f2b03f5381a04e2e9401d1c9b6`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals_spec.ode`: `241f2576477a436e9f40f4bd2f64734ccd61146191b68e5384eee68773732662`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals_native.c`: `ac4d19ea49736cfc52d98488eed27a2f135d36fb8407bf3e8ce91bde7e1c4c86`
- `paper/EXPERIMENTS/tasks/x25519_spec.ode`: `cbd452079d0e94593ddc62615d3ff4a740e48999516a6f80c4c7c20346a7e527`
- `paper/EXPERIMENTS/tasks/x25519_native.c`: `150b19b888d6e457054cc3437fc003d6d2a8f553c0d4286478d324a2283094b7`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_spec.ode`: `589607d385ea0651146c3c794bb5fa0ff169a6861867d0f1c2897902f19897fe`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_native.c`: `0bde7c3fac0d5fd9a81bd73d50d317baa57602223730220745a251e5d6755b9b`
