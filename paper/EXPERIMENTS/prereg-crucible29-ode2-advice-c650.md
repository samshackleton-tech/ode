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
Temperature 0.2, 32,768 response tokens, 12 workers, $45 suite spending
allowance. Do not run live before the diagnostics and prompt digests are
pinned in Git and the six native reference controls have run.
