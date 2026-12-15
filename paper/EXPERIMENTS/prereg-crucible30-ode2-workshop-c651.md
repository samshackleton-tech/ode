# Crucible 30: does a persistent workshop help a cOder finish?

How long must a customer wait for a complete working library? Compare a
private editable file and cOder-directed tools with complete-file replies.
Time spent thinking, producing source, compiling and finding proofs all
counts. This tests a whole workflow, not a single prompt or tool.

**Amendment before generation.** Replace the submission counts and
per-session spending allowances in the initial design with one common
wall-clock window. No candidate was generated under the first design.

## Comparison

Start both sessions from the task, **not** a previous candidate. Use the
same three frozen contracts as Crucible 27 (Huffman literals, X25519,
Zstandard frame decode), x86-64 and ARM64, Astra and Sol at medium effort
and Haiku at low effort. In each combination run both note conditions:
inline and the same optional index with notes available on demand. Pair by
all four factors, giving 36 pairs and 72 fresh sessions. The control runs
alongside the treatment on the same revision. We do not compare success
rates to the single-edit studies.

- **Batch:** the existing loop. Give a complete file, get a result, return
  another complete file if necessary.
- **Workshop:** the cOder owns a persistent source file. It may write it,
  append or replace lines, inspect the file and generated code, probe a
  function, or ask for a helper proof before submitting the whole program.
  It can submit directly. A single response may edit and request a tool.
  The cOder decides how much to build before each submission.

Give both sessions the same specification, Quickstart, target table, note
access, task modules, compiler, proof rules, per-query settings and native
cases. Start each with its own empty proof cache. No shared sessions or
cross-session proof reuse. Keep the latest source and feedback visible;
allow incremental work without asking for the file again. The workshop
may use only fixed actions on the working file. No shell, arbitrary paths,
reference implementation, customer test feedback or other session's work.
No automatic synthesis of helpers, new proof rules, teams of cOders or
caller proofs against absent implementations in this experiment.

## The clock and the score

Each session has **720 seconds**. In the three most recent comparable
fresh-program runs (Crucibles 25–27), 20 of 22 passes finished within ten
minutes and all 22 within twelve. That sets the scale, not a success quota.
There is no limit on submissions, edits, helper checks or note requests.
Both sessions receive the same window and time reminders on later turns.

Queue the two members together, alternating the first member by parity of
the task, model, target and note indices in suite order. A pair waits for
two seats before either starts. Report actual starts separately. Use a
monotonic clock from the start of each session, before prompt preparation,
until the native test returns success after all required checks. Include
model requests and retries, notes, edits, tool queues, compilation, proof
production, audits, native relay and execution. Exclude shared setup and
waiting for a seat. Use 12 seats, the same 32,768-token limit per reply,
no hedging and no optimization rounds. Run both workflows on the same
machines. These are end-to-end waits, not isolated CPU benchmarks.

**Primary measure: average wait across every assigned session, capped at
720 seconds.** If a library passes at time t, count min(t, 720). If no
library passes, count 720, even if the session failed immediately. Subtract
the Workshop mean from the batch mean to get seconds saved per assignment.
This is also the area between the fractions delivered over time. Do not
compare mean times among successes alone.

**Completion:** count a pass only when the exact entry packs for the target
C ABI, the actual binary with its embedded proof passes both verifiers for
the independently chosen contract with full coverage, and all native cases
pass by the deadline. Record the first such delivery. A helper, compilation
or probe earns no partial credit. Show the cumulative completion curves and
counts at 2, 5, 10 and 12 minutes, and the four paired outcomes at 12 minutes:
both, batch only, Workshop only, neither. Report costs and tool versus API
time separately. The clock deliberately rewards spending less time in any
of these phases. A change to one phase alone is not identified by this study.

Stop admitting model calls when time runs out. Charge any reply already in
flight. Archive a late reply, but do not start another action from it. Allow
an admitted tool action or submission to finish normally. A late pass is
recorded separately and earns no time or completion credit. Do not kill a
local tool, skip verification or relax its proof settings to beat the clock.

There is no per-session dollar budget. Keep a separate suite spending guard
at $225 within the standing experiment budget. It stops admission of further
model calls; outstanding calls can still cost money. Report any intervention
as a disruption to the experiment, not a valid equal-time comparison. Record
API failures, missing replies, malformed edits, empty workspaces and sessions
that never submit. Keep all 36 pairs in the main result. Show pairs free of
infrastructure failures separately. No selective reruns or post-hoc task
changes. Show paired differences by task, target, model and note assignment;
actual note reads and tool choices occur after assignment. Do not count
repeated uses of the three problems as 36 independent problems.

**Why it worked or failed:** count sessions that used targeted edits or
helper checks and those that got past a failed whole submission. Examine
whether previously completed function proofs are reused, changed or lost,
using primary proof records, source changes and cache hits. Neither a new
error message nor a secondary probe establishes that a function has been
proved. If the workshop rarely gets used, distinguish that from evidence
that local engineering cannot help.

A gain in both time and completion across tasks would be strong evidence
in favor of the Workshop. Equal completion with earlier delivery is a real
speed improvement. If timing and completion disagree, report the tradeoff.
Local progress alone is not a breakthrough. No numerical threshold settles
the interpretation. Before generalizing, test transfer to fresh tasks.
The prepared checkout must reproduce the registered inputs and pass six
fresh dual-verifier and native reference controls before live generation.

## Frozen inputs

[The preset](suites/crucible30-ode2-workshop-c651.json) lists the tasks, models and targets
in submission order. Within each combination, inline notes precede the
optional index. Even parity queues batch first, odd parity queues Workshop
first. The session clock, not a count of calls, governs both. Both groups
use the same model-specific settings: the temperature field is 0.2 for
Haiku and omitted for GPT-6. The first dry run stopped before generation:
the preset lacked an explicit zero for optimization rounds. The corrected
preset below disables them as planned. All prompt and tool digests match
the first registration.

The following BLAKE3-256 digests include the harness and the actual tools.
The first covers the ordered list of rows [task ID, model, target, arm,
trial configuration, prompt digest]. Each prompt digest covers [initial
messages, loadable files or null]. Both levels use compact JSON with sorted
keys, ASCII escapes and no final newline. In all 36 pairs we checked the
same task material, apart from the instructions for how to submit it.

- `workshop_inputs`: `83317ead30b8486fddb0e2aae825d0506a7cc79dc2b4b9226a1278b48a8dd59c`
- `paper/EXPERIMENTS/suites/crucible30-ode2-workshop-c651.json`: `048e8db1690706b350cd9bbe4126ad94d38737b710c34c08e6a324dac4e91e77`
- `docs/QUICKSTART.md`: `7a4f29d1c477bf2675cd1912b53538378f754163357501bf7f7965fa514c4186`
- `core/x86.tab`: `4db6fbc7c74ac40971e7f1212484972ef1e4088e1425affa6b97c5600ca46323`
- `arm64/arm64.tab`: `08cb3ee65341f1f1478ac55259f0648716380771011fea77fb4094c8af1bf5f7`
- `paper/EXPERIMENTS/run_suite.py`: `c83f843a2ed154015f7c0a418f7475efaa36c8bc701d7c1c80787615b9f90122`
- `paper/EXPERIMENTS/workshop.py`: `2d5e2eaaab52502d5756ed2144d0a041568bd650f8271ffad0291ae7c5418862`
- `proof-core/.lake/build/bin/odeverify`: `949bfa280f2466c9c85904aff85edde63571b154fef1e23cf320453dffe1fcc8`
- `proof-core/.lake/build/bin/odeprove`: `6bc9550bbc5f87117d9736e4aa9ced114badfcde5e4fc87a399b69e941f79f9d`
- `proof-core/verify2-rs/target/release/ode-verify2`: `37a9ca1008258eafa518c092f57ce4117328d844fe8bdf9d880ae63d1013e47c`
- `paper/EXPERIMENTS/experience/v5-ode2/gpt-6.2-astra.json`: `dc9eed9e169ebb99f9985177bc2ff57809c34267c95905834cf316a97b6f7cc3`
- `paper/EXPERIMENTS/experience/v5-ode2/gpt-6.2-sol.json`: `32550faca250bfcbf43bc06d16c3589fb068628e660a9e30c88457c57fbd77a0`
- `paper/EXPERIMENTS/experience/v5-ode2/claude-haiku-5.5.json`: `fe1004542423ddaf490c2ce83f4003537910a7f2b03f5381a04e2e9401d1c9b6`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals.json`: `0e960b941ac20ed32fb70dabd79480f5021363827c5a10d3be651f65406b193a`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals_spec.ode`: `241f2576477a436e9f40f4bd2f64734ccd61146191b68e5384eee68773732662`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals_native.c`: `ac4d19ea49736cfc52d98488eed27a2f135d36fb8407bf3e8ce91bde7e1c4c86`
- `paper/EXPERIMENTS/tasks/zstd_bits.ode`: `08056953c26e3c7c45df6e0f2ef00d38374c437662ad718d3dbc6fac2070984d`
- `paper/EXPERIMENTS/tasks/zstd_fse.ode`: `61107a077142c6bbee4de9289a184d66aca28c420270c2662ef0b8937011f71a`
- `paper/EXPERIMENTS/tasks/zstd_huff_lib_spec.ode`: `3a2ecad6fa55ee8c78630e54cc9b6fb4b7fa8c50e8eff155e9e5ab85b9264369`
- `paper/EXPERIMENTS/tasks/zstd_huff_lib.ode`: `1c71d9f7db35489238db034f28e07bad447fc649c73a41c45528958e9efa2b2f`
- `paper/EXPERIMENTS/tasks/x25519.json`: `a0bed3df97e5f5a709663748e2dc4947affa8203d304efcccd1c688dc6a0a806`
- `paper/EXPERIMENTS/tasks/x25519_spec.ode`: `cbd452079d0e94593ddc62615d3ff4a740e48999516a6f80c4c7c20346a7e527`
- `paper/EXPERIMENTS/tasks/x25519_native.c`: `150b19b888d6e457054cc3437fc003d6d2a8f553c0d4286478d324a2283094b7`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode.json`: `32cbf836c917613387a6309f9734d4a32abe7d8a4a259c4b84badd63971d5718`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_spec.ode`: `589607d385ea0651146c3c794bb5fa0ff169a6861867d0f1c2897902f19897fe`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_native.c`: `0bde7c3fac0d5fd9a81bd73d50d317baa57602223730220745a251e5d6755b9b`
- `paper/EXPERIMENTS/tasks/zstd_xxh64_spec.ode`: `800a3b26f4a31527d160cbd1fe2c85c7160d58ec2fa6e46a517f0de2e9c62af4`
