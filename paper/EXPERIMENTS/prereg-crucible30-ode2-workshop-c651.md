# Crucible 30: does a persistent workshop help a cOder finish?

A cOder may know how to implement most of the functions in a program but
still be unable to finish it in five complete-file replies. Does a private
working file, local edits and cOder-directed feedback make the difference?
This is a test of that whole workflow, not of a single prompt or tool.

## Comparison chosen before implementation

Start both sessions from the task, **not** a previous candidate. Use the
same three frozen contracts as Crucible 27 (Huffman literals, X25519,
Zstandard frame decode), x86-64 and ARM64, Astra and Sol at medium effort
and Haiku at low effort. In each combination run both note conditions:
inline and the same optional index with up to three note requests. Pair by
all four factors, giving 36 pairs and 72 fresh sessions. The control runs
alongside the treatment on the same revision. We do not compare success
rates to the single-edit studies.

- **Batch:** the existing loop. Give a complete file, get a result, return
  another complete file if necessary. At most five submissions.
- **Workshop:** the cOder owns a persistent source file. It may write it,
  append or replace lines, inspect the file and generated code, probe a
  function, or ask for a helper proof before submitting the whole program.
  It can submit directly. A single response may edit and request a tool.
  At most 20 non-load turns, including at most five whole submissions.
  The cOder decides how to use those opportunities.

Give both sessions the same specification, Quickstart, target table, note
access, task modules, compiler, proof rules, per-query settings and native
cases. Start each with its own empty proof cache. No shared sessions or
cross-session proof reuse. Keep the latest source and feedback visible;
allow incremental work without asking for the file again. The workshop
may use only fixed actions on the working file. No shell, arbitrary paths,
reference implementation, customer test feedback or other session's work.
No automatic synthesis of helpers, new proof rules, teams of cOders or
caller proofs against absent implementations in this experiment.

Submit the two members consecutively, counterbalancing which is queued
first. Report actual starts separately. Keep the same 32,768-token ceiling
per reply and 12 generation slots. No hedges, optimization rounds or
wall-clock cutoff for local work. Limit admission to the next model call
by cumulative session spend: $2.50 for Astra, $0.90 for Sol and $0.06 for
Haiku, in **both** workflows. These allowances cover the observed range of
five-round costs in Crucibles 25–27. A reply already in flight counts at
its full cost and gets evaluated. Charge note requests too. The suite
stops admitting calls at $100. Report overshoots, API losses, budget stops,
invalid actions, empty workspaces and sessions that never submit. No
selective reruns or changing the tasks after seeing outcomes.

## How to decide

**Primary outcome: a complete passing program per assigned session.** The
same entry must pack for the target C ABI, meet the independently chosen
contract ID with full code coverage, pass both the Lean and Rust verifiers
on the actual object with its embedded proof, and pass the native cases.
Stop at the first strict pass. A helper proof, a successful compilation or
a concrete probe earns no credit here. Keep all 36 pairs in the denominator.

Report the four counts: both pass, batch only, workshop only, neither.
The difference between the two exclusive counts is the net gain. Show the
individual pairs, splits by task, target, model and note assignment, and
how many distinct task/target combinations each workflow solves. The same
three problems occur many times; do not treat the pairs as 36 independent
problems. Show results including all losses and separately for pairs with
no infrastructure failure. Actual note reads and tool choices follow
assignment and must not be used to select the winning arm.

**What it costs:** report total model cost, cost per strict pass including
failed attempts, API and tool time, local proof effort, queueing and wall
time. Also show strict passes achieved within each nominal session allowance
before any overrun, and after each of the first five submissions. More
passes purchased only by more spending are a tradeoff, not evidence of a
more efficient workflow.

**Why it worked or failed:** count sessions that used targeted edits or
helper checks and those that got past a failed whole submission. Examine
whether previously completed function proofs are reused, changed or lost,
using primary proof records, source changes and cache hits. Neither a new
error message nor a secondary probe establishes that a function has been
proved. If the workshop rarely gets used, distinguish that from evidence
that local engineering cannot help.

A convincing result means more **finished** programs at comparable cost,
with gains across different challenges rather than one lucky pair. A tie
at substantially lower cost is an efficiency result. More local progress
alone is not a breakthrough. No score threshold settles the interpretation.
If results are promising, test transfer to fresh tasks before generalizing.
The prepared checkout must reproduce the registered inputs and pass six
fresh dual-verifier and native reference controls before live generation.
