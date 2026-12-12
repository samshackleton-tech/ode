# What does `shown` establish?

Bob, an auditor, has an object, a proof and a contract he chose independently. **Did the verifiers accept the proof?** The verdict `shown` says they did, for the instructions and contract in the decoded statement. **Why does acceptance imply that the instructions meet the contract?** That takes a soundness argument.

## Replay a proof

From the repository root, build both verifiers and check the Lean proofs. The last command should report `OK` with both tests run.

```sh
(cd proof-core && lake build)
cargo build --locked --release --manifest-path proof-core/verify2-rs/Cargo.toml
python3 proof-core/test_sound.py
```

Use the [Quickstart](../docs/QUICKSTART.md) to make an example or the [auditor’s guide](../docs/ODE-FOR-AUDITORS.md) to check a delivered object. With `--verifier both`, Lean and [Rust](verify2-rs/src/main.rs) independently check the same statement and proof records. The [prover](prove.py) takes no part in replay.

## Read a proof item

Given `x ≥ 0` and `y ≥ 0`, prove `x + y ≥ 0` by denying the goal and deriving a contradiction:

```text
r 0 1
r 0 0 1
r -1 -1 -1
s 0 1 1 1 1
s 2 1 3 1 1
q
```

Each `r` gives the constant and coefficients of a quantity at least zero. Row 0, `r 0 1`, means `x ≥ 0`: the final zero for `y` is omitted. Rows 0 and 1 must be facts available here. Row 2 is the negated goal: `-1 - x - y ≥ 0`.

Read `s 0 1 1 1 1` as “take row 0 once and row 1 once, add and divide by 1.” That makes row 3. Adding rows 2 and 3 gives `-1 ≥ 0`. The `q` ends the refutation. Row numbers start afresh for each item.

Inspect a real deduction with `python3 lang/ode_tool.py advise FILE.o --proof FILE.proof --line N`. The [case view](../paper/EXPERIMENTS/results-proof-cases.md) distinguishes following a case from proving that some input takes it.

## Check why acceptance suffices

Start with the two premises and conclusion of `verify_all_sound` in [SoundTop.lean](SoundTop.lean):

* The program under each name has the instructions in the statement and fits in memory (`Linked`).
* The verifier accepts all the functions ([verdictAll](Core.lean)). An ordinary call uses a contract checked earlier. Direct recursion requires a decreasing measure.
* Each function therefore satisfies its contract ([Meets](Contract.lean)).

Take an entry state in which the program is loaded, writable regions are clear of its bytes and the caller meets the preconditions. Execution returns, accesses only permitted memory and satisfies the postcondition. The caller must still establish that such a state exists.

A separate theorem, `verify_all_trace`, compares two such entries. If they agree on what the trace may depend on, both runs give the same sequence of instruction and memory addresses. [Arithmetic.lean](Arithmetic.lean) proves the refutation rule. [test_sound.py](test_sound.py) checks the main statements and their axiom dependencies.

## What remains outside the theorem?

The Lean proof concerns the verifier’s rules, not its input readers or compiled executable. Both implementations share the [object audit](../lang/ode_audit.py) and [translation to a statement](statement.py). Bob relies on those for the connection to the bytes and contract text. He must check that the definitions express his intent, are defined on the right domains and use the declared argument and result types. The statement omits those types on `spec fn` definitions.

For execution on a processor, check the [machine model](Machine.lean), target, ABI and required features. The linker and loader must preserve the code, data and call targets. The [Language Report](../paper/ODE.pdf) describes the object boundary and the evidence for the model.

*Ode stands for Object Derivation & Evidence.*
