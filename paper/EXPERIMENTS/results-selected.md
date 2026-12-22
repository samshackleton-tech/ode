# A caller can import less than the supplier proves

Bob orders one operation: double a number. Alice may implement it directly. Dave may call a helper. Carol must check all the delivered code. Does Bob need to assume a contract for Dave’s helper when he proves his two calls?

**No.** [Selected.close](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Selected.lean) takes a supplier verdict for the entire package and a client verdict conditional on just the selected imports. It establishes execution, trace and result guarantees for the client. It works for lists of functions, not just the doubling example. The supplier’s helper contracts need not occur in the client’s premises.

This is the first part of the [registered test](prereg-helper-boundary.md). We proved the rule before writing the new supplier. The [caller and its proofs](results-contract-first.md) remain fixed.

## What can differ

The [earlier cut](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Substitution.lean) gives a **verifier verdict** for a concatenated job. The list of names and contracts from the first part must be exactly the premises of the second. Both parts share the same mathematical definitions.

The new rule gives a **semantic conclusion**. It does not predict what the verifier will say about a concatenation. Each package must pass in its own order, with its own definitions. For every name the client’s premises resolve, the recipient must find a supplier function of that name with the specified contract record. The order of these imports need not be the supplier’s order.

Both packages must be linked in the same model world and use the same read-only pieces. In particular, `Linked` must identify the actual code under each name. Private helpers remain part of the program world. Leaving them out of a client’s assumptions neither makes their bytes dispensable nor establishes that a physical loader preserved the calls.

## What must cross

Consider two dictionaries that define `f(x)` differently. One returns `x`, the other zero. A decoded contract that says “return `f(x)`” has the same fields in either context. On input 1, returning 1 satisfies just the first reading. This is not a collision of contract IDs. A canonical contract includes the definitions it uses.

[Reading](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Selected.lean) gives two sufficient conditions for using a record across dictionaries. The arrows point in **opposite directions**:

* **After a call:** what the supplier guarantees must imply what the client expects. This is an implication between postconditions on the same entry and return states.
* **Before comparing two runs:** if the client requires a pair of entries to have equal traces, the supplier must cover that pair. This is an implication between entry agreement predicates.

For the second direction, take an argument `x` kept out of the trace except for the permitted expression `f(x)`. A supplier that may disclose only zero must compare inputs 0 and 1. A supplier that may disclose `x` need not. The former can serve the latter’s client, not conversely on the strength of that promise alone. `Examples.direction` proves the distinction using the actual `post` and `traceAgree` predicates. `Reading.trans` shows how the two implications compose.

## Why not a third condition for results?

The verifier can make a second pass to check what a named result may depend on. Its rule only allows that pass to require **more** entry values to be equal. The trace expressions and their argument values stay the same. Consequently the pass compares a subset of the pairs, and the ordinary implication for entry agreement suffices for it too. `Reading.result` proves this without an extra premise from the supplier.

The subset restriction matters. Let the ordinary comparison already require equal `x`. Then it cannot distinguish the two dictionaries by comparing inputs 0 and 1. Dropping that requirement in a second pass would expose the difference. `Examples.subset_matters` constructs those states and proves that the verifier cannot accept the offending result policy.

`provide` uses [verdictFrom_trace_sound](../../proof-core/SoundTop.lean) to obtain one entry, including the stack condition and both passes. A supplier can itself have imports established by the same argument. `close` discharges the conditional client using these entries. The rule does not prove that every entry domain is inhabited. The next test must exhibit legal entries, check actual object bindings and replay the ordinary evidence independently.

## Check the proof

Build `SoundTop`, then run from `proof-core`:

```sh
lake env lean -R ../paper/EXPERIMENTS -o .lake/build/lib/lean/Selected.olean ../paper/EXPERIMENTS/Selected.lean
```

Linux and Apple silicon produced identical compiled modules (SHA-256 `69744a4f890eecf4665f0c2336b4cd0799d9e8aee63cc0339652aa9b1d04a106`). All eight axiom reports used only standard axioms. Twelve separate changes broke the intended proof steps. They included reversing the interpretation, linking the supplier in another world, assuming an extra import, checking an empty supplier list and changing the result pass. The rule is a theorem outside the verifier. It changes neither the logic nor the evidence format.
