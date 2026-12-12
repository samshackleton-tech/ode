# Does a checksum contract need to mention a representation relation?

Base `1aea8fb`. The [readings](accord-readings.md) motivate an offline mathematical experiment in Lean, before any design of Accord syntax. This is not a model trial or a change to the Ode verifier.

## Fix the problem first

A service owns one state. Initialization supplies its starting state. An update takes a state and a byte and produces the next state. A query returns a byte and leaves the state alone. These operations are total and deterministic. The client has exclusive use between calls. Start from zero; the wanted answer is the bitwise XOR of every byte entered so far. Consider every finite input sequence, including the empty one. An answer does not end the sequence.

Compare three descriptions:

1. **Histories.** A query after any such sequence returns its XOR.
2. **One relation.** There exists a single relation between storage and abstract bytes. The initial state represents zero. Updating a state representing `x` with `b` produces a state representing `x XOR b`. Querying a state representing `x` returns `x`.
3. **All storage values.** The initial answer is zero. On every storage value, updating with `b` changes the answer by XOR with `b`.

## Commitments before the run

- First prove the client generically and publish its Lean file and digest before writing concrete supplier code. Test whether 1 and 2 imply one another for arbitrary storage. Try constructing a relation from reachable histories. Derive one-step client rules and a two-implementation argument, including a client that chooses the next input using earlier query results. No supplied representation may enter the client proof.
- Specialize to exactly one byte of storage and try to prove that 3 follows too. Prediction: each byte answer is reached after a single input. With 256 possible states this may force the answer function to be a bijection. If so, results on empty, one- and two-byte inputs should suffice for all lengths. Test sharpness by dropping the two-byte condition. Repeat with one additional bit of storage and seek counterexamples to the stronger conclusions.
- Only after the client freeze, implement the three agreed representations: direct, complement, and cyclic rotation left by one bit. Require a joint proof for each. Prove the client's result over all finite lists. Also check all 27 ways to choose the three operations by origin. Predict eight valid selections, twelve failures at the empty input, seven more at a single byte. Test a correct mixed selection with no joint evidence and with a fresh joint argument. Separately show that evidence about individual pieces is insufficient in general. No origin rule: a correct proof for the exact operations suffices whoever supplied it.
- Test the limits: observe raw storage, let a second writer change it, and transfer live state to another implementation. Keep a failed proof attempt distinct from a mathematical counterexample. Record misses and inspect axiom reports. No new axioms, evaluation shortcuts or changes to proof budgets.

Lean provides the metalanguage, including functions, lists, equality and quantification. The experiment concerns mathematical content, not a claim that a particular logic, grammar, verifier or physical machine implements every feature. It does not address arbitrary effects, the right to read or write real memory, termination of native instructions, or trace equivalence between suppliers.
