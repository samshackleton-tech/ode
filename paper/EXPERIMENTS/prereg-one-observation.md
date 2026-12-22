# Does one extra answer certify a new library?

Base `4aca07b`. Keep the [frozen caller](results-session-caller.md),
its byte domain and call order, Carol's XOR contract and the bindings
of the [first delivery](results-session-link.md). The first experiment
matched each operation to a known program. Ask whether Carol can now
check the joint law of a library she has never seen, without a list of
permitted operation bodies, instructions, proofs or encodings.

## Prediction

The three mathematical operations are deterministic where defined.
Start consumes the first byte. The only storage carried from one call
to the next is one byte. Every argument and reply is a byte. Assume that
for **every** triple there are the following steps and result:

    s = start(a)
    t = feed(s, b)
    u = feed(t, c)
    readout(u) = a XOR b XOR c

Do not assume any storage interpretation. Try to prove that all three
operations must then be total, that start and readout are inverses, and
that there is a single byte k such that

    readout(feed(s, b)) = readout(s) XOR b XOR k

The prediction is that two feeds cancel k. One more answer, after just
one feed, should give k exactly:

    readout(feed(start(0), 0))

Test whether zero here is necessary and sufficient for one relation
satisfying the [session laws](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SessionMeaning.lean) for every length.
Prove or refute the claim for deterministic partial operations as well
as total functions. Check whether the byte limit matters by allowing
one extra storage value. Independently enumerate the corresponding
one-bit cases at two and three storage values. Distinguish a failure of
totality from a wrong answer. Isolate changes to the proof and the
finite calculations.

## From operations to objects

Derive the triple premise from the existing machine judgments rather
than postulating it for the actual library. Keep the three role names,
contracts, expression parameters and positions fixed, the exact caller
and the exported direct jump. Vary the mathematical bodies, operation
code and supplier evidence. Use the actual verification order, complete
ordinary verdict, placement and [record of arguments](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SessionProtocol.lean).
No premise granting the joint law, no table of accepted suppliers in the
new criterion, and no circular appeal to correctness for other lengths.

Use one evaluation of the two-byte specification expression from the
object, not an extra machine entry or a native test. Use the existing
`evalSpec` semantics. Distinguish a missing evaluation from a nonzero
result; do not presume that a fixed evaluation budget is complete.
Seek a proof that this observation always has a value under the stated
premises. Confirm the two original choices on both targets. Separate
qualification of a whole collection from matching a particular selection
and from permission to switch implementations.

Publish and compare the general argument and receipt procedure **before**
writing further suppliers. Only then try another correct encoding, and
try to build a contrary library whose updates introduce a cancelling
error. Use separate producer inputs without caller code or proof. Keep
the original client and its records exactly. Assemble from objects only;
require full audits with both verifiers, caches off, the original ID and
complete instruction, symbol and relocation correspondence. Try changes
to definitions, bindings, assumptions and evidence. If the ordinary
verifiers cannot accept a proposed example, record that limit separately
from the mathematics. No proof search on receipt. All proofs supplied
in `.ode.proof`. No new syntax, production mechanism, acceptance rule,
machine or trace semantics, native execution, timing or live model run.
