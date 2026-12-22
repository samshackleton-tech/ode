# When may two bounds differ?

Base `6c505fb`. In the [wide experiment](results-wide-proof.md), Stamp's
start proof used 511 and its feed proof used 512 in one control. Each
fact held. The prescribed test asked for the same divisor and gave
**no proof found**. Stamp gave the right replies. Can we establish
the agreement from those facts alone, without looking inside Stamp?

## What the premises say

Keep one library per session. Use the [same four facts](prereg-wide-proof.md),
but distinguish the two maps. Ask for A and B with `P` at start, C and
D with `Q` at feed. A does not mention a map.

    A    read(start(x))         = x
    B    P(start(x))            = start(x)
    C    read(feed(Q(s), b))    = read(Q(s)) XOR b
    D    Q(feed(Q(s), b))       = feed(Q(s), b)

The desired result is the right reply on **every nonempty message**.
First ask whether it suffices that every state kept by `P` is kept by
`Q`. Try this even with [partial operations](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LiveStates.lean), where a
missing reply must not pass for a correct one.

For the sharp bounds use total deterministic byte operations and `n`
storage values, numbered from zero. Set `P(s) = s % j` and `Q(s) = s % k`,
where `j` and `k` are each between 256 and `n` inclusive. Prove or correct
these predictions about **all** libraries meeting the four facts:

1. The facts alone suffice exactly when `j ≤ k`.
2. Add correct replies to every three-byte message. The premises now
   suffice exactly when `j ≤ k` or at most one state lies outside the
   segment covered by C and D, `n ≤ k + 1`.

Keep the second question separate. No application result or sample is
allowed in the first proof. Try to sharpen the second: can triples
ending in zero suffice? If `j = n = k + 1`, must any sufficient set of
observations of complete messages include a message beginning with
each possible ordered pair of bytes? Seek witnesses even against
adaptive choice of observations. Independently enumerate total one-bit
tables on two, three and four states and all corresponding bounds of
at least two. Compare the equations with exploration of reachable
state and checksum pairs.

## Objects

Use the [fixed procedure](results-wide-receipt.md) as it is. Try to
prove in Lean that the independently selected entry assertions with
`j ≤ k` give the running agreement on actual calls, and discharge Bob's
caller proof. Apply this separate argument to the original Stamp
control on both targets. Keep the ordinary application verdict, the
fixed decision and the additional proof distinct. Publish and compare
the general result and the Stamp application before producing a new
library.

Then seek an object in the other direction. Aim for `j = 257` and
`k = 256`, the same two bounds as the Low control. Can all four facts
and the ordinary application be **shown** while a pair of zeros gets
one? Try the very same raw records. If more deductions are needed,
report them separately. A failure to find a proof does not answer the
question. A negative conclusion about a library needs evidence from
its verified operations.

Keep the wider caller objects, contract ID, targets, roles, placement
rules and all earlier readers fixed. Give a new producer only its own
work, the order and tools. Assemble only from objects. Obtain evidence
only from the same object's `.ode.proof`. Require the two ordinary
verifiers with the proof cache off. Compare their inputs and the fixed
reader's. Repeat on both hosts, change individual premises and replay
the originals. No installation or rule changes, new contract syntax,
live models, timing or native execution of library code.
