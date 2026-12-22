# Can the live states be chosen inside an object proof?

Base `bfcb50f`. The [four equations](results-live-states.md) allow a
supplier to set aside states that cannot arise. Try to carry this
evidence in an ordinary proof section, without a new declaration, a
machine operation for the map or an assumption about the encoding in
Bob's caller.

## Order before suppliers

Keep [Carol's order](prereg-session-caller.md): XOR of three bytes as
full words, C ABI, 32 bytes of stack, no argument showing in the trace.
Keep the ordered calls `start(a)`, `feed(s,b)`, `feed(t,c)` and
`readout(u)`. Choose one library for the whole session. Bob also wants
the right running XOR on **every nonempty message**, not the stronger
guarantee covering every storage value.

Make a distinct experimental order for the operations. Replace the
bound of 256 on storage by 65,536 at **all** uses: the results of start
and feed, and the first argument of feed and readout. All other bounds,
roles, local mathematical names, definition parameters, trace and stack
obligations stay as in the [byte experiment](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/session_order.py). This
still requires a machine service on every in-range argument. It does
not require every state to have a meaning as a checksum.

Use the instruction bytes, relocations, local client contract and raw
caller records of the [frozen objects](results-session-caller.md),
without recompiling. The wider declarations require a fresh proof of
the conditional judgment. Do not rely on a verdict for the byte order
or change the earlier artifacts. Try to prove that the same header-only
records work for arbitrary mathematical bodies on both targets.

## What the evidence must say

Try one family of maps, not a complete language for maps. The supplier
chooses a positive integer `k` no larger than 65,536. Write `P(z)` below
for the **expression** `z % k` with that literal in the proof. No new
function is called or defined. Require the following facts at entry
with the original argument bindings:

    start:  A    answer(initial(x))             == x
            B    P(initial(x))                  == initial(x)
    feed:   C    answer(absorb(P(s), b))        == answer(P(s)) ^ b
            D    P(absorb(P(s), b))             == absorb(P(s), b)

Check the same choice throughout. Use the existing `check 0` mechanism
and the [ordinary entry theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/EntryFacts.lean). Derive every needed
value and bound from the verified operations. Prove a positive decision
entails the running law about actual calls in one placed world. Supply
the premise of Bob's proof and erase the local definitions from the
external guarantee. Try to conclude agreement on all replies across
storage bounds and targets without assuming that a switch is permitted.
Do not use a test message or the correctness of the three-byte result
as the premise of the library law.

## Gate and tests

Publish and compare the wider caller, proofs and recognition procedure
**before** writing any new supplier code, operation bodies or proof
records. Keep the [earlier readers](results-entry-laws.md) fixed. As
before, Carol supplies an architecture, her own contract ID and one
object. Require both ordinary verifiers with proof cache off and get
the evidence only from that object's `.ode.proof`. Check signatures,
coverage, bindings, caller and physical placement. Allow supplier sizes
to vary with the ordinary 16-byte alignment of the assembler. Distinguish
an absent obligation from a failed replay or a proof of wrong behavior.

After the gate, try an ordinary library and one for which the distinction
matters: aim for a second reachable encoding of a checksum and an
in-range state where the all-state law fails. Prove the distinction if
possible. Compare with identity and restart from readout. Let each
producer see the commission and its own work, never the caller's code
or proof. Assemble only from objects. Compare costs in evidence bytes
and instructions for the same operations with and without the four
facts. Try a mismatch of maps, missing facts, wrong assumptions,
changed deductions and a changed binding. Check actual reader inputs,
repeat on both hosts and try isolated changes to the new proofs.

Report separately any limits of the chosen map family, ordinary rules
or proof search. No change to the language, installation, verifier rules,
contract identity, machine or trace semantics. No live model calls,
timing or native execution of supplier code.
