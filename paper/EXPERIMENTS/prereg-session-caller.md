# Can Bob prove a machine caller without choosing a state encoding?

Base `85a4ee5` plus the [library choice study](results-library-choice.md)
through `a870141`. A [scalar caller](results-delivery.md) used a promise
about one operation. A [session](results-session-delivery.md) used a
mathematical client and separate machine operations. Ask for both at
once: a compiled client, several operations, one library for the whole
session, and an ordinary audit of the completed library.

## Carol's order

Take three bytes as full words. Return their bitwise XOR. Use the C ABI
on x86-64 and AArch64. Keep all three arguments out of the instruction
and address trace. The stack allowance is 32 bytes, excluding the entry
return slot. Choose the following canonical text before any code, ID
`ejzvjlh4x5fsyg63eghg42yezyy3brnxoun2nopcdvpt7uzqwroq`:

```ocl
spec fn f0(a0: nat, a1: nat, a2: nat) -> nat
{
    a0 ^ a1 ^ a2
}

contract (a0: u64<0..256>, a1: u64<0..256>, a2: u64<0..256>) -> u64<0..256> {
    ensures result == f0(a0, a1, a2)
    stack(32)
}
```

## Bob's commission

Bob chooses one implementation of the following three operations. A
session begins **with the first byte**, so even initialization has an
argument. The client owns a live byte, passed by value, and passes it
only to the selected operations. The result of each operation is a byte.
Use the ordinary C argument and result registers, byte values in full
words, no stack below the entry pointer, no buffer arguments, and no
argument affecting the trace. Bob may assume only the register
preservation required by the ABI.

The supplier establishes one relation R between storage and checksum,
for all bytes, with these laws:

    start(x) returns s                 R(s, x)
    feed(s, b), given R(s, x)          returns t with R(t, x XOR b)
    readout(s), given R(s, x)          returns x

Bob promises this particular sequence of calls to the one library:

    s = start(a)
    s = feed(s, b)
    s = feed(s, c)
    return readout(s)

Bob must prove that this computes Carol's result before receiving
code, definitions or evidence for the operations. There is no promise
that feeding a state to another implementation works. The promise is
about the choice of operations in the assembled program, not about who
wrote them or which source files they came from.

## A way to test it with today's verifier

Keep the three mathematical operations as parameters. In the laboratory
use three ordinary scalar definitions of arities one, two and one. Fix
their names, parameters and positions, but quantify over their expression
bodies in Lean. Let the local contract of Bob's routine return the exact
composition above. Try to prove the existing open verdict for the actual
decoded caller, with one fixed proof per target, **for all those bodies**.
Separately show why the relation turns that composition into the desired
XOR. A proof about empty input domains or impossible promises will not do.

The ordinary external contract must not depend on which definitions
are eventually supplied. Test an explicit cost: give the supplier one
extra function, the exported entry, consisting of a direct tail jump to
Bob's routine. Its role is to prove the equation between the result of
that composition and Carol's formula. It may use the contract of Bob's
routine but not his code. The intended order of verification is the three
operations, Bob's routine, then the jump. There is no recursive premise.

## Order and controls

1. Freeze Bob's `.ode`, relocatable unit, four direct call sites, decoded
   instructions and complete local proof. Match the actual code to the
   theorem on each target. Check changed bindings, wrong order or missing
   services, and altered evidence. Publish and compare the frozen digests
   before writing any supplier. No stand-in role implementation.
2. Only then try two different encodings. Each supplier receives the
   order, local interfaces and abstract call expression, not Bob's code
   or proof. Check the common interpretation and the ordinary conditional
   judgments. No change to the frozen caller. Record any limit instead
   of weakening the agreement.
3. Combine only the objects. Preserve all instruction bytes and proof
   sections, account for every symbol and relocation, and verify the
   resulting library using only the receipt tools, both ordinary
   verifiers and the independently chosen ID. Separately check the
   mathematical link between the actual decoded judgments, selections
   and the joint agreement. Distinguish a wrong computation from a
   failure to establish the chosen binding. Try incompatible choices,
   wrong IDs, a redirected call and damaged proof bytes.
4. Test only complete positive libraries on matching processors after
   both audits and binding checks. Use the full byte domain if practical.
   No performance measurements. Compare hosts and isolate changes to
   statements and proofs.

All units with proof records carry them in `.ode.proof`. An intermediate
unit with missing callees, including the local client, is **not** a
standalone release. Require a full audit to reject it. Use only local
names for the roles inside this one composition; only the final export
has the commissioned contract ID. No new syntax, formats, verification
rules, production imports or linker claims. No proof search on receipt,
no live model run and no inputs from the blocked delay commission.
