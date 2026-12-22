# A wider promise for the same caller

Bob's program holds a running checksum between calls to a library.
Start takes the first byte. Feed adds a byte to the message. Readout
gives the XOR of the bytes so far. The [previous library](results-entry-laws.md)
passed one byte of storage back and forth. Now give the supplier room
for **65,536** storage values, still in one register. How can Bob prove
his program before he knows which of those states can arise?

Here is the whole computation Carol ordered. The three input bytes and
the answer still have to fit in the range 0 through 255.

    s = start(a)
    t = feed(s, b)
    u = feed(t, c)
    return readout(u)

Bob wants two guarantees. The application must give Carol the XOR of
three bytes. And the library must meet the running agreement for **any
nonempty message**. That second promise is stronger than the first.

## Bob's part

We took the two [original client objects](results-session-caller.md).
Only four bounds in their declarations changed: the results of start
and feed, and the storage arguments of feed and readout. There was no
recompilation. The instruction bytes, all four relocations, the local
client contract and its proof record are identical to the originals.
The earlier verdict does not cover the wider assumptions.

The [new conditional proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/WideCaller.lean) works on both targets for
arbitrary definitions of the three operations. Given the three
services, every complete execution from a legal entry in the model
has the [ordered calls](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/WideSession.lean) above. The proof follows
the whole word from each call, not a value truncated to one byte.
Even testing every answer could miss an exchange of `b` and `c`.

Suppose the supplier keeps its promises. Relate each storage value
that actually arises to the XOR so far. That interpretation suffices
to conclude that Bob's routine gives Carol her three-byte result.
[The agreement](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/WideProof.lean) used here gives no formula for storing
a checksum. It also says nothing about which proof the supplier must
use. The earlier, stronger law covering all states would suffice too.

## Carol's part

We [chose](prereg-wide-proof.md) one family of maps for the evidence.
The supplier can write `z % k`, the remainder on division of `z` by a
positive literal `k` no larger than 65,536. This expression appears
only in the proof. Bob never applies it. Write `P(z)` here to make the
[four obligations](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/WideOrder.lean) easier to read. The library defines
`initial`, `absorb` and `answer` as the mathematical results of its
three operations.

    start:  A    answer(initial(x))          == x
            B    P(initial(x))               == initial(x)
    feed:   C    answer(absorb(P(s), b))     == answer(P(s)) ^ b
            D    P(absorb(P(s), b))          == absorb(P(s), b)

The [reader](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/wide/accept.py) takes a target, the external contract ID
Carol chose and one object. It requires both ordinary verifiers to
establish the application contract. Its only source of evidence is
the same object's `.ode.proof` section. It checks the definition
signatures, caller bytes, symbols, padding and all five relocations.
Operation sizes may vary. Each function starts on a 16-byte boundary.

The [decision](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/WideReceipt.lean) checks the decoded declarations,
placement, coverage of proof sections and complete verdict. It looks
for all four facts at the specified entries with the original argument
bindings. It takes candidates for `k` only from the supplied facts. One
choice must work throughout. No proof search or test input is required.

The [receipt theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/WideSound.lean) has two cases:

* **shown** for the running checksum. The verified operations alone
  establish the agreement. This supplies the missing premise of Bob's
  [caller proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/WideFreeze.lean). Two libraries meeting the agreement
  give the same replies on complete messages, even at different storage
  bounds or on different targets. This is not permission to change
  libraries in the middle of a session.
* **no proof found** for the running checksum. The prescribed set of
  entry facts is absent. This is not a proof of a wrong reply.

Both cases give the application guarantee. At the specified placement
and entry states, all 16,777,216 triples have a complete execution in the
model. All such executions return the right result and give the same
address trace for that application. A mismatch of contracts, a failed
replay or a different binding stops the procedure before either case.

## Where a remainder falls short

This map keeps exactly the values below `k`. The [proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/WideFacts.lean)
shows that the four facts say precisely that readout gives a valid
interpretation on that whole initial segment. It uses the actual results
of the [three services](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LawCalls.lean) at every argument, including
those Bob never passes. They must all give values in range. Their
behavior need not implement a running checksum outside the segment.

At least 256 values must fit below `k`: the readout distinguishes all
first bytes. If a broken state lies below one that Bob can reach, no
choice of `k` can set it aside. A more general [map](results-live-states.md)
might work. We make no claim that a proof exists for every correct
library under this test.

## Before a new supplier

This fixes the [two caller objects](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/wide/caller.py) and the procedure
before the supplier trials. Each caller is 1,488 bytes. The proof
section grew by eight bytes because four occurrences of `256` became
`65536`. The caller still has the single 11-byte record `for client`
with a final LF and no deductions. These are SHA-256 digests:

```text
x86-64   98024068685c647c129fdbe72eac57b813a9f70202298182c250241b721728df
AArch64  b14f87e3dcd2a4c18387dbf96809c0b9387cba024c0f68f435b74198e04ba338
section  956ead88e45bdde309b5f727b0d9f2fcfa95a7a885fae92863b9bb1232645be0
```

Both hosts reproduced the callers. Each target stopped 21 changes,
including the original role declarations. The receipt tools on both
hosts stopped all eight earlier applications at the narrower contracts
and stopped the two callers alone as incomplete. A fresh build on
Linux x86-64 and Apple silicon reproduced each host's decision engine
byte for byte. No supplier code ran.

One control changed the jump to the other target's instruction in the
recognition test. The first proof still passed: the jump theorem
needed only a transfer to the same destination. We added an explicit
conclusion identifying the exact instruction for the selected target.
That change now breaks the proof. All 125 isolated changes to the
final arguments failed at the intended steps. Restoring the originals
restored the results. The 26 new axiom reports use only standard axioms.

Carol relies on the readers, tables, decoders and comparisons for the
correspondence between object bytes and the decoded jobs. She relies
on her installed tools for performing and reporting the checks. The
additional decision has a Lean proof, not two implementations. These
are results about the machine models, not a general linker or a proof
about hardware. Neither ordinary verifier changed.

## Reproduction

Use the [original caller files and prerequisites](results-session-caller.md#reproduction)
in `callers` and a fresh output directory. From the repository root:

```sh
set -e
export ODE_PROOF_CACHE=0
(
  cd proof-core
  for m in OneAnswer EntryFacts LawOrder LawReading LawCalls LawLibrary \
           LiveStates LiveReach WideOrder WideCaller WideSession WideFacts WideProof
  do
    lake env lean -R ../paper/EXPERIMENTS -o ".lake/build/lib/lean/$m.olean" \
      "../paper/EXPERIMENTS/$m.lean"
  done
)
python3 -IB paper/EXPERIMENTS/wide/caller.py callers wide-callers
```

For receipt, build the two [ordinary verifiers](results-answer-receipt.md#reproduction).
The following command builds the additional engine and checks its
soundness proof. The decision engine does not link the caller proof
or the module proving its own soundness.

```sh
set -e
(
  cd proof-core
  lake -d ../paper/EXPERIMENTS/wide build
)
```

The recipient needs neither the caller build nor the suppliers' tools.
A complete delivery under the new order is a separate experiment.
