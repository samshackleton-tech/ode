# May a return proof use the definition of a value it already holds?

A caller can read the result of a helper correctly, yet have no place in the proof to explain a little arithmetic on it. Changing the spelling of the customer's contract can make the proof go through. That is a poor bargain for the customer, who picked the contract before the code was written.

## Small example

```ode
spec fn elem(x: nat, i: nat) -> nat { x }
fn fill(o: &out [u8; 8], x: trace u64)
    ensures o == le_bytes(8, [elem(x,k) for k in 0..1])
{
    o.u64(0) := x
}
extern "C" fn entry(x: trace u64) -> trace u64
    ensures result == x % 256
    stack(64)
{
    var tmp: [trace u8; 8]
    fill(tmp,x)
    return tmp.u64(0) & 255
}
```

A full-width load here is deliberate. Replacing it by `tmp[0]` poses a separate question about reading a byte from an eight-byte element. This proposal does **not** change memory access.

For a control, add `spec fn part(x: nat) -> nat { x % 256 }` and state `ensures result == part(x)`. The two sources compile to the same instructions on each target. These are the two different entry contracts; each row reports the result on both x86-64 and ARM64.

| Contract | Content ID | Result |
| --- | --- | --- |
| Direct expression | `cukb6i3vp7f7oa3zhkdnkhkmb3tvp3pnjhpl2i4btg57zptkkdta` | `no proof found` |
| Named expression | `mkrrosxlvuicfbqcpdbpnu7fl3ixowvrekj3cjl3wryju656luma` | `shown` |

In the direct form the verifier has a number `v` for the loaded element. It knows that `v` is the value of a particular specification call. Its arithmetic facts do not yet say `v == x`. At the return it asks about the two remainders. The arithmetic evidence cannot derive that equality from two separate byte bounds.

In the named form the return contains a specification goal. The proof can open definitions before showing equality. The entry proof on each target uses `t open 0`, `t open 1`, `t open 2`, then `t carry 0` and arithmetic evidence. One opening can expose another call: the local element definition forwards to `elem`. A mechanism that only opens the outermost definition once would miss this case. The two IDs must stay distinct. A proof for the second is not a delivery of the first.

## Options

1. **Keep the evidence language as it is.** Report that an operand comes from a held call, with its actual arguments and any arithmetic bounds. This costs no verifier rule. It explains the stop but cannot supply the requested proof. A producer must not silently replace the customer's contract by the named one.
2. **Let the certificate open one known call at the return boundary.** Consider a record `t expose K` beside `t split` in `symReturnSplit`. The record names a call, not a proposed equation. The verifier takes the calls from the state's specification facts in precisely the order used by `callsOf`, without appending a new goal. Factor the enumeration so that the two paths cannot disagree about duplicates or numbering. Select the zero-based index `K` or fail. Use the existing `openCall`, including any evidence it consumes. Continue the return proof on the resulting state with one less unit of the existing return depth. Recompute indices after each opening. Retain every return obligation, including output bounds, the arithmetic proof in both directions and both arms of a split. Do not open definitions by default.

Option 2 is a question about evidence, not a request for more search. The verifier makes no guesses. A first feasibility test should supply the openings directly on the reduced example, with no change to automatic search. Before adopting a producer change, show how the cOder can inspect and control the choice and measure its cost on other returns. Do not raise any limit. The rule would affect returns only. It would neither release a value across a join nor add a fact to a loop invariant.

### Scope and reliance

`Core.lean` distinguishes `openCallWith`, `specGoal`, `symReturnBody` and `symReturnSplit`. A plain arithmetic goal today is not a specification goal. Reusing the spelling `t open K` before a return can steal a record intended for a specification goal in that return. If a new position is needed, give it a distinct tag. Even with a fresh tag, a return that consumes no records can precede another return in the proof stream. Specify and test which return consumes the record; a proof that needs a marker on the second path must not depend on the producer and verifier making different guesses. A bad address, selector, order, arity, scope or budget must never supply an equation. An older verifier must refuse evidence it cannot read.

For Carol's conclusion about the chosen ID, both readers must replay the same proof from the same object. `SoundSpec.lean` proves `openCall_sound` under validity and boundedness premises; prove those for the selected call from the held facts, not from a claim in the certificate. Carry its result through `symReturnSplit_sound` in `SoundTop.lean`, including the concrete state, registers, stack pointer, memory and vector obligations. In each child of `split` use only its own state. Check the trace and termination proofs, including calls that return directly to the caller. Retain the eleven top statements and the standard axiom set.

The Rust reader must use the same call order and opening semantics as its existing `expand_eq`, including equations for reachable held values, exact arithmetic and depth. Factor those operations, rather than adding a second implementation. Match the return path in `verify.rs`, the incremental driver and the proof outline in `ProveMain.lean`. An opening must supply no trace permission or additional memory authority. Discovery, diagnostic replay and cache hits cannot replace either reader.

## Decision test

No change to the Ode grammar, specification language, machine code, contract serialization or memory model is proposed. Option 1 leaves the verifier size fixed. Option 2 adds a certificate case, proof obligations and matching reader code; count the actual size and replay cost before a decision. It earns that cost only if the direct ID works without changing the program, existing proofs still replay, and real compositions need this step.

Test the direct and named contracts above and a false return (`& 127`), on both targets. Check identity of the original code sections, exact IDs and complete embedded proofs. Reject references to absent calls, excess depth and trailing evidence. Tamper with the chain, the callee and the result independently. Check two returns, a split, a tail call and a load with the wrong width. Include the constant field return from `lang/test_crucible30_fixes.py`. Record successes and remaining stops separately; a test of the width rule is not a test of numeric equality.

## Dual-Wirth Review

**Decision: keep the diagnostic and reject the positional rule.** The direct contract remains a proof boundary. We have not changed a verifier to get past it. The named expression is a test control only.

Four independent reviews examined the two designs and the Lean and Rust paths. Two saw the recent changes; two saw the language and implementation without their history. All four opposed `t expose K` as written. Their alternatives differ:

| Review | Alternative | Cost that matters |
| --- | --- | --- |
| Delta 1 | Let a numeric equality use the same operation as a specification equality. | A new kind of goal needs semantics, a soundness proof and matching replay. Do not have the verifier try two interpretations. |
| Delta 2 | Address a return occurrence and the path of split arms. | The readers must count occurrences identically, even for tail calls or two visits to one instruction. |
| Fresh 1 | Open simple definitions at the point where the proof holds their value. | More default work, a new class of definition, changed numbering of facts and possible rejection of existing certificates. |
| Fresh 2 | Give each node of a return proof an explicit boundary and reuse `open`. | Every leaf, even one needing no arithmetic steps, would pay for framing. |

The strongest objection is about **ownership**. If one path returns without consuming a record, a selector intended for the next path can be read at the first return instead. A distinct spelling does not assign the record to a path. A second objection is that opening and splitting need not deserve the same budget. Eager evaluation also makes a choice on the cOder’s behalf, including at loads where the extra facts have no use.

Keep the original return goal and report the values, arguments and bounds the proof actually has. A held call in a failed comparison does not by itself identify the missing proof step. The early check and complete audit must keep their distinct roles. Neither the inspection path nor the incremental driver gets a new way to establish a fact.

Before reopening this decision, find a second composition needing the same operation and try existing evidence first. If a prototype earns its cost, prefer a single, explicit equality goal over another positional return tag. Demonstrate record ownership with two returns, a split whose first leaf takes no records, and a return through a tail call. Preserve the order of duplicate calls and forwarding edges in both readers, as well as fact indices, valuation extension and the limits on each path. A false mask has a direct witness: at `x = 128`, `x & 127` is zero, not 128. Test rejection against the original ID; do not count a stop in search as that test.

This decision was reopened and changed on 2026-12-26: a proof now answers the question that already exists where such a value becomes held, at a call's result and at two kinds of read of a list that a definition makes ([where-a-value-becomes-held.md](where-a-value-becomes-held.md)).

This decision adds no source production, certificate record or verifier rule. No existing certificate needs to change for this decision.
