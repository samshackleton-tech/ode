# May a proof split one equation at a join?

An author can prove that a short instruction sequence recognizes a digit. Why should the proof stop when the author states the same result partway through a function?

A `join` lets the author prove the rest of the function once. Each path that reaches it is an **arrival** and must establish the clauses of the join. **Decision: keep proof cases at returns.** The short calculation below shows the price of that restriction.

## One digit, two ways to compare it

```ode
spec fn digit(c: nat) -> nat {
    if c < 48 { 0 } else if c <= 57 { 1 } else { 0 }
}
extern "C" fn classify(c: trace u64<0..256>) -> trace u64<0..2>
    ensures result == digit(c)
    stack(0)
{
    let n = select(c -% 48 < 10, 1, 0)
    return n
}
```

`select` chooses 1 if the test holds, 0 otherwise. Subtraction wraps at 2⁶⁴, so a byte below 48 gives a large difference and fails the test. The specification uses two comparisons. Both verifiers accept the proof on each target. Now insert this clause just before `return n`:

```ode
    join invariant n == digit(c), n < 2
```

The compiler emits exactly the same bytes. The contract ID is still `3l2dkxooiv74lf5ctzkqqwt2ylijelkaykzzygntiameuhgtq3xa`. But the prover reports `no proof found` at the first clause on the second arrival. For a control, keep the join and replace just the calculation of `n`:

```ode
    let small = select(c <= 57, 1, 0)
    let n = select(c >= 48, small, 0)
```

Here are the instruction and embedded proof lengths, in bytes. Each pair is x86-64 / AArch64. A dash means there is no complete proof. These are size comparisons, not timings.

| Author's choices | Instructions | Proof | Verdict |
| --- | ---: | ---: | --- |
| One test, return | 33 / 28 | 1,214 / 1,482 | `shown` |
| One test, join | 33 / 28 | — | `no proof found` |
| Two tests, join | 41 / 36 | 368 / 395 | `shown` |

Keeping the original proof but changing `10` to `11` in the instructions fails both audits. At `c = 58` the changed function returns 1 instead of 0. This test of the verifiers is different from asking whether the prover finds a proof.

## Why the proof stops

Both `select` outcomes are possible. On the path where `n` is 1, the facts imply `48 <= c <= 57`. On the path where `n` is 0, both 47 and 58 are possible. To open `digit(c)` the proof must say whether `c < 48`. Neither answer follows for that entire path.

At a return the certificate can say `t split` and give the integer expression `c - 48` as a row. The verifier checks both cases: the row is nonnegative, or it is at most −1. Each case has its own proof of the return. The machine executes no extra instruction for this reasoning.

A join has two duties. First, **each arrival** must establish the clauses. Second, the shared continuation starts from a general state, with the clauses taken as known. The verifier checks that continuation on the first visit, before checking the remaining arrivals. A split in the continuation cannot discharge an obligation on a later arrival. With only the equality and no `n < 2`, the general state can already stop at the result bound. Knowing that a call gives `n` does not put the upper bound into the arithmetic facts. This is a different question from splitting the equality.

This is not confined to a join next to a return. Add a second byte `d`, require the result to be `count(c,d)` where `count` is `digit(c) + d`, give it range `0..257` and return `n + d`. The join still stops on the arriving equation. A hex reader raises the same question with three accepted intervals and a fourth result for all other bytes. The following controls hold the customer's contract fixed within each row. The byte counts describe the one-test digit calculation or the folded hex calculation, with and without the join. The last column counts `t split` records in each successful proof without the join.

| Calculation | Contract ID | Instructions | Return splits |
| --- | --- | ---: | ---: |
| Add `d` | `xf3zdvpjtj7ek7izrr4xyloci7hp67l7nbfbqxrpdy7r4r6eukoa` | 36 / 28 | 1 |
| Hex value or 16 | `anisu32bfcalj44cbqm33ttasdtmq2bpwe6657g7nd3xdv6zv6bq` | 69 / 60 | 2 |

The hex control uses `nibble` from [the reader equations](../../examples/reading/records.ode). This calculation gives the decimal digit test priority over the letter test:

```ode
    let folded = select(c >= 97, c -% 32, c)
    let a = folded -% 65
    let d = c -% 48
    let letter = select(a < 6, folded -% 55, 16)
    let n = select(d < 10, d, letter)
```

The join says `n == nibble(c), n < 17`. Counting two splits in a return proof does not tell us how many a particular arrival needs. See [the two-target controls](../../lang/test_feedback.py).

## Choices

**1. Keep cases at returns.** Keep the author in charge of the instruction sequence, the call boundary and where to merge paths. The diagnostic should name the incoming clause and comparison, distinguish a sample from the cause of a stop, and say where proof cases are available. An author can compare the costs of a direct return, explicit comparisons and a real contracted helper. [The hex reader](../../examples/reading/blocks.ode) uses the helper's result equation and range. The compiler must not remove a join, insert a branch, inline a call, or substitute a different contract to obtain a proof. This option adds no grammar, certificate form, verifier line or replay step. It leaves a true equality beyond the proof language at this point.

**2. Permit one case distinction on an arriving call equation.** This is a design to evaluate, not a new instruction or a change to what any contract says. The following restrictions make the cost and the ownership of each proof record explicit.

- Use the existing assertion boundary, not a program counter. Evaluate the two sides first. A scalar comparison still asks for arithmetic. Only a pending equality between a specification call and a number, not already held, could use the new proof tag `t cases` followed by one `k` row. The tag payload must be zero. The writer omits the default zero. A call that evaluated to a number, such as `len(s)`, is a number here.
- Read the tag only where `establish` would **have to** read the first `open`, `same` or `carry` for this equation. Never look for it at an empty obligation or in `suppose`. This includes loop arrivals and the existing non-generalizing checks that use `establish`. It excludes an equation inside an opening, a callee assumption, a trace step, a vector clause and a return. A new spelling matters: an earlier return that needs no records can still consume `t split` by looking ahead. A different spelling alone would not suffice without a mandatory read site.
- Let `s` be the state after evaluating the assertion. Check that the row `r` mentions only variables of `s`. Prove **the same equation** twice with ordinary `specGoal`, first from `s` with `r >= 0`, then from `s` with `-1-r >= 0`. The second proof starts at the first proof's end in the stream, not at its final state. Return `s` itself. Do not copy out either child's variables, opened definitions, arithmetic, memory facts or marks. Only the existing generalization uses the clause later. A later clause may therefore lack an opening made inside a child.
- No nesting or new search budget. For this option reserve one unit of `SPEC_FUEL` for the tag and at most half the remainder for each child, rounding down. With 64 units that is 31 per child. Without the tag the ordinary path keeps all 64. This bounds the top-level equation steps, not the cost of an opening or a proof of arithmetic. Both arms must finish even if the producer believes one impossible. No extra execution path, call premise, access, result dependence or permission to branch follows.

Option 2 adds no source production but one certificate operation. Both verifiers, the Lean soundness proof, incremental driver, proof outline and producer would have to support it. Prove preservation of the statement of `establish_sound`: for any concrete valuation exactly one sign holds. Use `specGoal_sound` in that child, transport its conclusion back by agreement on the original variables, and use the original state for the continuation. Keep all eleven top-level theorem statements and the standard axioms. The Rust implementation must choose the same boundary and consume the same records. The author must be able to inspect the selected clause and cut. Evidence for a repeated clause must name values in scope on that arrival, not on the first visit.

## Decision tests and limits

First try the two controls above with hand-supplied evidence. Require both readers to replay the identical object against the original ID. Test old proofs, a first return with no records, a held equation followed by a pending one, two arrivals at the same instruction, a loop back-edge, a check, and the second pass for result dependence. Refuse an out-of-scope row, a missing child, a change of equation, a child referring to its sibling's new variable, extra records and the changed digit test. Check case limits at the boundary. Compare source and verifier size, proof bytes and independent replay work before adopting any extra rule. A speed claim requires separate measurements.

The strongest use is sharing a scalar classification before more work. The rule cannot supply a missing index or accumulator bound, prove that a machine branch respects the trace, split a condition needed **before** the assertion exists, or open a held call inside ordinary arithmetic. It cannot establish which byte caused a carry across packed fields, or turn the absence of a bit in a union into the converse of a one-way bound. Large flat expansions can exhaust proof search even when each local case is simple. These are not reasons to give the verifier a program recognizer, a larger budget, a new invariant connective or an implicit inliner. In particular, a selected question at a search limit is not evidence for this rule.

The relevant code is `Core.lean` (`selectWays`, `isBelow`, `specGoal`, `establish`, `suppose`, `symReturnSplit`, `arriveCommon`, `onward`), `SoundPlace.lean`, `SoundSpec.lean`, `SoundLoop.lean` and `SoundTop.lean` in [proof-core](../../proof-core/). Compare `check_fact`, `assume_fact` and `expand_eq` in the Rust reader with `check_return_split` and `onward`. `ProveMain.lean` and `prove.py` are for discovery and inspection; their advice cannot establish an equation.

## Dual-Wirth Review

**Decision: keep cases at returns. Do not add `t cases` or reinterpret `t split`.** The compact calculation with the extra join still gets `no proof found`. The two comparisons cost eight more bytes on each target. A real helper also costs a call. Neither is a free substitute for the code the author chose.

Four independent reviews considered the same proposal and numbered Lean, Rust and producer excerpts. Two also saw the changes from `ea136850` to `b368c20b`; the other two saw the language without that history. All four rejected option 2. Three favored option 1. Here are their principal arguments.

| Review | Recommendation | Reason |
| --- | --- | --- |
| Delta, GPT-6.2 Sol | Keep the rule. | A second spelling and a fixed 31/31 division of work do not follow from the logic. A common case rule needs an explicit point of entry. |
| Delta, Sonnet 5.5 | Extend `specGoal` with `t split`. | Use its mandatory read, allow nesting and pass the remaining depth to each child. The author could keep the short instructions. |
| Fresh, GPT-6.2 Sol | Keep the rule. | If another site earns its cost, give each obligation a clear boundary. Distinguish arrival, evaluation and continuation failures in the diagnostic. |
| Fresh, Sonnet 5.5 | Keep the rule. | A split of the whole return and one of its equations would be two different operations at that return. Check the row width in both readers. |

The dissent identifies a real cost. The mandatory read in `specGoal` is simpler than a special case for one shape of equation. But an earlier return can still consume the record. Also, opening a definition evaluates its body; an `isBelow` inside that evaluation asks for a Boolean, not another `specGoal`. Extending `specGoal` does not create a case boundary there. It would instead affect other clients, including trace checks. Giving both children the remaining depth limits the longest path but not the total work to the present allowance for one equation. Restarting the Rust loop at 64 in each child would not even preserve the path limit.

The argument by signs is a proof plan. The diagnostic names the clause and distinguishes a first or later arrival from construction of the shared continuation. A repeated address alone cannot tell us the arrival number. The reviews also prompted a separate [repair to the width of a proof row](row-end.md).

The **case decision** adds zero language productions, certificate operations, verifier lines and replay steps. Before reopening it, supply evidence for real shared continuations, identifying each arrival, every cut and the work in each arm. Show that an earlier empty return, a held equation and a second pass cannot take each other’s records. Compare with the author’s explicit alternatives on both targets. Size alone does not rank their execution costs.
