# May a function promise that its result is at least some constant?

**Decision: adopt option 2.** A helper can promise that the end of a field lies between byte positions 345 and 500. Its caller can then subtract 345. The [test](../../lang/test_contract_bounds.py) packs the example below verbatim on both targets. Both readers accept it. Removing the lower bound stops the caller’s proof; raising it to 346 stops the helper’s. The customer’s contract is the same in all three cases.

The proposal and review below describe the choice at the time of the study. At that point a result could promise a ceiling, but `u64<345..501>` was refused with "the statement records an upper bound only; a range must start at zero".

In Crucible 32 one task met this rule head on. A tar header keeps a path prefix in bytes 345 to 499, and the customer's contract speaks of `terminator(s,345,500)-345`. That task produced 1,260 of the study's 2,516 failed actions, including repeated requests and editing errors. In 15 of its 16 sessions the cOder wrote a floor in a result type and was refused, 113 times in all. All 16 saw the two broad patterns of diagnostic illustrated below. Counts describe messages, not independent faults or the number a new rule would fix. Thirteen sessions delivered, after 2 to 109 submissions. One delivered program carries a helper that returns 0 whatever it reads, called on a branch that can never run; its only purpose is to carry the bound into the caller's proof.

## Small example

```ode
spec fn terminator(s: &[u8], p: nat, end: nat) -> nat
    requires p <= end, end <= s.len
    decreases end - p
{ if p == end || s[p] == 0 { p } else { terminator(s,p+1,end) } }

fn pend(s: &[trace u8]) -> trace u64<345..501>
    requires s.len == 512
    ensures result == terminator(s,345,500)
{
    for i in 345..500
        invariant terminator(s,345,500) == terminator(s,i,500)
    {
        if s[i] == 0 { return i }
    }
    return 500
}

extern "C" fn plen(s: &[trace u8]) -> trace u64<0..156>
    requires s.len == 512
    ensures result == terminator(s,345,500)-345
{
    let e = pend(s)
    return e - 345
}
```

Inside `pend` the loop knows `i >= 345`. The caller needs the same fact to subtract. These five variants isolate the boundaries on x86-64 and ARM64. A uses a general helper with the start and end as arguments. C also changes the caller’s equation and hence its contract ID. The outcomes at the time of the proposal agreed on both targets.

| Spelling | Result before the change |
| --- | --- |
| A. The helper returns the position as `u64<0..501>`; the caller subtracts 345. | `no proof found`: cannot show `v >= 345` (422 stops in the study) |
| B. The helper returns the offset and states `ensures result == terminator(s,345,500)-345`. | `no proof found` at the call: is `s[345]` zero? (659 zero comparisons at various sites) |
| C. As B, with the subtraction behind `spec fn offset(s)`. | `shown` |
| D. The example above. | refused by the rule (113 refusals) |
| E. No helper: the scan is written in the caller. | `shown` |

B stops because a call evaluates the callee's `ensures` with the caller's facts. A specification call that is the whole right side is taken by name. One inside arithmetic is opened, and opening `terminator` asks about the bytes. C and E work, and both ask the cOder to shape the program around the proof: hide the customer's expression behind a name, or give up the helper.

## Options

1. **Keep the rule.** The two stops now say where they come from: stop A names the call the operand is held from and says that a result has no floor, and stop B names the callee's `ensures` and the rule about names. This costs nothing in the statement or the verifiers. The cOder still has to find C or E.
2. **Let a result range start above zero.** The statement gains one optional constant for a scalar result, a record `retfrom N` beside `retbelow N`. Every return must show `result >= N`. Every call may use `result >= N`. Nothing else changes: no new search, no new evidence record, no new syntax, since the range production already has a lower end. D becomes the plain way to write the example.
3. **Let `ensures` hold linear comparisons, as `requires` does.** `ensures result >= p` would serve a general `term(s,p,end)`, which a constant cannot. It needs a list of rows in the statement, evaluated with the call's arguments, in both readers. The study gives less ground for it: every floor the cOders wrote was a constant, 345 in the tar task and 6 in one Huffman session.

The proposal is option 2, with option 1 already in place. Option 3 stays open until a task needs a floor that depends on an argument.

### Scope and reliance

The ceiling is `Contract.retBelow`. `symRetBelow` proves it at a return and `retBoundFacts` gives it to a caller inside `assumeCallRet`. `SoundCall.lean` and `SoundTail.lean` carry it through `pretb`. The Rust reader parses `retbelow`, proves it in `verify.rs` and uses it at both call paths in `calls.rs`. A floor is the mirror image at each of these places: a field `retFrom : Option Nat`, the obligation `result - N >= 0`, the same row as a fact after a call, and a premise beside `pretb`.

Points that need care:

- **A tail call.** The caller's own floor must follow from the callee's. The ceiling already has this duty; the floor takes the same path.
- **The named value of a call.** After a call the verifier may hold the result as the value of a specification call, with `definedNat call c.retBelow` for its size. The floor is a fact about the returned number. Whether the named value needs it too is a question for the soundness proof, not for the syntax.
- **Identity.** A range that starts at zero writes no `retfrom` record. Zero and an absent floor have the same effect in the decoded statement. The ID covers the canonical `.ocl` bytes, so different type spellings can still have different IDs.
- **Width.** The floor is a natural number below the ceiling, checked at translation. Results are not signed. `bool` and aggregates are left as they are, and so are the bounds of output fields.
- **What Carol relies on.** Both readers must refuse a body that can return less than `N`, and must refuse a caller's proof that uses a floor the callee's statement does not hold.

## Decision test

Meter 1: no source production is added and one rule about results leaves the language report; the statement gains one optional record. Meter 2: count the lines added and removed in the Python translation, `Core.lean`, the soundness files and the Rust reader before deciding; the ceiling's own code is the yardstick.

The first test is the example itself. D must be `shown` as printed, on both targets with both readers, with no wrapper, dead branch or rewritten `ensures`. The floor settles the subtraction in `plen`. Whether the return of `plen` can then use the value it holds for `terminator(s,345,500)` without opening it is not settled by reading the code. If D needs more than the floor, the proposal comes back before anything ships.

Further tests: a helper whose loop can return 344 is refused, and so is a caller that subtracts 346. Each reader refuses an object whose statement holds `retfrom 345` over a body proved for zero, and a caller's proof that uses a floor its callee's statement lacks, with IDs and bindings arranged so that a hash mismatch is not the only reason. A tail call must establish the caller's floor from the facts after the call, in both directions and for a floor that follows from another fact. A full-width result may have a floor and no ceiling. An empty range is refused at translation. A written floor of zero and no floor give the same statement bytes, and both readers refuse an explicit `retfrom 0`. Contracts without a floor keep their IDs, and the 67 receipts and 12 references of Crucible 32 replay from their original bytes. Spellings A and B are recorded as they stand today; they are baselines, not behaviour to preserve.

The change earns its place if the example needs no workaround and nothing else moves. It does not earn it by making any recorded session pass.

## Dual-Wirth Review

**Recommendation: option 2, built as one interval for a scalar result.** The review preceded implementation. Four independent reviews read the proposal with the cited Lean, Rust and Python code; two also saw the changes since the study was registered. All four chose option 2 over keeping the rule and over linear `ensures`. All four asked for the same shape and the same first test.

| Review | Main point | Its condition |
| --- | --- | --- |
| Delta 1 | A second field copied beside the ceiling doubles two proof blocks that `SoundCall.lean` and `SoundTail.lean` already copy from each other. | Factor one lemma for the bound rows first, then add the lower end. |
| Delta 2 | Reusing `contract_upper` would let a floor through for output fields, which share it. | Give results their own translation; fields stay with a ceiling only. |
| Fresh 1 | The identifier is taken from the statement's text. Leaving out a zero floor does not by itself prove old IDs stay the same. | Compare the bytes of old statements, and check that a floor survives serialization, hashing and decoding. |
| Fresh 2 | Stop B has its own cause: a call inside arithmetic is opened where a call alone is named. | Treat that as a separate proposal with its own replay risk; the floor is still needed for A and D. |

Points on which the reviews agree, now part of the proposal:

- **One mechanism.** The rows for a result's bounds are built in one place in each reader and used both to check a return and to give facts to a caller. A floor adds a row; it does not add a path.
- **The example is the gate.** None of the reviews would accept that D passes from reading the code. The decision test above now starts there.
- **One form for zero.** A zero floor is written as no record, and an explicit zero record is refused.
- **Costs stated in full.** The first draft said nothing was added. The statement gains a record, each reader a field, and the Python translation is part of what the customer relies on for the meaning of the contract. The decision test now counts all of them.
- **Fields are left as they are.** Parameters and results would take a full range; output fields keep a ceiling only, and the language report should say so.
- **Fact order.** A floor's row comes after the ceiling's and exists only for a nonzero floor, so proofs of contracts without a floor see the facts they saw before. The two readers add facts in different orders today; that correspondence needs a test, not an argument.

Where they differ: two reviews would have the readers check that the floor lies below the ceiling, and one would leave that to the translation, since an empty range only makes a body impossible to prove. One review would settle the named value of a call in the proof file now; the others would let the first test decide.

Option 3 stays closed until a task needs a floor that depends on an argument. The separate cause of stop B is recorded here and not proposed.

## Implementation check

D passes without opening the scan in the caller. Both readers reject empty intervals, repeated endpoints and explicit `retfrom 0`. The lower bound belongs to the returned register. A held specification value uses that register through its existing equation. No new proof item, search rule or source production is needed. The two Lean proofs for transferring a scalar result now share `assumeCallRet_of_env`. The two Rust call paths share `assume_result`.

The [measured counts](../facts.json) distinguish the readers from their soundness argument. The Lean verifier and machine model grew by 20 lines, including a reduction of two in `Core.lean`. The Lean proofs shrank by 61 lines. The Rust reader grew by eight lines. The shared Python audit front end shrank by 27 lines, in part because replay now identifies the particular bound instead of guessing from a printed inequality.
