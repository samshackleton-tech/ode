# At which point may the producer divide the return proof?

Base `2727fb6`. The [three-case procedure](results-comparison-cases.md) solves six examples where ordinary search stops. Its driver remembers the start of each case for a few particular program shapes. Can we instead extend the ordinary prover by sharing its existing search for where to put a return division? How much does guessing the position cost?

Offline only, in disposable copies of the **producer**. Do not change the verifiers, their proof rules, the compiler, source programs, default search limits or installed tools. The commit also registers two fresh reviews of the previous experiment.

## Producers

Run `pack --verifier both --show-search --json` with the proof cache disabled, ordinary limits and the same built tools. Keep the original prover for the control. In two isolated copies combine its top-level `need below` and `need compare` handling, preserving the order of local arithmetic tests. For a comparison that cannot be settled, enable the same second attempt with divisions as for `below`. Use the difference `d` supplied by the question. For `compare`, if the arithmetic has already established `d >= 0`, use `-d` instead. Keep the existing limits on tries and depth. Leave speculative inner simplification alone.

* **Previous:** keep the existing placement search, starting one line before the end of the proposed evidence.
* **Cursor:** try the present end first, with the same maximum number of candidate lines (95) and the same filters for both kinds of question.

Do not introduce a third policy in response to the results. Look for proposals that need more arithmetic, are rejected, or change the question for a reason other than a useful division. A successful incremental reply is not enough. Check completed files with both ordinary verifiers against the expected ID, and inspect the case trees. Report discovery, trimming, arithmetic units, and final size separately. No timings.

## Programs and predictions

Use both architectures. Keep all five [previous programs](prereg-comparison-cases.md) and their expected IDs. Compare objects and statements with the earlier run. Predict that both variants solve `changed`, `low` and `distance`, with the same certificates as the small procedure. `adjust` and `either` should keep the old evidence; the cursor search might take more requests. Also compare eight larger positive controls: the three registered reference programs and the [recovered program](replay-pilot-c335-ode2-x25519-unlock.md) on both targets. These use the historical X25519 contract, not a migration or a new claim about source typing. Require identical objects. Compare certificates, per-function request histories and work to the frozen controls. Report every change, even if both verdicts are `shown`.

Try four placement challenges. Compute each canonical ID independently and freeze the object and decoded statement before comparing the producers. Keep a failure to compile or prove as an outcome.

The first question may occur before **any** proof item:

```ode
extern "C" fn keep_left(x: u64, y: u64) -> u64
    ensures result == (if x == y { y } else { x })
    stack(0)
{
    return x
}
```

Or it may follow the last arithmetic group for a machine instruction, without an intervening definition opening:

```ode
extern "C" fn inline_change(a: u64<0..2>, b: u64<0..2>) -> u64
    ensures result == (if a == b { 0 } else { 1 })
    stack(0)
{
    return (a + b) & 1
}
```

Predict that only Cursor solves each of these. The next example may require columns created only during evaluation of the postcondition, too late to use at the start of the return:

```ode
extern "C" fn parity(x: u64, y: u64) -> u64
    ensures result == (if x % 2 == y % 2 { 0 } else { 1 })
    stack(0)
{
    return (x ^ y) & 1
}
```

Finally, a fact of a loop can pose the same question as `keep_left`, at a point where a return division has no business:

```ode
extern "C" fn before_return(n: trace u64<0..101>, x: u64, y: u64) -> u64
    ensures result == x
    stack(0)
{
    for i in 0..n
        invariant x == (if x == y { y } else { x })
    {
    }
    return x
}
```

Predict neither variant will solve the last two. Identify the first obstacle on the actual replay, not just the final diagnostic. As a separate stress case replay the saved final x86-64 Sol X25519 submission from the same pilot, SHA-256 `7861c9bbd9801003baef8351b485d938193f092e6bfb1a7d7743c40b497097b7`, with the original import. Record whether the comparison in `red` moves. Predict no complete proof. No change to a live score.

## Decision boundary

This is a trial of an algorithm, not permission to install it. A candidate for further study should preserve all previous successes, avoid changing their instructions or expected contracts, solve at least the six small stalled comparisons, and not spend more than 1% extra total requests or arithmetic units on the eight larger controls. Even then, report the largest per-function regressions, misplaced probes and any cases where an earlier question was lost. Try removing a required division from each new success and require rejection by both verifiers. Prefer a simpler rule with an explicit reason for the insertion point to a longer scan.
