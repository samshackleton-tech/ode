# Two advancing arguments: one choice or two?

Base `4995f5b`. The [loop producer](results-loop-roles.md) asks for a unique advancing formal and application. If two formals prescribe the very same openings, why make the cOder choose? Conversely, can an apparently advancing argument point at the wrong state? This offline comparison addresses those questions, not the design of a new source construct. The commit also registers the role experiment's bug review and a second independent reading of the rendered manual drafts.

## Programs

Keep the doubling program in `advance.py` as a control. Try two new portable functions, each on x86-64 and AArch64. The first advances the answer and cursor by the same amount:

```ode
spec fn iterate(n: nat, pos: nat, acc: nat) -> nat
    decreases n - pos
{
    if pos >= n { acc } else { iterate(n, pos + 1, acc + 1) }
}
spec fn remaining(n: nat, cursor: nat, answer: nat) -> nat {
    iterate(n, cursor, answer)
}
spec fn whole(n: nat) -> nat { remaining(n, 0, 0) }
extern "C" fn once(n: trace u64<0..101>) -> trace u64
    ensures result == whole(n)
    stack(0)
{
    var x: trace u64 := 0
    for i in 0..n
        invariant x <= i, whole(n) == remaining(n, i, x)
    {
        x := x + 1
    }
    return x
}
```

The second computes `2*n + 1`. There are two ways to describe the initial 1: an initial accumulator of 1 with no offset, or an accumulator of 0 with offset 1. Both descriptions are intentional.

```ode
spec fn iterate(n: nat, pos: nat, acc: nat) -> nat
    decreases n - pos
{
    if pos >= n { acc } else { iterate(n, pos + 1, acc + 2) }
}
spec fn remaining(n: nat, cursor: nat, answer: nat, bias: nat) -> nat {
    iterate(n, cursor, answer + bias)
}
spec fn whole(n: nat) -> nat { remaining(n, 0, 1, 0) }
extern "C" fn offset(n: trace u64<0..101>) -> trace u64
    ensures result == whole(n)
    stack(0)
{
    var x: trace u64 := 0
    for i in 0..n
        invariant x <= 2*i, whole(n) == remaining(n, i, x, 1)
    {
        x := x + 2
    }
    return x + 1
}
```

## Comparison

Compile once per source and target. Independently compute the expected canonical ID. Freeze the object, statement, loop declarations and proof through entry. Automatic proofs may supply this prefix; if discovery fails, build it separately and disclose it. Do not inspect a proof of the step to choose the step. Use at most 100 incremental requests per producer after entry. Use the actual glossary and symbolic applications. Keep the declarations, code, ID and proof rules fixed across producers.

1. Require one formal as in the earlier experiment. Also explicitly select `cursor`, `answer`, `bias` where present and an absent name. Report the actual predecessor applications. Predict that the `once` ambiguity is only about spelling: both `cursor` and `answer` should select the same application. Predict that `offset` admits two different predecessors (`cursor` and `bias`), and that only `cursor` advances the right state.
2. Without a name, require one **action** instead. Cooperating formals must prescribe exactly the same application and opening at every step, including return. Keep all their names until the next decision. Do not prefer an earlier argument, test alternative inductions, accept a missing step or break ties by position. Reverse candidate order. Test both equal and distinct candidate plans synthetically as well. Predict success on `once`, a stop on `offset` and no change for doubling. If the actual facts do not retain the initial application, report the missed prediction rather than adding an assumption.
3. Require both ordinary verifiers on every complete certificate and compare bytes. If the automatic control succeeds, report it too. A stop by this producer does not mean the algorithm needs guidance in every possible proof system. No compiler or production verifier change, timing claim or live cOder trial.
