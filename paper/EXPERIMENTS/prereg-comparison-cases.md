# Split on the comparison itself?

Base `2768948`. The [named input trial](results-named-cases.md) found that naming the bit inputs was optional. Does the producer even need to know that they are bits? An equality question about two numbers already suggests three cases: less, equal, greater. The challenge is to prove the computation in each case. In particular, the equal case may cover several different machine results on the way to the answer.

This is an offline experiment. It does not change production search, verification, the language or the test cohorts. The commit also registers two fresh bug reviews.

## Programs

Keep the exact earlier [`changed`, `adjust`, `either`](prereg-proof-choice.md) objects as controls. Add these two programs. The first asks whether the low bits of two machine words differ. Neither input is a bit.

```ode
spec fn different(a: nat, b: nat) -> nat {
    if a == b { 0 } else { 1 }
}
extern "C" fn low(x: u64, y: u64) -> u64
    ensures result == different(x % 2, y % 2)
    stack(0)
{
    return ((x & 1) + (y & 1)) & 1
}
```

The second computes an absolute difference. The machine selects the greater and smaller words before subtracting; the mathematical definition also calls out the equal case.

```ode
spec fn gap(a: nat, b: nat) -> nat {
    if a == b { 0 } else { if a < b { b - a } else { a - b } }
}
extern "C" fn distance(x: u64, y: u64) -> u64
    ensures result == gap(x, y)
    stack(0)
{
    let hi = select(x < y, y, x)
    let lo = select(x < y, x, y)
    return hi - lo
}
```

## Procedure

Use x86-64 and AArch64. Independently compute each expected canonical ID, freeze each object and statement, and compare the earlier objects byte for byte. Run ordinary `pack` with default limits, no proof cache, separately from directed discovery. Verify with both ordinary verifiers against the expected ID. Do not consult the automatic continuation or an earlier proof to direct discovery. Preserve the registered sources, including any failures.

Use the earlier [return driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/proof_choice.py), passing rows rather than input numbers. Take at most 100 incremental requests per directed file. Count separate inspection passes separately. Retain ordinary arithmetic decisions. Do not add a rule to either verifier or increase the allowed proof depth.

* At a comparison that local arithmetic cannot settle, use its actual row `d`, the left number minus the right. Divide the return proof on `d >= 0` versus `d < 0`. If the question returns and `d >= 0` already follows, divide on `-d >= 0` versus `-d < 0`. For `need below`, the first division alone should suffice. Do not divide on a row if either side is already ruled out by arithmetic. Do not split on another variable as a rescue. First try the written orientation. Reverse the initial sign as a separate control for equality comparisons.
* Use the division where the proof of the current return case begins. Inspect completed files by actual replay. The producer gets no arity, source names, entry lookup, ABI mapping, registers, bit bounds beyond the facts supplied normally, or position schedule. If a division is misplaced or the driver cannot handle a return shape, identify the cause before changing any driver code and report the first outcome separately.
* Predict `shown` on `changed` with two divisions and three leaves rather than three divisions and four leaves. Predict the same for `low`; these predictions depend on deriving the low bit of a sum from equality of the summands. Predict that `distance` needs at most one additional division per machine path. Expect ordinary search to stop at `need compare` on these three programs and to tie on `adjust` and `either`. A failure to derive a row is not evidence that the contract is false.
* Require rejection by both verifiers of altered evidence on each successful example: replace a split row by its opposite or remove a required case. Compare actual decisions, requests, proof sizes and code. Reuse the name-based method on the earlier three programs as a separate control. Do not turn these counts into timing claims.
