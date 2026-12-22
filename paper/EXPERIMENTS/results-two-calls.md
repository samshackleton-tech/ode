# Two calls do not define doubling

Suppose Bob needs `4 × x`. He calls the same operation twice. Has he established that it doubles if he can prove the right answer **for every input**, and prove the second call always gets an argument in range?

**No.** Here is a small example. Bob accepts 0 or 1. Each supplier accepts 0 through 3. The entries are the results of one call.

| Argument | Double | Detour |
|---:|---:|---:|
| 0 | 0 | 0 |
| 1 | 2 | 3 |
| 2 | 4 | 0 |
| 3 | 6 | 4 |

Call Double twice on 1: `1 → 2 → 4`. Call Detour twice: `1 → 3 → 4`. Both also give zero on zero. Replace only the first Double and the answer is **6**. Replace only the second and it is **0**. Every call is in range. There is no persistent state.

The result depends on what Bob is free to replace. It also depends on what he knows about the implementation. For the particular arithmetic of the [table study](results-data-delivery.md), the answer to the opening question is **yes**. Here is why.

## Eight ways to get the final answer

Let `W = 2^64`, `B = 2^63`, `A = 2^62`. Bob accepts `0 ≤ x < A`. His commission calls for doubling on `0 ≤ x < B`. The arithmetic of the example is

```text
f(x) = (x + (k × x mod W)) mod W
```

First evaluate this formula on all words, including those outside the commission. Applying it twice multiplies by `(k + 1)²` modulo `W`. The final answer is correct on the entire domain if and only if it is correct at 1: the square must be 4 modulo `W`.

There are exactly eight choices of the word `k`. For each choice the table answers one question at three inputs: **is the first result below B?**

| Coefficient k | Input 1 | Input 2 | Input 3 |
|---|:---:|:---:|:---:|
| 1 | Yes | Yes | Yes |
| A − 3 | Yes | Yes | No |
| A + 1 | Yes | No | No |
| B − 3 | Yes | No | Yes |
| B + 1 | No | Yes | No |
| 3A − 3 | No | Yes | Yes |
| 3A + 1 | No | No | Yes |
| W − 3 | No | No | No |

To see why the list is complete, discard `k = 0`, which gives 1 on input 1. Put `z = k − 1`. Then `z(z + 4)` must be divisible by `2^64`. Looking at the low four bits forces `z = 4t`. Cancel 16. Now `2^60` must divide `t(t + 1)`. Only one factor is even, so that factor supplies the full power of two. This gives `k = 1` or `k = A − 3` modulo `A`. Both work, and each has four representatives below `W`.

Only `k = 1` keeps every second call in range. It doubles throughout the commission. We predicted the three questions would single it out. They do more: **they identify all eight choices**.

No two range questions even single out `k = 1`. For two even inputs, `k = 1 + B` gives the same first values as doubling. For two odd inputs, `k = B − 3` gives `B − 2x`, always in range. For one of each, choose `A + 1` if the even input is a multiple of four, `A − 3` otherwise. If necessary add `B` to the coefficient. This flips the reply for the odd input and preserves the even one. The argument covers the path with two yes replies even if Bob chooses the second question after the first reply.

These observations assume the formula and the final answer property. If Bob sees the **value** at 1 instead of just the range test, he knows `k + 1` modulo `W` immediately.

## Which results does this caller need?

Drop the formula. Let an agreement specify a nonempty set of possible word results for each argument below `B`. On each invocation the supplier may independently give any permitted result. We want every pair of choices to keep the second call in range and produce `4 × x`.

If the agreement must admit ordinary doubling everywhere, there is a most permissive answer:

* Require doubling on every argument below `A` and every even argument below `B`.
* Permit any word on the remaining `2^61` arguments: the odd numbers from `A + 1` to `B − 1`.

Put ordinary doubling second. Its input must be `2x` to give `4x`, so the first result is forced. Put ordinary doubling first. This reaches every even argument below `B`, so the second result is forced there. These requirements suffice: the first answer is `2x`, an even number below `B`, and the second is `4x`. For this client it follows that any two suppliers that each work in either position opposite Double also work with each other.

A different caller can tell. Pick any of those odd arguments and return zero just there. Bob’s two calls cannot detect the change. One direct call at that argument distinguishes it. This is why the result does **not** weaken the original commission.

## What if Double need not be an option?

The opening example works at 64 bits too. Make Detour double every argument except these three:

```text
A − 1  →  A + 1
A + 1  →  4(A − 1)
B − 2  →  0
```

Only `A − 1` is a possible first input among the three. It takes the detour. Every other first input still leads to an even second argument below `B − 2`. So Detour twice is sufficient. But mixing it with Double at `A − 1` gives `B + 2` or zero instead of `4(A − 1)`.

Three changes are minimal for failure in both orders at one **positive** input. If `f(f(x)) = 4x` but `f(2x) ≠ 4x`, then `f(x) ≠ 2x`. Hence `f` differs from doubling at `x`, at `f(x)` and at `2x`. They are distinct: `x ≠ 2x` for positive `x`, and `f(x) = x` would give `x = 4x`.

There is **no greatest sufficient relation** among all these agreements. It would have to include Double and Detour, hence allow the failing mixtures. This is a limit of agreements that let each call choose independently. An agreement about using **one fixed operation twice** can express the joint condition directly. Proof of that condition gives no right to replace just one call.

## Evidence

[TwoCalls.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/TwoCalls.lean) proves the results at 64 bits. See `roots`, `identify`, `three` and `two` for the coefficient family, `positions` and `greatest` for independent substitution, and `at_least_three`, `both_fail` and `no_greatest` for the limit. The [finite controls](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/two_calls.py) use only Python’s standard library.

* From five through ten bits we checked all 349,440 pairs of coefficient and caller input and all 87,360 ordered pairs of range questions. At four bits the two residue classes coincide: only four coefficients work and two questions can suffice.
* With eight word values and four arguments, each row of an agreement has 255 choices of a nonempty set of results. The search accounted for all `255^4` relations, counting every completion of a partial table as soon as its assigned rows showed a failure. Of 513 sufficient relations, 128 include Double. A separate enumeration of all 4,096 deterministic functions found 18 sufficient, of which eight fit either position opposite Double.
* Both hosts produced identical Lean modules and finite results. All 24 axiom reports used at most the standard axioms. Twenty-eight changes to the Lean claims or their premises and 16 changes to the finite tests broke the intended comparisons.

From the repository root:

```sh
(cd proof-core && lake env lean ../paper/EXPERIMENTS/TwoCalls.lean)
python3 paper/EXPERIMENTS/two_calls.py
```

This [study](prereg-two-calls.md) concerns mathematics. It neither establishes a verdict for new machine instructions nor changes any contract or verification rule.
