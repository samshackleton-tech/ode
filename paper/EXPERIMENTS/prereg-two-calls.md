# Can a client tell us what its supplier must promise?

Base `60198ca`. The [table delivery](results-data-delivery.md) checks a doubling supplier and then a client that calls it twice. Reverse the question. Suppose we know the client returns four times its input, **for every input it admits**. Does that tell us the supplier doubles? What if we also know that the second call always receives an argument in range?

Keep these questions about numbers separate from machine evidence. Write `W = 2^64`, `B = W/2`, `A = W/4`. The caller admits `x < A`, the supplier admits `x < B`, and results are below `W`. All numbers are natural.

## One coefficient in both calls

Use the arithmetic of the table example, `f(k,x) = (x + (k × x mod W)) mod W`, with `0 ≤ k < W`. Distinguish three facts:

* **Answer:** `f(k,f(k,x)) = 4 × x` for every `x < A`. Evaluate the formula on all words, even if the second argument would exceed the commission.
* **Range:** `f(k,x) < B` for every `x < A`.
* **Commission:** `f(k,x) = 2 × x` for every `x < B`.

Predict that the answer alone admits exactly eight coefficients: `k + 1` is congruent to `2` or `−2` modulo `A`. The square of the multiplier must be 4 modulo `W`. Of these eight choices expect only `k = 1` to keep the argument in range, and only that one to meet the commission.

Suppose we already have the answer property and can ask only the yes/no range question at an input of our choice. Predict that inputs 1, 2 and 3 suffice to distinguish the genuine supplier. Try to prove that **no two inputs** suffice, even if they can be anywhere in the caller’s domain. An exact intermediate value is a different observation.

## No restriction to multiplication

Now describe a stateless operation by a relation from arguments below `B` to possible results below `W`. Require at least one result for every argument. Each call may independently give any result the relation permits. Call a relation sufficient if the second argument is always in range and the final answer is always `4 × x`.

Among sufficient relations that allow ordinary doubling everywhere, predict a greatest one by inclusion. It must require doubling on the first arguments and on all the possible second arguments of a genuine doubler. These are exactly `x < A` or `x < B` even. Try to show that all other results can vary independently, and exhibit a caller that distinguishes a change at any such argument.

Without the condition that the relation includes ordinary doubling, predict **no greatest relation**. Seek a total deterministic function that keeps zero fixed and gets the answer and range right when used twice, but fails on a positive input if either occurrence alone is replaced by doubling. Count how few arguments have to differ from doubling for such a witness, and try to prove minimality.

## Evidence and limits

Use Lean and independent finite controls. Check all coefficients and all caller inputs at word widths 5 through 10. Include the smaller width 4 to test the limit of the eight-choice prediction. Check all pairs of range questions at the small widths. Test the general relational claim on a small complete universe where enumeration fits. Change the hypotheses and conclusions separately to test what each proof uses.

No change to any contract, semantics, production code or language. No new supplier builds or live model trials. A mathematical formula giving the right answer does not establish that a delivered program meets a contract. A subsequent experiment on instructions would need to establish that link separately.
