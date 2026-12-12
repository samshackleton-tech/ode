# When can two teams replace their code at once?

Base `ea8f901`. In the [two-call study](results-two-calls.md), a supplier that works in either position opposite ordinary doubling works with any other supplier that passes those same tests. Generalize to two **different** operations. Try to break that inference first.

## The experiment

A first operation `f : X → M` supplies an intermediate value to `g : M → Y`. The agreement with the caller is the value `g(f(x))` for every `x`. Start with two total functions. A replacement agreement at each position permits a relation, possibly with several results for an argument. Keep the original function among its choices. A pair is compatible if every selection, independently on each side, gives the agreed answer. No shared state, timing, trace, proof syntax or implementation restrictions enter this mathematical question.

Use a bit as input. Let `f` append a zero bit and `g` discard that bit. Try one replacement that appends a one and another that treats a one as a request to complement the first bit. Predict that either change works alone but they fail together.

## Predictions

Write `I` for the intermediates `f` produces. Write `E` for every intermediate `m` for which `g(m)` is an answer the reference composition gives on some input. Thus `I` is contained in `E`.

1. When two output values can be distinguished, individual success against the original partners suffices for all simultaneous replacements **exactly when `I = E`**. Injection of `g` suffices but is not necessary. Check the case of only one possible output separately.
2. Choose any set `S` between `I` and `E`. Let the left agreement permit any `m` in `S` with `g(m) = g(f(x))`. Let the right agreement require `g(m)` on `S` and permit any answer elsewhere. These pairs should be **all** the maximal compatible pairs when the output has at least two values. A pair is maximal if one cannot allow more on either side while keeping everything it already permits. Predict that pairing the left side for `S` with the right side for `T` works exactly when `S` is contained in `T`.
3. Suppose a coordinator can see both proposed agreements and choose a common witness. Each team sees only its own agreement, the reference problem and that witness. Demand that some witness passes both local tests exactly for compatible proposals. Predict that the witness alphabet needs at least one distinct value for every possible `S`, even though the coordinator can choose it **after** seeing both sides. Conversely the sets themselves suffice. This asks how many cases a complete method must distinguish, not how many bits a specific program or verifier must exchange.

Use Lean for arbitrary types and independent finite enumeration. Include every pair of reference functions from two inputs through four intermediate values to two outputs, every pair of relations containing those functions, and small cases with fewer values. Check maxima by direct extension, compatibility by composing all choices, and the witness obstruction by crossing accepted pairs. Test changed hypotheses and conclusions separately. Report where a prediction fails. No production or language change, new supplier builds or live model trial.
