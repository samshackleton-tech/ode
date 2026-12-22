# The names were already there

We thought the cOder might have to name five field and swap operations to tell the prover where to stop expanding definitions. On the saved X25519 ladder that list bought **nothing**. Without any names, the producer reached the same 88 equalities, made the same number of requests and wrote exactly the same certificate. Our [prediction](prereg-operation-boundary.md) about phase 7 was wrong.

This result concerns a choice **inside** the [previous argument](results-ladder-continuation.md). The cOder still chose the decomposition into helpers, their contracts, the loop invariant and the induction. The question here was how to connect the helper results to one step of that induction. We did not try to discover the induction from scratch.

## What the producer did

Consider the field calculation in phase 7, written here in mathematical shorthand:

```text
E = subtract(AA, BB)
F = scale(E)
G = add(AA, F)
Z = multiply(E, G)
```

The machine supplies `Z` as the result of a helper. Its promise says where the mathematical product occurs. Opening the promise exposes the product and two arguments. Inspect the values supplied for those arguments. Some are initializers returning numbers. Others point to further operations, such as the subtraction that produced `E`. Keep these intermediate values and repeat the same procedure for them. There is no instruction in the procedure to open the arithmetic inside a product.

The producer previews an opening with `t hold` for each argument it can retain. If these are all scalar results rather than calls to other definitions, it repeats the opening using their values instead. It stops on a mixture it cannot account for. The first version accepts a new call equality only if it leads to one of the five operations in the cOder's list. The second accepts the first operation returned by each such wrapper. **The helper contract itself supplies the name.**

On the mathematical side, try the candidate values the adviser offers. Require one immediate match. A candidate which still needs a proof that two arguments are equal is not an immediate match; nor does this make it false. If there is no immediate match, try opening the requested use. No phase, word, helper name or table position occurs in this policy. The surrounding driver still uses the fixture's phase and word numbers and identifies the induction step by position.

## What changed

All producers started with the same 196 lines through phase 1. A request is a call to `Session.ask`, including previews and attempts later set aside. The table includes the ladder return, not the setup, the separate controls or verification. We took the remaining functions from the frozen certificate only after generating and verifying the ladder prefix. Both verifiers checked the resulting complete programs against the same experimental ID and object.

| Source of the helper choices | Requests | Whole proof bytes | Both verifiers |
|---|---:|---:|---|
| Hand schedule | 2,083 | 2,088,067 | `shown` |
| Five named operations | 3,712 | 2,088,067 | `shown` |
| First operation, no names | 3,712 | 2,088,067 | `shown` |
| Extra openings, either policy | 3,714 | 2,088,093 | `shown` |

The first three files match byte for byte. The two policies exposed 96 results: 24 swaps, 16 sums, 16 differences, 36 products and four scales. They considered 2,296 candidate links and used 688. The extra 1,629 requests over the hand schedule are accounted for by 1,608 candidates set aside and 21 initializer batches tried a second way. These are counts, not timings.

## What could have gone wrong

- Two extra legal openings moved both a call and a held value. The first successful selection changed from `t held 8` to `t held 9`. The old number referred to a different use. The two producers independently made the same new file, BLAKE3 `4htink3xet774mbrhuintswok647sncejj7qu7lwu5j77vygudwq`.
- Replacing one successful selection by a rival from the adviser's list made **both** verifiers reject the resulting full certificate. The next decision arrived where a proof of argument equality was required.
- An absent name failed resolution before discovery. Omitting `spec.cswap_w` from the restricted list gave `no proof found` after 35 requests in phase 10. The proof was again asking for the order of the bit and 1.
- Omitting only `spec.fe_a24_w` reached phase 7. This control was **interrupted**, not a result at the 8,192-request limit. We stopped the exploratory process after it issued 5,997 requests, the last still in progress. A separate 145-request replay of the phase entrance showed the matcher opening arithmetic, creating more scalar values and testing still more candidates. We cannot conclude that the full allowance would have failed. A useful follow-up is to distinguish exposing an existing result from starting a new calculation.

The last two omissions are not equivalent to supplying no list. A list forbids other operations. The name-free procedure instead obtained the missing operations from the helpers. This is a reason to omit an author control in this example, not a theorem that every set of helpers defines a good mathematical interface.

## Reproduce

Use the `prep` directory and `out/full.proof` from the [complete ladder run](results-ladder-continuation.md). Each output directory must be new. Append `--shift` to either command for the table perturbation.

```sh
python3 paper/EXPERIMENTS/operation_boundary.py prep out/full.proof inferred
python3 paper/EXPERIMENTS/operation_boundary.py prep out/full.proof named \
    spec.cswap_w spec.fe_add_w spec.fe_sub_w spec.fe_mul_w spec.fe_a24_w
```

The [experiment](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/operation_boundary.py) adds no source construct or verification rule. No new hardware or live cOder trial was run. This is the same corrected experimental copy, not evidence for the original task identity.
