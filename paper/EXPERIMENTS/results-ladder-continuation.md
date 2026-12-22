# A complete proof for the other ladder

The most useful instruction we gave the prover was to **stop evaluating a product**.

The [first experiment](results-ladder-argument.md) got past one phase of an X25519 loop. The [swap experiment](results-swap-carrier.md) got past the first swap on an experimental copy. This time both verifiers gave **`shown` for the whole AArch64 object**, including inversion and the final 32 output bytes. The same object passed 26 of 26 tests on Apple Silicon (`run`).

This is the AArch64 submission from round five of the [saved pilot](replay-pilot-c335-ode2-x25519-unlock.md), not the independently written x86-64 submission compiled for AArch64. The code bytes match the original AArch64 submission exactly. The **contract does not**. As in the swap experiment, we corrected the third formal of `cswap_w` to `nat` in a separate module, updated the import and used the same mathematical operation in the swap helper. This continuation changes no definition, invariant, helper promise or instruction in that copy. It does not change the enrolled task or any live score.

## The step that needed a name

Let `L(S,i,w)` be the answer for word `w` after finishing the ladder from state `S` at iteration `i`. The proof uses the same short argument at every back-edge:

```text
start(w) == L(S, i, w)         by the invariant
         == L(S', i+1, w)      by one step of the definition
```

What does it take to identify `S'`? In phase 7, two coordinates must become the following field values. Here the operators stand for calls to the field operations in the specification, not arithmetic on single machine words.

```text
X' = AA * BB
Z' = E * (AA + 121665 * E)    where E = AA - BB
```

The machine has already computed these values. After setting up the inputs, it made five calls, with these results:

```text
X' = multiply(AA, BB)
E  = subtract(AA, BB)
F  = scale(E)
G  = add(AA, F)
Z' = multiply(E, G)
```

Unfolding everything in sight took the proof inside the subtraction. Now it was trying to establish a bound on a limb in a different calculation. The subtraction helper had already had to establish its own contract. We wanted to use that result, not derive it a second time.

Instead we opened the description of the last product, **kept its two arguments as values**, and related those values to the results of the earlier calls. The same idea worked for the scaled term inside `G`. The existing proof item `t hold` keeps a symbolic value where the rules permit it. `t held k` uses a value already available, subject to showing that it belongs to the requested application. A name by itself grants no equality. After the first output word the other seven could reuse those links.

The same distinction mattered for the squares in phases 6 and 8. A helper promised a product. The mathematics asked for a square. We opened the definition of a square far enough to see a product with equal arguments. We did not open the definition of multiplication.

## Follow the cases the machine actually leaves

The recursive definition uses 16 slots per scalar bit. The eight-word argument passed for phases 10, 11 and 2 as predicted. The other steps included an idle case covering slots 12 through 15. The order of cases in the proof is not the order of iterations at run time.

One exploratory script reached a multiplication with `phase >= 12` and `phase <= 9` in its facts. The error was ours. At a comparison with 11, we had followed the strict greater-than alternative even though the current interval was 3 through 9. The correct response is to close that alternative with a proof: `phase - 12 >= 0` and `9 - phase >= 0` add to `-3 >= 0`. The other alternative still has work to do. The driver checks the actual phase bounds on each back-edge, rather than labeling cases from their position in the certificate.

We also marked registers `x1`, `x2` and eight more frame slots in the proof of the loop. This records which values may depend on inputs kept out of the trace. It does not permit any additional dependence of the trace itself. The driver replays the earlier proof with those marks. The only changes to the earlier prefix were to the two lines of marks.

## Finish the calculation

The inversion loop has a different invariant and a different index. The same argument works: advance the current recursive call once. At bit positions 2 and 4 the accumulator stays put; elsewhere it is multiplied by the base. Every path squares the base. At the return, the initializer writes a whole range. The invariant gives four separate words. `t each` asks for the four concrete obligations rather than asking for a single proof about an arbitrary index.

The exported function connects the input decoder, ladder, inverse and final multiplication. It exposes the wrappers for the helper results, keeps the decoded input and the inverse as intermediate values, then matches the mathematical calls and accounts for every output byte. Neither verifier uses the recipe or the source program to fill a gap in the certificate.

## What we counted

The [registration](prereg-ladder-continuation.md) set a limit of 8,192 interactive requests for a repeatable directed attempt **starting with the 196 lines through phase 1**. Each row counts calls to `Session.ask`, including the first request for that function. A dead-branch decision and its arithmetic evidence travel in one request. The last column counts all body lines in the resulting certificate for that function, including the 196 starting lines for the ladder, but not its declarations.

| Function | Requests | Body lines |
|---|---:|---:|
| Ladder (`h16`) | 2,083 | 2,622 |
| Inverse (`h17`) | 353 | 360 |
| Export | 397 | 2,780 |
| **Total** | **2,833** | **5,762** |

These are not the costs of discovering the argument. Separately, we logged 3,396 exploratory requests and 37 location probes, including two 256-request automatic attempts on the inverse. We reconstructed the first nine exploratory probes by replay against the saved prefixes: another 678 requests and 10 locations. These counts exclude setup in the earlier experiments, separate control runs, repetitions of the driver and final verification. They measure neither speed nor the effort of a new cOder.

The certificate is 2,088,067 bytes. Its 6,544 explicit `r` rows alone occupy 1,922,811 bytes (92.1%). The entire ladder section, declarations included, is 82,597 bytes; the export section is 862,055. Where it was hardest to **design** the proof is not where it takes the most space to **write down**.

## Independent replay

The following BLAKE3-256 identifiers distinguish the inputs and the outputs. The ID we required came from the corrected contract, not from the object we were testing.

| Artifact | Digest |
|---|---|
| Original AArch64 source | `dmguq6ruta5ai44javessd4m533n5l3uvyb275ynziofp6tv7fpq` |
| Experimental source | `vknfwh6e7bb4nghv7nbawbtfcmlq3ojiu3nyd7s27zzqjdv2brpa` |
| Experimental contract | `bprjuvl3lxzuqtvenldipgttwryihhwyq7njebabag36ppinmspq` |
| Code bytes in both objects | `zf4etjztnr6c33mi7axs7s2m7oisyvjawx3jjxznj7c3ghllm2tq` |
| Experimental ELF object | `7r3i5shpa2t2o2ozmkgmryhwwqydxbssene3c2n4xhg3szb7xglq` |
| Complete certificate | `rxwmo4iw4otwchvfsh5dgpv7mav3mjghylfk6ar6u27komovoifa` |

Both verifiers accepted the prefix through the ladder. Both rejected a prefix stopped just before the last link to its result. The full audit covered all 5,652 code bytes, 1,376 instructions in 19 functions, AArch64 with AAPCS64, `stack(3072)` and a trace policy of `nothing`. Both verifiers rejected a full certificate with a different held value for the first product in phase 5. Using the earlier expected ID stopped at the identity comparison. Rebuilding in a separate directory reproduced the entire object and certificate byte for byte.

Only after the full audit did we test on matching hardware, comparing the object's SHA-256 before execution and substituting the experimental ID in a copy of the native caller. Passing the tests is not a proof of conformance of the mathematical specification to RFC 7748. The [specification interface problem](../PROPOSALS/spec-formal-carriers.md) remains separate from the machine proof.

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ladder_continuation.py) uses the frozen inputs to [the swap experiment](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/swap_carrier.py). To repeat with those inputs, use fresh directories for `prep` and `out` and run from the repository root with the tools built:

```sh
python3 paper/EXPERIMENTS/swap_carrier.py prep ladder "$SOURCE" "$OBJECT" "$STATEMENT" "$HEAD"
python3 paper/EXPERIMENTS/ladder_continuation.py prep out
```

To check the resulting artifacts without the source, compiler, discovery tools or snapshots:

```sh
python3 lang/ode_tool.py audit out/full.o --proof out/full.proof --verifier both \
    --expect-contract bprjuvl3lxzuqtvenldipgttwryihhwyq7njebabag36ppinmspq
```

Check the target and ABI as well as the verdict. The recipe still names temporary positions in one proof. It is evidence that Ode's existing rules can express this complete argument, **not** a sensible user interface. The next question is how much of the recipe can disappear if the cOder names the operations that should stay intact.
