# From the verifier’s verdict to 32 bytes in memory

The [scalar result](results-reduction-meaning.md) tells us what four calls of `red_pack` mean. A caller wants to know what is **in the output buffer when the code returns**. [Theorem `Reduction.from_verdict`](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ReductionMeaning.lean) now connects the two. It applies to all four [recorded objects](results-reuse-arithmetic.md), using the existing verifier soundness theorem. Nothing was added to the verifier.

## The claim

Let `s` be the state on entry, `t` the state at return and `B = 2^51`. Read both addresses from the argument registers in `s`. On x86-64 these are `rdi` for the output and `rsi` for the input. On AArch64 they are `x0` and `x1`. All loads below interpret their bytes little-endian.

```text
yi = load(s.mem, input address + 8*i, 8)      for i = 0, 1, 2, 3, 4
x  = y0 + B (y1 + B (y2 + B (y3 + B y4)))

load(t.mem, output address, 32) = x % (2^255 - 19)
```

The theorem has three hypotheses:

1. `Linked` connects names in the statement to programs with those instructions that fit in memory.
2. `verdictAll` accepts the whole job, including the helpers.
3. `covers` finds the named function in that job and checks the premises of this particular mathematical argument.

Then, for every entry where the program is loaded, its bytes are clear of writes and the caller meets the preconditions, `RunsPlain` holds with the original permissions. The program returns with **both** its original postcondition and the equality above. This is a statement about the model. It neither constructs a loaded entry for every number nor proves the behavior of a linker or a processor.

## The connections the proof needs

* **Inputs.** `entry` extracts the five bounds from the actual precondition. `read_value` uses the existing little-endian read lemma to connect the contract’s eight indexed bytes to each machine load. `select_value` shows that the wrapper passes the five values in the specified order and uses the right word index.
* **Output.** `serialized` gives the value of the four-element comprehension under `le_bytes(8, …)`. The postcondition promises output bytes subject to a condition on value arrays. `stored` proves that condition because this signature has no such arrays. It then uses uniqueness of `Ode.Value` to identify the bytes in the postcondition with the bytes of the four words. `joined` reconstructs the number from those 32 bytes.
* **Execution.** `verify_all_sound` gives `Meets` for the selected function. The proof strengthens its return guarantee with `stored`, leaving the machine proof, the domain of entry states and the allowed memory accesses intact.

`covers` is a sufficient test, not an equivalence test for contracts. It checks the resolved bodies and formal parameters of seven definitions, the argument layout, the five bounds and the exact output clause. Extra caller obligations remain in force. The audit separately checks the whole identity, target, ABI, trace policy and stack budget.

## The sixth word

The input region is 48 bytes. Only the first 40 enter `x`. The contract also requires the word at offset 40 to be below eight. Why should a word that contributes no bits to the answer matter?

In a [registered control](prereg-reduction-bytes.md) we removed only this bound from a copy of the decoded statement. The scalar and byte application tests still passed. **Both verifiers rejected the old machine proof.** The program passes the original input to `pack_limbs`. That helper asks for the sixth-word bound, and the caller can no longer supply it.

The following offsets are in bytes from the start of the export. Exchanging the two calls moved the failure to the call that now receives the original input. Both verifiers named the export and the missing field bound. A separate location replay supplied the offset.

| Target | Original order: second pack | Exchanged order: first pack |
|---|---:|---:|
| x86-64 | +85 | +71 |
| AArch64 | +84 | +72 |

This is a failure of the supplied argument for the changed statement. It is not a numerical counterexample. In particular, the helper’s *contract* requires the bound; this result does not say that its instructions need it.

## Checks and limits

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/reduction_meaning.py) reproduced the four statements and obtained `shown` from both verifiers on each complete object and supplied proof against `j5iofpyr4qvod63qy4hnfog4ne525hsk42gvhqc4bs5ulnzgqm3q`. The Lean experiment checked `verdictAll` and `covers` in the same job. The proof uses only the standard Lean axioms. The verifier kernel and its soundness statements did not change.

The table counts separate tests of the two application conditions. Only the actual jobs and the sixth-word controls were also tested for machine acceptance in this comparison.

| Statement | Cases | Scalar condition | Byte condition |
|---|---:|---|---|
| Actual | 4 | yes | yes |
| Reorder distinct definitions | 4 | yes | yes |
| Alter a scalar dependency | 32 | no | no |
| Alter a wrapper or the interface | 40 | yes | no |
| Remove only the sixth-word bound | 4 | yes | yes |

The ten interface changes per job covered a read weight, a limb offset, the word selector, count and width, input size, high-limb bound, register order, a name collision at return and removal of the output promise. Selecting a helper or an absent name also failed in each job. A second run reproduced every outcome.

Run `python3 paper/EXPERIMENTS/reduction_meaning.py REUSE_DIRECTORY` on the earlier build. The theorem is about decoded jobs. Applying it to the delivered bytes still relies on the shared front end, input readers and execution of the compiled tools. The two-run trace result is separate. The experiment is about this reducer, not the whole X25519 program.
