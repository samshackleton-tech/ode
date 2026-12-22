# Two conditional swaps, or one?

The [induction experiment](results-advance.md) reached a point where the implementation had already computed the answer but the proof could not use it. The mathematical ladder said `cswap_w(kt,a,b)`. Its helper promised `chosen(kt,a,b)`. Both bodies said `if kt == 1 { b } else { a }`.

We asked two separate questions: do the tools enforce the declared type of this operation, and does it help to use one definition for both purposes? The first answer was **no** in the registered revision. The second was **yes**, on the saved proof obligation. All edits to the X25519 code and specification were confined to experiment copies.

## What the two verifiers were given

The following small example isolates the defect from the loop and all the field arithmetic:

```ode
spec fn pick(kt: nat, a: nat, b: &[u8; 32]) -> nat {
    if kt == 1 { b } else { a }
}
extern "C" fn word(kt: u64<0..2>, a: u64, b: u64) -> u64
    ensures result == pick(kt, a, b) stack(0)
{
    return select(kt == 1, b, a)
}
```

`pick` declares a reference to bytes, returns it in a numeric branch and is called with a number. We compared that version with `b: nat`. The canonical contracts were different, as they should be. Here are their IDs, shared by both architectures:

| Last formal | Contract ID |
|---|---|
| `&[u8; 32]` | `3mjxbo6x7wkimqtmxk4r6bkfqdyvbiy2dtkehvkf3aysefrpkhla` |
| `nat` | `glpzkofew5wevfg26ozewo6sa4ohkjiueimdburicxi6ub64bfaq` |

For each ISA the `.text` bytes matched: 12 bytes on x86-64, 20 on AArch64. After substituting a common entry symbol, **the decoded statements and the proof files matched exactly**. Both verifiers gave `shown` for both statements. Each audit with the other expected ID stopped at the contract hash comparison.

The hash comparison did its job. The missing step is earlier. The source pass registers specification signatures without establishing the argument and result types in this example. The bridge to the statement retains parameter names and the body but does not carry that type distinction into the definition being evaluated. Both independent verifiers operate on the same statement. This is a counterexample to the static typing claim for the toolchain, not to a soundness theorem about the decoded statement. Bob cannot infer that every specification declaration has been type-checked from these verdicts.

## Change the declaration explicitly

Exactly the same conflict occurs in `cswap_w` in the [X25519 reference specification](tasks/x25519_spec.ode). We changed its third formal to `nat` in a separate directory and updated the caller's import. The two IDs in each row identify different inputs. A file hash names the source bytes; a contract ID names the canonical contract.

| Identity | Original | Experiment copy |
|---|---|---|
| Specification module | `zpkfeb45b2kfspo4mjqv2p7uu5aojcmzkfvg7agey7bagrvh4utq` | `ngplw3vdmnd3easb7cfnj2phi6cfm7lhxcdujfd5pd4xjqxz4rbq` |
| Exported contract | `o4n5hagpni5crat3xjqy4lnz5y3dkcafrxsvnwkjgth2bd7f2i6q` | `bprjuvl3lxzuqtvenldipgttwryihhwyq7njebabag36ppinmspq` |

We rebuilt the **reference implementation** with the corrected import. Both verifiers gave `shown` on both targets, and the old expected ID was rejected. The code bytes matched the original reference exactly: 11,898 on x86-64 and 9,212 on AArch64. The objects differ because they carry the new contract and export symbol. Replacing the old ID with the new one in the original proof text reproduced both newly generated proofs byte for byte. This is not a migration of the enrolled task or a fresh native test.

## Change the helper's mathematical vocabulary

Now consider the **separate saved AArch64 submission**. Both variants below use the corrected import. In one the helper retains its own definition. In the other it uses `spec.cswap_w` directly and we remove `chosen`.

The variants produced the **same whole object**, BLAKE3 `7r3i5shpa2t2o2ozmkgmryhwwqydxbssene3c2n4xhg3szb7xglq`. Its 5,652 code bytes also match the original submission. The helper contracts are carried in the proof, not added to the exported contract. Relative to the corrected version, the shared statement omits the local definition and changes calls in the helper's element definition to the ladder's operation. No other statement line differs.

1. Both verifiers accepted the first sixteen functions, **including the helper with the changed promise**, in each variant. We did not just assume that the helper could satisfy its new contract.
2. We used identical frame marks and loop invariants and reached the same branch after phase zero.
3. With the local duplicate, opening all eight helper result wrappers still gave no match. Trying each of the twenty held values failed. Opening the conditional asked for a comparison of the scalar bit with one. There is no single answer in this context.
4. With the shared definition the eight corresponding held results became available. A deliberately incorrect selection failed. The correct choices advanced through all eight output-word equalities for the first swap path and reached the next machine branch at +244.

This last test uses a fixture-specific schedule, not a general algorithm for finding matching values. The proof of `h16` still ends early and **neither verifier accepts the complete saved program**. The experiment shows the benefit of a shared mathematical interface at this point, not that equivalent definitions cannot be related in other ways.

## Reproduce

See the [protocol](prereg-swap-carrier.md) and [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/swap_carrier.py). For the small comparison use `python3 paper/EXPERIMENTS/swap_carrier.py NEW_DIRECTORY` with both tools built at this revision. The two other modes take frozen artifacts. The ladder mode captures the decoded statement at the entrance to discovery, then runs the actual verifiers on the dependency prefix. Compilation alone is never counted as a proof. The static type gap and the changed identities require an explicit decision before changing the task.
