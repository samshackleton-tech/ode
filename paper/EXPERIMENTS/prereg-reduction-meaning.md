# What does the reduction contract mean?

Base `4623b56`. The four [machine proofs](results-reuse-arithmetic.md) concern an exact mathematical definition. The [hardware tests](results-reduction-component.md) compared selected results with integer remainder. Can we prove that interpretation **for the definition on which the verifiers actually operated**, for every value in its intended domain?

## The mathematical claim

Let `B = 2^51`, `W = 2^64` and `p = B^5 - 19`. For natural numbers `a,b,c,d,e`, each below `B`, set

```text
x = a + B (b + B (c + B (d + B e)))
```

Predict that the four calls `red_pack(a,b,c,d,e,i)` at `i = 0,1,2,3` have unique values `w0,w1,w2,w3` in `[0,W)`, and that

```text
w0 + W (w1 + W (w2 + W w3)) = x % p.
```

Use the ordinary Lean 4 kernel and the existing `Ode.Value` semantics. Prove existence as well as agreement with any value in hand. No extra axioms, limits raised, special evaluation rule, external arithmetic assumption or change to the verifier. A proof solely about a separate transcription, even one that passes all the numerical tests, does not count.

## Binding and tests

1. Take the two original objects and the two with exchanged calls from the earlier experiment. Require complete acceptance of each object and supplied certificate by the ordinary Lean and Rust verifiers, the expected ABI and contract `j5iofpyr4qvod63qy4hnfog4ne525hsk42gvhqc4bs5ulnzgqm3q`. Reconstruct each statement from those bytes, contract and proof helpers, and require exact equality to the recorded statement. Use the actual Lean reader for the application test.
2. Connect the theorem to the resolved definitions in that job: `red_pack`, `pack_w`, `c51` and `r51`. Check the full formal parameter lists and bodies, including branch conditions, operations and constants, not merely names, a selected hash or outputs on examples. Allow other helper definitions. Require a theorem covering **every** set of definitions that passes the application condition. Distinguish the proved implication from executing a reader or compiling Lean.
3. In separate application tests alter 19 to 18, change a packing weight, exchange two formal arguments and remove or change a required definition. Require rejection at the binding boundary. For the first alteration evaluate at `x = p`: the low word should differ from zero. Reorder distinct definitions without changing their resolutions as a positive control. Do not edit any enrolled definition or supply altered evidence for a release.
4. Challenge the domain itself. Keep the first four limb bounds but allow the fifth limb to be `2B - 1`. At `x = 2p` (limbs `B-38, B-1, B-1, B-1, 2B-1`), predict the algorithm returns `p` rather than zero. This is outside the caller's permitted domain.

The primary endpoint is the scalar mathematical claim for the exact decoded operations. The byte-reading wrapper, serialization and connection from the actual return state to those four values are separate obligations. Report any gap. This is an offline investigation, not a theorem-import proposal, language change, timing or new pilot. The commit also registers reviews of the preceding snapshot and reuse work.
