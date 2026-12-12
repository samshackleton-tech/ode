# Does the array change the meaning of the integer?

Base `685a32a`. The [reply study](results-reply-reuse.md) found a linear precondition rejected before proof search. Changing the two scalar arguments from `u64` to `u32` let the same comparison reach the prover. A look at `lang/ode2_ocl.py` suggests a reason: in a contract about a mutable array of `u32` words, the reader treats a `u64` register as a counter. This also takes it past the routine that emits scalar bounds.

Before suggesting any correction, test whether an existing proof **needs** that choice. The question concerns the statement given to both verifiers, not a new inference rule. Preserve the distinction between the digest of a text, its interpretation and evidence about the actual instructions.

## Freeze the cases

Use x86-64 and AArch64, with the C ABI and `stack(0)`. Freeze source, expected canonical bytes and ID separately for each target before looking for proofs. Start with this example from the reply study (source SHA-256 `d37450407f586552128eddadc8869d907a1fb6a5a0c49f624be028b50032f071`):

```ode
spec fn pick(x: &[u32; 4], a: nat, b: nat) -> [u32; 4] {
    if a + b < 10 { [x[0], x[1], x[2], x[3]] } else { [0, 0, 0, 0] }
}
extern "C" fn bound(x: &mut [u32; 4] ~> [u32; 4], a: u64, b: u64)
    requires a < 5, b < 6
    ensures x == pick(old(x), a, b) stack(0)
{
    let v: u32x4 = x.u32x4(0)
    x.u32x4(0) := v
}
```

Use the following five families. The two spellings of a bound are a separate `requires` and the corresponding parameter refinement, with no extra condition. For one scalar use `t >= 1, t < 5` or `t: u64<1..5>`; for the two in `bound` use their displayed upper bounds or the corresponding ranges from zero. All array entries take the mutable array above.

1. `bound`: both spellings and the `u32` control with explicit conditions.
2. `copy`: one scalar, both spellings and a bare `u64`. Copy the four input words. Leave the scalar out of the result formula so the argument conditions can be read independently of how a definition evaluates it.
3. `halves`: one scalar, the same three variants. Specify `[lo(t), hi(t), 0, 0]`, store the vector from `u64_to_vec(t)`.
4. `mixed`: one scalar, both spellings. Store that vector. Require the same four words if `t < 5`, otherwise four zeros. This is one use of the register as an integer and another as two halves in one mathematical definition.
5. `scalar`: both spellings, return `t` with no array.

## Isolate the interpretation

Use three readers in separate processes. Change no source, proof machinery, flags or instruction table between readers. The two experimental readers are disposable copies of the same Python module, not alternatives for use in an audit outside this study.

* **A** is the ordinary reader.
* **N** removes only the special `u64` branch in `_contract_decl_to_dict`. Use the existing number and refinement translation for all scalar arguments.
* **P** starts from N. In `expr_to_tuple`, at a `lo` or `hi` application in a word expression, wrap its argument in the existing internal `counter` operation. Do not insert that operation into the source or canonical text.

Predict A will reject explicit bounds in the three one-register array families, omit both ends of the corresponding refinements from the statement and accept at least the bare `halves` proof. N should recover the numeric comparisons but lose that proof. P should allow both uses on these direct examples. Expect both bounds on the scalar controls for every reader. Record every miss. A verifier can be correct on the statement it received even if the reader omitted an interface condition.

## Controls

Compare the actual argument kinds, condition records, definition bodies, output terms, `.text` and complete object bytes. Distinguish refusal during translation, a concrete counterexample, failure of discovery and rejection of a supplied proof. Use both ordinary verification engines, the expected ID, target, ABI, full coverage and proof cache off. Where the same object has a certificate, replay it through **each** reader without allowing a replacement. Check crossed ID expectations. For a successful `halves` proof, reverse the two promised halves in a separate contract, rebind only the export name in the certificate, and check rejection against the new ID. Use an integer with distinct halves as a mathematical control.

An old proof that fails through another reader suffices to rule out casual substitution. An old proof that passes does not establish equality of the two meanings. No change to a shipping reader or ID, no new syntax, no rule change, no native execution under an experimental interpretation and no model trial.
