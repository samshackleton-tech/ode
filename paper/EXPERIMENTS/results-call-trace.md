# Six bytes in a helper contract

Keep an object file, its entry contract and every deduction. Insert six bytes in the proof file: `trace` and a space. Both verifiers now stop at a call. What changed?

Here is the whole program before the edit.

```ode
fn copy(first: trace u64, item: u64) -> u64
    ensures result == item
    stack(0)
{
    return item
}

extern "C" fn pass(other: trace u64, value: u64) -> u64
    ensures result == value
    stack(16)
{
    let answer: u64 = copy(other, value)
    return answer
}
```

`pass` promises to return `value` and keep it out of the trace. The [trace](../../proof-core/Trace.lean) records instruction and memory addresses, not the value returned in a register. Start two calls with the same `other` and the same machine setup. If only `value` differs, the answers must differ and the traces must match.

The caller needs the same distinction from `copy`. The helper may let its trace depend on `first`. The caller passes `other` there, which its own contract permits. For `item`, the caller needs a stronger promise.

## Change only the evidence

The proof file includes a contract for the helper, called `h0` in the delivery. Change its second parameter from `item: u64` to `item: trace u64`. Leave the entry contract alone. Its identifier is `vgybx6kxkovtbdhxg43cuayqs2t5ds4lkbbkrmccinc7oqabhvwa`. The complete sequence of proof records after the helper block stays the same:

```text
for h0
for ode_vgybx6kxkovtbdhxg43cuayqs2t5ds4lkbbkrmccinc7oqabhvwa
```

Neither section needs arithmetic steps. The verifiers still have to check both functions. The helper satisfies even the stronger contract, so it also satisfies the weaker one. **The caller loses a premise.** A replacement helper could now branch on `item` and still return it. A proof that uses only that contract cannot rely on the particular helper having no such branch.

Both verifiers give `shown` before the edit. After the edit, both stop in `pass`, not in `h0`. On x86-64, Lean reports:

```text
at a call, the callee's contract lets its trace depend on rsi, which may depend on values kept out of the trace by the caller
```

On AArch64 the register is `x1`. The source diagnostic names `item`, not `first`. The message describes a permission and a missing guarantee. It does not claim that the instructions disclose `value`. In fact, the original proof shows that changing `value` alone leaves the modeled trace intact.

Making `value` a `trace u64` would also let the call go through. But that changes the **entry** contract. A recipient who asked for the identifier above gets a mismatch. Restoring the helper's stronger promise and verifying it against the helper's instructions preserves the agreement with the recipient.

## Repeat the comparison

With `odeprove`, `odespec` and both verifiers built, run this from the repository root:

```sh
ODE_PROOF_CACHE=0 python3 -B lang/test_ode_tool.py TestOdeToolCLI.test_call_trace_hint
```

The [test](../../lang/test_ode_tool.py) also replaces the last two lines of the body with `return copy(other, value)`, a tail call. It checks both targets, changes each permission separately, and submits both proofs for the same object to `ode audit` with the chosen identifier. The [statement tests](../../proof-core/test_records.py) cover other register assignments, buffers, trace expressions and the stack offset at a call. The [Lean](../../proof-core/Core.lean) and [Rust](../../proof-core/verify2-rs/src/calls.rs) changes concern explanations, not which proofs the verifiers accept.
