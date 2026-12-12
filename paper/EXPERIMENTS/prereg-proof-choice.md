# When does a cOder decision help?

Offline follow-up to [one deduction, four programs](results-contract-evidence.md) and the [design reviews](../PROPOSALS/contract-evidence.md). Base `2ec8f4525a4726c6d6d4bd9d7713ec0995dc1e5b`. No paid calls or production changes. We choose a split because inspection of `prove.py` shows an automatic return split for `need below` but not for `need compare`. This is a targeted test, not a random sample of programs.

## Fixed source

```ode
spec fn bump(x: nat, c: nat) -> nat {
    if c == 0 { x } else { x + 19 }
}
extern "C" fn adjust(x: u64<0..2251799813685248>, c: u64<0..2>) -> u64
    ensures result == bump(x, c)
    stack(0)
{
    return x + c * 19
}
```

Also try the same argument twice in one function, over different operands:

```ode
extern "C" fn either(x: u64<0..2251799813685248>, c: u64<0..2>,
                     y: u64<0..2251799813685248>, d: u64<0..2>, side: trace u64) -> u64
    ensures result == (if side == 0 { bump(x, c) } else { bump(y, d) })
    stack(0)
{
    if side == 0 { return x + c * 19 }
    return y + d + (d << 1) + (d << 4)
}
```

## Protocol

- On each target freeze the object, decoded statement and expected contract from each source before comparing producers. Generate the directed proof without consulting the automatic proof. The cOder decision is to split the return proof on zero versus positive for the bit used by `bump`. Do not branch on that bit in the program. Locate columns from the actual proof requests, not an ABI table; no hand-supplied instruction schedule. Ordinary arithmetic and case decisions can use existing procedures.
- Automatic arm: normal `pack_verified` at the base version, default fast and full search budgets, no cache. Directed arm: use ordinary `r`, `s`, `q` and `t`/`k` items only, at most 100 verifier requests per function, no extra verifier fuel. Check both with `audit_binary` against the expected ID, with both verifiers. Compare the actual machine code, not just the function name. Count proof items, arithmetic steps and bytes. Show the decoded instruction location, the goal at the chosen split and the actual proof steps separately from search attempts.
- Positive result: automatic search gives `no proof found` while both verifiers accept the directed proof on the same object on both targets. If both succeed, report the tie. If neither succeeds, report where each stopped. Distinguish malformed input, compilation failure, search limits, and failure of the mathematical claim. Record the second program separately, even if it fails.
- Controls: remove the split, choose the wrong column, omit one case, and admit `c = 2` (the code would add 38 but the specification says 19). Require both verifiers to reject faulty evidence on both architectures. A proof split is not a machine instruction, and must neither grant permission to branch nor change the contract.

## Separate follow-up, registered after the first comparison

Both producers succeeded on both targets for both programs above. The forecast was wrong: equality against zero on a bit became an order test, for which the existing automatic prover already splits. Keep those ties. Test the following independent case, motivated by deciding whether to swap when a bit changes. The comparison is now between two variables. No result for this case enters the first comparison.

```ode
spec fn different(a: nat, b: nat) -> nat {
    if a == b { 0 } else { 1 }
}
extern "C" fn changed(a: u64<0..2>, b: u64<0..2>) -> u64
    ensures result == different(a, b)
    stack(0)
{
    return (a + b) & 1
}
```

The cOder decision is to split on each input bit at the return, yielding four cases, with columns taken from the actual comparison. Exhaustive enumeration of the four inputs is a separate mathematical control, not a machine proof. Use the same two targets, producers, cache settings, default automatic budgets, 100-request directed limit, object equality and dual verification rules. Require failure after deleting one case or reusing the first bit's column for the second. The prediction is that only the directed producer succeeds. No special inference rule or change to the default prover. Report a tie or a failure as such.
