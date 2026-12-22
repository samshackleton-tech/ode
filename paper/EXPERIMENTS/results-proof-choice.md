# Four proof cases, no machine branch

How much does it help if the cOder chooses the cases? In our [first two examples](prereg-proof-choice.md) the automatic prover had already made the same choice. In a separately registered follow-up it had not. The difference was between comparing a bit to zero and comparing two bits to each other.

## The follow-up: did the bit change?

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

The algorithm asks whether the bits differ. The machine adds them and takes the low bit. The proof distinguishes four cases. Neither input may show in the trace.

Here is the complete AArch64 computation, with byte offsets from the decoded statement:

```text
 0  .add .x0 .x0 .x1
 4  .movi .x12 0x1
 8  .and64 .x0 .x0 .x12
12  .ret
```

At `ret`, ordinary search asks whether `a` and `b` are equal, or which is greater. None of those answers holds for all inputs. Instead of changing the program, the directed producer goes back to the start of the return proof. It divides the possibilities by `a`, then by `b` in each half:

```text
                   a = 0                    a > 0
          b = 0           b > 0     b = 0           b > 0
          equal           less      greater         equal
sum         0               1          1              2
low bit     0               1          1              0
```

The input bounds make each positive bit exactly one. This table explains the argument; it is not the evidence Bob needs. Both verifiers still have to connect the value in the return register to `different` on every path.

### Inspect a few lines of the evidence

The AArch64 certificate starts the return proof at line 14. These lines divide on `-a ≥ 0` and, in the first half, `-b ≥ 0`. The second division on `b` occurs at line 68.

```text
t split
k 0 -1
t split
k 0 0 -1
t open 0
t eq
```

Why accept `t eq`? It requests a proof of equality; it does not grant one. Lines 20–25 show `a ≥ b` in the first case. Each `r` gives a constant followed by coefficients of `a` and `b`, with trailing zeros omitted. The expression must be nonnegative.

```text
r 0 1
r 0 0 -1
r -1 -1 1
s 0 1 2 1 1
s 3 1 1 1 1
q
```

Rows 0 and 1 say `a ≥ 0` and `-b ≥ 0`. Row 2 negates the goal: `b - a - 1 ≥ 0`. The first step adds rows 0 and 2 to give `b - 1 ≥ 0`. Adding row 1 gives `-1 ≥ 0`, a contradiction. Lines 26–31 establish the reverse inequality. The certificate then connects the mathematical result to the masked sum. Neither the existing arithmetic rule nor the machine model changed.

## Results

The table gives the instruction count and code bytes, return offsets in bytes, directed search requests, certificate items, arithmetic steps and certificate bytes. An item is a tag, a `k` row or a complete arithmetic refutation; a step is an `s` line. A request is a call to the interactive proof session, including the final answer, not a measure of verification work. Both verifiers gave **shown** on every directed proof.

| Function | ISA | Code: insns / B | Returns | Requests | Items | Steps | Proof B | Automatic |
|---|---|---:|---|---:|---:|---:|---:|---|
| adjust | x86-64 | 9 / 26 | 25 | 19 | 18 | 12 | 820 | shown |
| adjust | AArch64 | 6 / 24 | 20 | 19 | 18 | 12 | 578 | shown |
| either | x86-64 | 20 / 58 | 31, 57 | 46 | 44 | 29 | 1572 | shown |
| either | AArch64 | 14 / 56 | 28, 52 | 46 | 44 | 29 | 1494 | shown |
| changed | x86-64 | 4 / 11 | 10 | 29 | 30 | 41 | 2204 | no proof found |
| changed | AArch64 | 4 / 16 | 12 | 29 | 30 | 41 | 2192 | no proof found |

**First registration (`e883363`): the prediction failed.** `adjust` computes `x + 19*c` where `c` is a bit. `either` uses the same argument at two sites, with different inputs and instruction sequences. Only `side` may determine the machine branch. The goal `c == 0` becomes an order question (`need below`) because `bitCmp` recognizes a bit compared to zero. Automatic search already splits here. All four pairs of certificates matched byte for byte. The two sites of `either` used columns 6 and 1 on x86-64, 1 and 3 on AArch64, taken from the goals rather than an argument table.

**Follow-up (`3718807`): the prediction held.** The goal was `need compare` on `-v6 + v7` on x86-64 and `v0 - v1` on AArch64. Both automatic attempts compiled and stopped at this comparison. The directed producer chose the operand cases above. Both targets used contract `2odwsvgzjoia3ehmrp7epdqvemkwsqbafj6cmqfcx7iqi3y7ctsq`.

In every comparison we fixed the expected contract, object and decoded statement before proof construction and compared the full object bytes and statements again after automatic search. The directed producer did not read the automatic proof. Both verifiers rejected all 20 negative controls: removing a split, choosing the wrong column or omitting the last case on each object, plus widening `adjust` on each ISA to admit `c = 2`. The wider contract kept the code bytes, but the code adds 38 where the specification says 19. We also enumerated all four pairs of bits in Python as a separate mathematical test.

**Scope.** This is one small, deliberately selected example on two targets. It shows that a proof decision can matter without a code change. It does not measure cOder productivity, rule out a simple automatic strategy, or justify a new keyword. The [earlier experiment](results-contract-evidence.md) reused arithmetic; here we reused a way of choosing cases. The Python driver is specific to these examples. Bob need not run it to verify the certificates.

## Separate finding: positional arithmetic references

The registered proofs give actual starting rows (`r`). In an extra diagnostic on `either`, we replaced the starting rows of just one refutation at a time with their indices (`p`), holding its steps and every other item fixed. Lean accepted all 21 variants per ISA. Rust rejected 17 on x86-64 and 18 on AArch64. These counts concern only the extra diagnostic, not the table above.

For example, the first dead branch uses `p 17 0` on x86-64 and `p 63 0` on AArch64. Lean's `assume` puts the branch facts first. Rust's `refute_dead` passes them last. Even when that branch keeps its explicit rows, changing just the next refutation to indices also produces disagreement. Repairing only the dead branch would not suffice. **Positional portability remains blocked.** This is a difference in which facts the same indices select, not evidence of a false arithmetic conclusion. This study changes neither verifier nor the accepted formats.

## Reproduce

With the project tools built, run the first command from the repository root with a new directory. To reproduce the historical positional comparison, build the tools at `bb14724` and run both commands there. Later tools accept only explicit premises.

```sh
python3 paper/EXPERIMENTS/proof_choice.py results
python3 paper/EXPERIMENTS/proof_choice.py --positional results
```

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/proof_choice.py) disables the proof cache. It prints the request that motivated each split. In contrast, `results/changed/arm64/changed.txt` shows what the verifier asks at each prefix of the finished proof, alongside the certificate lines and instruction offsets. At line 14 it asks for the specification, not the comparison: the producer backed up before opening the definition. The automatic diagnostic is in `changed.auto.log`.

*Ode stands for Oh, Do Explain.*
