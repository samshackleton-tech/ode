# Who proves that the bit comes back?

The [last experiment](results-bit-delivery.md) left a puzzle. Bob’s program calls a sender, passes the reply to a receiver and returns the result. It must echo the original bit. We changed one call target so that both calls went to the receiver. Both verifiers refused the old proof. Six such programs still gave the right answer on 0 and 1.

**All six meet the full echo contract.** A new producer, Dave, supplied a proof for each, accepted by both verifiers. He changed no byte of those six objects. He kept both suppliers’ contracts and proof sections. He replaced only the caller’s deductions. Neither Dave nor Carol ran automatic proof search.

Those deductions take **23 or 43 arithmetic steps**. There is also a six-step argument common to all six programs. Why the difference?

## Ask for less

Dave’s caller does this:

```text
y = receive(x)
z = receive(y)
return z
```

For the arithmetic, it is enough to know one thing about `receive`: **on a bit, return that same bit**. The machine conditions matter too. The operation takes and returns a 64-bit word in the prescribed registers, needs no stack below its entry pointer and keeps the input out of the instruction and address trace. The caller reserves 16 bytes.

Here is the whole argument on numbers. Each row adds two known inequalities to obtain the middle column. Add the denial in the last column and the answer is `−1 ≥ 0`, a contradiction. That takes two additions per row. The first row establishes that the second call is legal. The last two give equality at the return.

| Add these nonnegative quantities | Sum | Denial, also claimed nonnegative |
|---|---|---|
| `1 − x` and `x − y` | `1 − y` | `y − 2` |
| `x − y` and `y − z` | `x − z` | `z − x − 1` |
| `y − x` and `z − y` | `z − x` | `x − z − 1` |

We tried the same argument on 36 programs: nine pairs of contracts, two instruction sets and two call plans. The plans call either the receiver twice or the sender twice. **All 36 caller proofs check** if we grant that the operation called twice returns its input bit. For 30 of them the premise is false. One legal execution of each gives a wrong answer. If the operation supplied the promise, the caller would have to give the right one. This rules out both the premise and any complete proof of echo for the same linked programs, entry and contract with empty lists of definitions and read-only data.

## Who can supply the promise?

The four [receiver contracts](prereg-bit-link.md) cover numbers from 0 through 3. Think of the two bits as a value and a tag, in that order. The number 1 is `01`: a tagged zero. Receivers 1 and 3 understand that tag and return 0. Receivers 0 and 2 return 1. All four return 0 on input 0 and 1 on input 2.

These are the largest initial ranges of inputs on which **every implementation** of each commission must return its input. The last column gives a legal call that prevents any extension of that range.

| Receiver | Identity on | First contrary return |
|---|---|---|
| 0 or 2 | 0 and 1 | 2 gives 1 |
| 1 or 3 | 0 only | 1 gives 0 |

This follows from a more general result in [BitPromise.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BitPromise.lean). Suppose a program meets a scalar contract for every 64-bit word below `m`. Ask for another expression for the result on the words below `n`, where `n ≤ m`. Keep the machine conditions above, with no buffers, definitions or read-only data.

* If both expressions give a common value on every word in the smaller range, the program supplies the second service. The proof transfers permissions, preservation and the trace guarantee as well as the numerical result.
* Conversely, put the programs at or above 4,096, as in our study. Every word in the intersection of the two domains has a legal entry. If the same entry point supplies both services, both expressions must describe the value in the **same register at the same return**. So they agree throughout the intersection.

`restrict` proves the first direction. `overlap` proves the second without assuming an order on the two bounds. `supplies` and `outside` apply the result to the actual receiver promises and exhibit the first contrary execution. No contract identifiers were equated. Two different promises can hold of the same code.

## Keep the original contracts

The ordinary proof file still states the receiver’s original expression. For receiver 2 it is `floor((a + 3) / 4)`. For receiver 0 it is `floor((a + 1) / 2) mod 2`. So the caller’s deductions must now establish what those expressions do on bits.

Dave can use one plan for both. Let `d` be 4 or 2 and `q = floor((a + d − 1) / d)`. The division gives `a ≤ d q ≤ a + d − 1`. Since `0 ≤ a ≤ 1`, subtracting `d a` gives

```text
1 − d  ≤  d (q − a)  ≤  d − 1.
```

The only multiple of `d` in that interval is zero. Hence `q = a`. For receiver 0 the remaining division by 2 has quotient zero, so the remainder too is `a`. The [producer](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/bit_receivers.py) writes out the additions and integer divisions directly. No case split is needed in the proof or in the code.

Here are the counts for **one caller section**, including its header. Each argument has three groups of deductions. The step sequences match across processors; the numbered columns in the premises differ.

| Promise used by the caller | Premise rows | Steps | x86-64 bytes | AArch64 bytes |
|---|---:|---:|---:|---:|
| Identity on bits, conditional | 9 | 6 | 618 | 988 |
| Receiver 2, original contract | 25 | 23 | 2,215 | 3,709 |
| Receiver 0, original contract | 42 | 43 | 4,355 | 7,335 |

The six-step proof **moves** an obligation. It does not make it disappear. The [Lean replay](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BitReceivers.lean) proves the smaller promise from the receiver’s own verdict, then establishes the service using the common argument. The ordinary audit checks the longer argument against the original contracts. The table does not charge the first row for the separate Lean proof, and it gives no lower bound on proof size.

## What did Carol buy?

If she asked for echo, Dave delivered it. If she asked for the original sender followed by the receiver, he did not. `different` proves that **no replacement proof** can restore two distinct calls to code that calls the same operation twice.

The sender’s answer plays no role in the common argument. Its code is still in the object. Omitting its proof section fails every complete audit. Not relying on a function’s behavior to prove the result is different from omitting evidence for code in a delivery.

<details>
<summary>File comparisons, controls and replay</summary>

The [registration](prereg-bit-receivers.md) fixes the comparison. We reproduced all 36 changed objects, byte for byte, and all 72 previous model returns and ordered traces. Only cases 00, 02 and 22 with two calls to the receiver worked on each target. The digits give the original sender and receiver numbers. Bob’s [caller files](results-bit-client.md) were neither rebuilt nor given new proofs. We used no changed object on hardware. The theorems concern decoded programs, not the file readers, loader or physical processor.

We tried all six new caller sections on all 36 objects, keeping each object’s supplier sections. Of 216 comparisons, ten passed: the six intended matches and four exchanges between 02 and 22 on the same target. These exchanges used identical caller deductions. All 72 attempts to use a short argument directly against the original contracts failed, as did all 36 previous proofs. Both engines agreed. The separate audit installation needed only the object, proof and expected contract, with the [ordinary audit tools](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/delivery.py).

We increased the constant of each of 184 premise rows and the first multiplier of each of 178 steps in the six direct arguments, one change at a time. Both engines refused every change at the caller’s arithmetic. We checked 25 changes to the promise proofs and 24 to the delivery proofs. Of 58 changes to the decoded inputs and certificates, 50 stopped replay and eight CRLF copies gave the same report. All 12 axiom reports used only standard axioms.

Two builds on each of two hosts agreed byte for byte. The following SHA-256 digests identify the compact sorted [file maps](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/bit_client.py) or the individual log. The six object/proof pairs total 34,112 bytes. The two short arguments are laboratory inputs, not complete deliveries.

```text
36 earlier control objects   c3515388059bdf8643ed876d92cd0ba14a265e25624e7246ce3b9e7d031faf16
12 new delivery files        e2c54bb7eddbed0b4a2533603c7bc055d5c9102cc3e974790cde122d811d3f05
14 files with short proofs   e0cdb88c310e52f3245d059f906794b6368f3791ddccdef0f4a4903f9411c616
binding.log                  823621d6f2176167781510174500f8e411eddc1bb5cf809989a3a97ba42bf59b
```

From the repository root, use the saved `deliveries` from the [preceding study](results-bit-delivery.md) and a fresh `study` path:

```sh
set -e
export ODE_PROOF_CACHE=0
(
    cd proof-core
    lake build odeverify SoundTop
    cargo build --release --locked --manifest-path verify2-rs/Cargo.toml
    for m in Selected ContractFirst Substitution ReductionMeaning HelperDelivery Partners BitClient BitDelivery BitPromise; do
        lake env lean -R ../paper/EXPERIMENTS -o ".lake/build/lib/lean/$m.olean" "../paper/EXPERIMENTS/$m.lean"
    done
)
python3 paper/EXPERIMENTS/bit_receivers.py deliveries study
```

</details>
