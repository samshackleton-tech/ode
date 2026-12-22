# What a spare bit buys

Can the client depend on a checksum without knowing how it is stored? Yes, in the [sequential model](prereg-accord-xor.md). There is a single observable demand: after **every finite sequence** of input bytes, a query returns their XOR, starting from zero. The query leaves the state alone. No other writer intervenes.

The [client proof](results-xor-client.md) was compiled and published at `458d3a6` before writing [the suppliers](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/XorSuppliers.lean). It proves that the history law is equivalent to the existence of one relation preserved by the three operations. We can leave that relation out of the statement of the law. Neither a nominal type for each implementation nor a registry of compatible pieces was needed.

## The operations have to work together

Each row describes one complete implementation. All rotations are within a byte.

| Representation | Initial byte | Update with `b` | Query |
|---|---:|---|---|
| Direct | 0 | XOR with `b` | Return the byte |
| Complement | 255 | XOR with `b` | Return its complement |
| Rotated | 0 | XOR with `b` rotated left one place | Rotate right one place |

`supplied` proves the history law for each row. `replace` uses the earlier client theorem: given the same choice function, the same sequence of answers results from using any of the three for the whole session. This holds at every finite length, even when the choice of each new input depends on the previous answer.

What if we choose the three columns independently? For example, initialize and query as in the first row but update as in the third. After input `1`, the cell contains `2` and the query returns `2`. Every operation belongs to a correct implementation. No relation can satisfy the joint laws for this combination: those laws would imply the right answer for `[1]`.

`classify` proves a complete classification for these candidates by cases. Of 27 choices by origin, 12 give the wrong answer on the empty input and seven more fail on `[1]`. The other eight satisfy the full agreement. These are not eight distinct algorithms. For example, the first two rows have identical updates.

## The right answer with the wrong evidence

Use direct initialization and query with the complement supplier’s update. The result is correct. We gave Lean the same obligation about these exact operations four times. Only the proof term varied.

| Offered evidence | Result |
|---|---|
| A joint argument for the mixture | Accepted |
| The direct supplier’s proof for its whole service | Accepted: the triples are equal by definition |
| A proof that every operation occurs in some correct service | Refused: the fact concerns the parts, not their agreement |
| The complement supplier’s proof for its whole service | Refused: different operations |

The third failure is more than an inconvenience about proof terms. `no_rule` proves that the proposed inference from the three individual facts would be false in general. Conversely, a receipt for an entire collection need not come from the person who assembled it. It must establish the claim for that collection.

## Where the theorem stops

- **Observation.** After initialization, a direct read of storage can give 0 or 255. The query gives 0 in either case. The client theorem preserves the sequence of query results. It says nothing about clients that inspect raw storage, instruction addresses or timing.
- **Interference.** After input `1`, another update through an alias can change the answer to 0. The old conclusion about the original client’s inputs does not survive that action.
- **Live replacement.** Feeding `1` to the direct implementation and querying the live byte as a complement gives 254. Substitution before initialization is not migration.
- **One-byte storage.** A service that just remembers the last input passes every test through length one. It fails on `[1, 0]`. In contrast, the client proof establishes sufficiency through length two for every deterministic service with precisely this state space and interface.

Give the supplier **one extra bit**. Three separate witnesses locate the role of the storage bound.

1. `spare` never sets the bit. With the bit set, updates do nothing. It meets the history law from initialization but violates the update equation over all possible storage values.
2. `delay` sets the bit when entering a byte with a nonzero running checksum. Once set, it ignores further updates. It passes all 65,793 inputs through length two. On `[1, 0, 1]` it returns 1, not 0.
3. `spareCopy` preserves the bit and updates correctly in either half of storage. One valid relation includes just the states with the bit clear. Another includes both halves. The client needs neither choice.

This shows why an agreement should distinguish the results required of legal calls from a convenient invariant used to prove them. The experiment has a byte domain, total functions, sequences and equality in Lean. It does not establish that all interfaces can dispense with types, nor does it verify a memory protocol or compiled instructions.

## Reproduction

First [compile the client](results-xor-client.md#freeze). Then, in `proof-core/`, run:

```sh
lake env lean -R ../paper/EXPERIMENTS -o .lake/build/lib/lean/XorSuppliers.olean \
    -c XorSuppliers.c ../paper/EXPERIMENTS/XorSuppliers.lean
lake env leanc -c XorSuppliers.c -o XorSuppliers.o
lake env leanc XorClient.o XorSuppliers.o -o trial
./trial > result.txt
python3 ../paper/EXPERIMENTS/xor_controls.py result.txt
```

The two hosts retained the frozen module, C text and corresponding client object. Linking without that object failed on the client symbol. On Linux x86-64 and Apple silicon the executable produced the same 27 rows. For each triple [an independent calculation](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/xor_controls.py) checked the empty answer, answer on `[1]`, discrepancy counts from all one- and two-byte inputs, and nine answers from the adaptive client. The executable evaluated 1,776,411 short histories per host. All eight successes gave `0 8 7 10 5 12 3 6 1` in the feedback test.

The first case proof left a named predicate folded, so Lean could not synthesize the finite decision. Stating the two equations directly fixed the proof. The first mutation script matched two rotation expressions; narrowing the edit to the supplier isolated the intended fault. Ten changes to implementations, observations or assertions broke the intended proofs. All 15 supplier axiom reports use only standard axioms. Counts and executable tests are separate from the theorems.
