# Nine messages, but how can the sender choose one?

A UTF-8 validator has read some bytes. The only question it answers is whether the sequence so far is a complete, well-formed string. Now another implementation must take over.

**Nine possible messages are necessary and sufficient.** Yet a sender arriving with just one live validator, no record of earlier inputs and no access to storage cannot always choose the message. Even permission to destroy the session by feeding test bytes does not suffice. Two independent validators at the same prefix do suffice.

These are theorems for the [frozen agreement](results-continuation.md), not inferences from a state count in a particular implementation. The service accepts any input byte and continues to answer queries, including after an error.

## Why one session cannot suffice

Consider three possible prefixes, written in hexadecimal:

- `E0` needs a second byte in `A0`–`BF`.
- `ED` needs one in `80`–`9F`.
- A bare `80` can never be repaired by appending bytes.

All three answer no. The first byte the sender tries must spoil at least one of the first two cases: their ranges are disjoint. That case and the bare `80` now have identical futures. No further questions can tell them apart. But before the test they needed different messages, since one could be completed and the other could not.

`one_session` applies [a general argument](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Continuation.lean) to every finite plan. The sender can ask as many questions as it likes, choose the next input from the replies and even start over from empty. It cannot return to the original prefix. The impossibility holds for **any** message space, however large.

## What two sessions can tell us

On one session, ask immediately and after each byte of `80 80 80`. On the other, enter `A0 80 80`, asking after the second and third bytes. Each row below gives one possible future, a short prefix representing it, and the six replies in that order. `1` means yes. An ordinary continuation byte is in `80`–`BF`.

| What the prefix needs next | Representative | First session | Second session |
|---|---|---|---|
| At a character boundary | Empty | `1000` | `00` |
| No completion is possible | `80` | `0000` | `00` |
| One ordinary byte | `C2` | `0100` | `00` |
| Two ordinary bytes | `E1` | `0010` | `10` |
| Three ordinary bytes | `F1` | `0001` | `01` |
| `A0`–`BF`, then one ordinary byte | `E0` | `0000` | `10` |
| `80`–`9F`, then one ordinary byte | `ED` | `0010` | `00` |
| `90`–`BF`, then two ordinary bytes | `F0` | `0000` | `01` |
| `80`–`8F`, then two ordinary bytes | `F4` | `0001` | `00` |

Every row is distinct. The sender identifies the row using the replies alone. The receiver starts fresh and enters the representative, which takes **at most one byte**. The representative need not be a valid string in isolation. It must admit exactly the right continuations. For instance, a lone `C2` and the partial sequence `E1 80` have the same future.

## Why these rows are exact

[Utf8Transfer.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Utf8Transfer.lean) gives each phase a meaning as a set of possible suffixes. The starting phase means the grammar of complete strings. `shift` proves that taking a byte step leaves precisely the language of suffixes that can follow that byte. Induction gives `implements` on every finite input. This connects a concrete validator to the independent grammar rather than defining validity by running the validator.

Equal phases imply equal futures. Conversely, any two prefixes with equal futures give the same answers to both plans. Since the six answers recover the phase, those prefixes have equal phases. `exact_phase` proves both directions. `recover` shows that *any* sufficient message determines the phase. All nine phases occur, so `required` rules out fewer possibilities and `eight_fail` rules out three bits. The ordering of the table does not prescribe any implementation’s encoding.

`handover` allows different implementations for the two old sessions and the fresh receiver. It preserves the result of every later plan, even when a reply determines the next input. The two old sessions must begin at the same prefix and advance independently. An agreement to validate one stream does not grant a right to copy a representation or promise a second session.

The sender could instead have tracked the phase as bytes arrived. A service could also agree to export it. The minimum content would be the same. **What the receiver needs and what the sender is allowed to do to obtain it are different questions.** Nothing here requires all validators to provide a handover operation. The result concerns the stated replies, not timing, memory layout, code point counts, normalization or error recovery.

## Reproduction and controls

The grammar and general argument were published at `eff98d5` before the validator. [Build those modules](results-continuation.md#freeze) first. From `proof-core/`:

```sh
lake env lean ../paper/EXPERIMENTS/Utf8Transfer.lean > utf8.log
python3 ../paper/EXPERIMENTS/utf8_controls.py utf8.log
```

The Lean program prints the representatives, reply patterns and all 2,304 single-byte transitions. [The independent test](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/utf8_controls.py) uses Python’s strict UTF-8 decoder to identify every successor from its six replies. It also checks all two-byte strings followed by zero, one or two `80` bytes (196,608 cases) and all 1,112,064 Unicode scalar encodings. Linux x86-64 and Apple silicon produced the same module and transcript. Twelve proof changes and 99 changes to the observations were detected. All 12 axiom reports use only standard axioms.

The first proof split the whole leading-byte decision tree for every grammar row and reached Lean’s work limit. Discharging the relevant comparisons directly in each row avoided that product. A separate one-byte lemma handles the remaining continuation positions. No proof budget or grammar changed. The [registration](prereg-utf8-transfer.md) concerned the mathematics; these are not machine-code verdicts.
