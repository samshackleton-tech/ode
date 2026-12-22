# A test for what may be forgotten

A caller hands a live service to another implementation. Which differences between input histories can it afford to lose? For a deterministic service with one input operation and a query that changes nothing, there is a precise answer.

Write `F(x)` for the reply after the list `x`. Two prefixes `x` and `y` have the **same future** if

```text
F(x ++ z) = F(y ++ z)  for every further list z.
```

Here `++` concatenates lists. This is the familiar equivalence of prefixes in the Myhill–Nerode theorem for languages, with an arbitrary reply in place of acceptance. [Continuation.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Continuation.lean) proves the following results directly.

## Fixed suffixes cover adaptive clients

The empty suffix gives equal replies now. Entering the same input on both sides preserves equality of futures. It follows by induction that a caller choosing its next action from the replies cannot distinguish the two prefixes. It can feed, ask, restart from empty or stop with a result of its choice. Conversely any distinguishing suffix gives a plan: enter it, ask, and return the reply. `adaptive` proves the equivalence.

## Enough information, and no more

Suppose the message is the receiver’s only source of information about the prefix.

- **Enough:** equal messages imply equal futures. Otherwise a suffix distinguishes two prefixes the receiver cannot tell apart. Conversely, choose one prefix for each message that can occur. Replaying that representative on a fresh service works for every prefix giving that message. `message_iff` and `restart_iff` show that an arbitrary receiver gains nothing in message capacity over this form of restart.
- **No extra distinctions:** equal futures also imply equal messages. `minimum` gives a second test. The message must suffice, and it must be obtainable from *any* message that suffices, without consulting the original prefix. For the converse, take the other message to be the whole function from suffixes to future replies.

These results characterize information about histories, not a shortest encoding, a wire format or a way to eliminate irrelevant bytes from a binary. The existence proof chooses representatives mathematically. It does not give an algorithm for finding them or establish that a sender holding only a live session can compute the message.

**Can we just send the reply?** `current` proves this works precisely when there is a function of the current reply and one new input that gives the next reply. It works for the [XOR checksum](results-transfer.md). Here is a counterexample.

## A UTF-8 agreement before a validator

[Utf8Agreement.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Utf8Agreement.lean) defines a complete string as empty or a single well-formed UTF-8 character followed by another complete string. A service must answer yes exactly when the *entire* byte sequence so far is complete and well formed. The definition makes no choice of incremental state.

Both `E0` and `ED` by themselves give no. Append `A0 80` to each. `E0 A0 80` is well formed, but `ED A0 80` would encode a surrogate. `separate` proves the difference from the grammar; `no_answer` rules out sending only the current reply. Neither proof depends on an implementation. The existence of an implementation and the actual number of distinct futures are separate obligations.

The grammar follows [Unicode 17.0, Table 3-7](https://www.unicode.org/versions/Unicode17.0.0/core-spec/chapter-3/#G27506). We compared all 27 byte positions in its nine rows with [RFC 3629 §4](https://www.rfc-editor.org/rfc/rfc3629.txt) and the Lean constructors. All ranges agreed. This is a transcription check, not a formalization of the Unicode Standard.

## Freeze

The [registration](prereg-utf8-transfer.md) separates these arguments from the validator. Both hosts produced these SHA-256 digests before work on its implementation.

| File | SHA-256 |
|---|---|
| `Continuation.lean` | `db1faf9706f9af966af00e644e60419807f18c28324c01f393ad0e50522edc69` |
| `Continuation.olean` | `e7acfc198a2f81ab4994b6b102f032fd1343a614e56c3b2c31d780e2f7205992` |
| `Utf8Agreement.lean` | `a5635996e79a724acf5b7efeed3a335ddb0e11569428c5e04a7874d58fdc1055` |
| `Utf8Agreement.olean` | `2062b9f05fae5a4560ba754c753ff3c3008a3828931d1c0c571d2f9d9072bacc` |

From `proof-core/`:

```sh
mkdir -p .lake/build/lib/lean
for m in Continuation Utf8Agreement; do
    lake env lean -R ../paper/EXPERIMENTS -o .lake/build/lib/lean/$m.olean \
        ../paper/EXPERIMENTS/$m.lean
done
```

All 14 axiom reports use only standard axioms. Twelve changes broke the intended proofs, including prepending rather than appending input and accepting `A0` after `ED`. In the first proof of rejection, simplification left comparisons of byte values. Integer arithmetic settled them without a change to the proof budget.
