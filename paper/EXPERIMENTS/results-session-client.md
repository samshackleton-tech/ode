# The caller owns the next move

The [machine-session test](prereg-machine-session.md) starts with a question after every return: *can the client legally make the next call?* In particular, the first successful query does not end the session. A client can ask again or choose a new byte based on that answer.

[SessionClient.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SessionClient.lean) expresses this client in the model of the machine. `Plan` is a finite tree: stop, feed a byte, or query and branch on the byte returned. `Agreement` requires the right answers throughout any such tree. The same three entries serve the whole tree. `Delivery` also requires equal instruction and address traces for two calls of the same operation with the same placement, cell roles, data bases and prior trace. It does not require two clients to choose the same next action after different answers.

`Call` enters a program by name with the C argument registers and return convention, retaining actual memory. It requires `Loaded`, `clear`, `pre`, exact read and write permissions and `RunsPlain`. Its continuation receives the actual return state, the original postcondition, the right control and stack positions, and preservation of every byte outside the destination. There is no destination for a query. `available` constructs a starting state from any memory by preparing the return slot. The environment supplies each transfer of control and the argument registers; no native calling sequence is proved by these definitions.

`joint` derives `Agreement` from three call obligations with **one** representation relation. `close` shows how to use the [earlier history law](results-xor-client.md) when the operations have been proved for all byte states. The client neither chooses an encoding nor combines independently chosen witnesses. The obligations about real implementations, including the trace part of `Delivery`, remain to be proved.

## Frozen inputs

These are SHA-256 digests from before writing the machine suppliers. The test driver uses one already compiled executable per host and three fixed entry offsets, 0, 256 and 512, relative to the start of a test image. The model uses origin 4,096. The driver is a hardware test; its calls are not the proof of `Agreement`.

| File | SHA-256 |
|---|---|
| `SessionClient.lean` | `faff0c08038e211449da4a21e8055209ef36ca962620792bb36b93ee87e11f17` |
| `SessionClient.olean` | `2c5cf1c10e59cce9524f2fd8f02698dfbc22cd4a74cd28baf0a4cb92d61da981` |
| [session_native.py](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/session_native.py) | `3e5f615cbb4191fd3f3dba8b423d1dc78822607776bb07298f5c4a1eaa020722` |
| `client.c` | `3e9f8745aa95c798e58344ca8f569d71b8f07e0f02fcffc5fe839a9c8309b3fc` |
| Linux x86-64 `trial` | `73b855b69c1ad4028784bb0aa3e4e30898420624b1b38d676d12faca4fdf8ff0` |
| Apple silicon `trial` | `a1f386708ebad49d64f1a2d55e28f152a6957d7f7eb147e6279c67682f4d0f97` |

The following five concrete descriptions are expectations for the **evidence**, not part of the caller theorem. The feed contract is common; the start and query contracts differ. Require the listed canonical IDs on both targets. Both triples must establish the same session agreement.

| Action on storage | Contract ID |
|---|---|
| Store 0 | `upoqtwz5g54iu6pdfpj553iyomv36a5th6aab5kzauljkhd2ykpq` |
| Store 255 | `cmimpap6hr3xp5iqnugaftrectgtasiyiljzycsuxdbvhrq52vfa` |
| Store old byte XOR input into the other cell | `yzj6o63txuhqushognpxkhphsjatlkursu226bjfdbycedqdrh7q` |
| Return the byte | `pen57mgxaktmtlccyhn5kbrkjaugmqsv3decgfn3m6on76563opq` |
| Return the byte XOR 255 | `uqbvcou6i5kglzt54yg3a54qdvi7u3tauzg4n2b6guhnhyl6nuja` |

Build `SoundTop`, `Reader` and [the earlier client module](results-xor-client.md#freeze) first. From the root:

```sh
(cd proof-core && lake env lean -R ../paper/EXPERIMENTS \
    -o .lake/build/lib/lean/SessionClient.olean ../paper/EXPERIMENTS/SessionClient.lean)
python3 paper/EXPERIMENTS/session_native.py DRIVER
```

Both hosts compiled the client. Four axiom reports use only standard axioms. Six changes broke the intended proofs, including writing during a query, retaining the wrong live cell and supplying the wrong return address. For the last control the first proof tried to reduce a full memory expression and reached the work limit. Rewriting by `load_store_same` reduced the question to `3073 = 3072` without changing any budget.
