# One hash program, two independent builds

Carol wants a Linux program that reads standard input and writes the BLAKE3 hash as 64 lowercase hex digits and a newline. Alice supplies a streaming library. Bob supplies the runner that reads, calls the library and prints the answer. **Neither build needs the other party's code, proof or binary.**

Carol chooses two contracts:

- **[A: library](orders/stream/x86_64/)** collects five function contracts: initialize a table of chaining values, copy that table, compute a new chaining value, store it, and finish with the last chunk. Each file's name is its contract ID plus `.acc`.
- **[B: executable](carol_b3stdin_stream_x86_64.acc)** defines the required output from the input bytes. The runner must meet B assuming the library meets A. In particular the stack space it uses plus the space required at each call must fit B's budget.

Give Alice A. Give Bob A and B. For x86-64 Linux with AVX, start at the repository root with these paths:

```sh
A=examples/b3stdin/orders/stream/x86_64
B=examples/b3stdin/carol_b3stdin_stream_x86_64.acc
```

Build [the two verifiers](../../docs/ODE-FOR-AUDITORS.md) and `odeprove`, the tool Alice and Bob use to find proofs:

```sh
(cd proof-core && lake build)
(cd proof-core/verify2-rs && cargo build --release --locked)
```

## Bob can go first

Bob builds the runner, including his hex encoder. Carol checks the file he sends, `runner.a`, before any library arrives.

```sh
./ode build-runner --target x86-64 --requires "$A" --contract "$B" --out runner.a
./ode audit runner.a --requires "$A" --contract "$B" --verifier both
```

Look for five `REQUIRES` lines and `CONDITIONAL`. The runner has a proof **if** those five promises are kept. The audit requires an explicit `--requires` for this conditional check. Its `--json` result lists the required IDs and leaves `verdict` as `null`: there is no finished program yet.

## Alice can go first instead

Alice implements the C entries in her own namespace. Carol checks the exact set of functions she ordered. The library audit needs neither B nor the runner.

```sh
./ode pack examples/b3stdin/alice_blake3_stream.ode --target x86-64 \
    --contract "$A" --verifier both --out library.a
./ode audit library.a --contract "$A" --verifier both
```

## Carol links and runs

Carol needs no compiler or prover. The linker checks both deliveries, resolves calls by full contract ID, and checks the finished static executable before writing it. Carol can repeat the last audit using just the program and B.

```sh
./ode link-exec --runner runner.a --library library.a --requires "$A" \
    --contract "$B" --verifier both --out b3stdin
./ode audit b3stdin --contract "$B" --verifier both
printf abc | ./b3stdin
```

The audit should report `VERDICT: shown` and cover all of `.text`. The hash should be:

```text
6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85
```

To swap suppliers, repeat Alice's step with [the second implementation](alice_blake3_stream_alt.ode), then Carol's step. Keep `runner.a` exactly as it is. For AArch64 use `--target arm64` and [A](orders/stream/arm64/) and [B](carol_b3stdin_stream_arm64.acc) for that target. These are Linux programs; build and verification can run on another host.

<details>
<summary>What the files contain and what the proof covers</summary>

Each `.a` is a Unix archive of ELF64 objects with numbered members. Each object carries its own `.accord` and `.accord.proof`. There is no separate proof file. The runner archive starts with `_start`; its local functions have bodies and proofs. Only the selected library symbols can be left for later. A differently ordered library is fine. A missing or extra member, the wrong architecture, a different stack promise or an altered proof can stop the handoff even if the filenames look right.

Both verifiers check the runner against the exact bytes of B. At link time the decoded entry instructions and call bindings must survive relocation. Both verifiers then check all the functions and the entry again, with no assumptions about missing code. [The Lean argument](../../proof-core/SoundLink.lean) shows why a verified library with the required bindings suffices for the same decoded caller at its final address. [The integration test](../../lang/test_b3stdin_exec.py) exercises both delivery orders in separate installations. It tests the information needed by the builds, not the independence of two authors.

B covers finite inputs up to 2⁶⁴ − 1 bytes, short reads and writes and the modeled I/O errors. This is the standard-input operation, not the file, option or manifest interface of `b3sum`. For the conclusion about the actual process, Carol still relies on the shared front end for the library contracts, ELF decoding and binding, on the instruction tables, and on the [Linux and processor assumptions](../../docs/ODE-FOR-AUDITORS.md#auditing-standalone-static-linux-elf64-executables-et_exec). Carol keeps her own copy of each contract.

</details>
