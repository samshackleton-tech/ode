# A tar reader with two suppliers

Carol wants a library that reads the path and size from a tar header. Bob writes the reader. Alice supplies a function it calls. Can Carol check their work without relying on either of their compilers?

Take a header with prefix `docs`, name `report` and file size 42. Here is what three libraries returned on both x86-64 and AArch64. Ode's Lean and Rust verifiers accepted each library **against its own contract**.

| Library | Path | Size | Meets the contract Carol chose? |
| --- | --- | ---: | --- |
| Scan the prefix in a loop | `docs/report` | 42 | Yes |
| Test for an empty prefix first | `docs/report` | 42 | Yes |
| Change both code and contract to use a dot | `docs.report` | 42 | **No** |

The first two libraries use **the same caller code and proof records, byte for byte**. Bob proved his part before Alice built either version. The third library shows why Carol chooses her own contract.

## What Bob can prove first

The prefix occupies bytes 345 through 499 of a 512-byte header. To find its length, Bob subtracts 345 from the position of its first zero byte, or from 500 if the field is full. He asks Alice to supply the function that finds that position.

```ode
extern "C" fn end_of_prefix(s: &[trace u8]) -> trace u64<345..501>
    requires s.len == 512
    ensures result == spec.terminator(s,345,500)
    stack(0)
```

`spec.terminator` defines the position. The range includes 345 and excludes 501, so the subtraction cannot go below zero. `trace` lets the input and result affect branches and addresses. `stack(0)` gives the function no stack space of its own.

Bob compiles and proves eight functions on the condition that Alice keeps this promise. The ordinary audit rejects this as a delivery because the ninth function is missing.

Alice then builds two versions of that function. The [assembly step](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/tar_join.py) binds her local names, places all nine functions and checks each complete library. It has no Ode source, compiler, prover or proof cache. Changing the supplier moves Bob's functions but takes no new proof search.

## What Carol can check

Carol chooses the [header contract](tasks/ustar_file.json) and [equations](tasks/ustar_file_spec.ode) before receiving a library. Each delivery is one ELF64 object. A separate installation of `ode audit` checks all of its code against her contract using only the proof inside that object. Neither producing toolchain is needed.

There is a second question: do the equations mean what Carol wants? [A separate description in Lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/TarMeaning.lean) starts with functions on bytes. The proof connects the ten definitions in the [equations](tasks/ustar_file_spec.ode) to that description. The dot library fails this comparison too.

For **every input of 0 to 512 bytes**, [the theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/TarDelivery.lean) gives a valid arrangement of registers and memory and an execution that returns in Ode's model of the processor. For any valid arrangement it specifies the size, all 256 output bytes and which memory must be preserved. A short or invalid header gives the error code 2³³ and 256 zero bytes. A path of 155 prefix bytes, one slash and 100 name bytes fills the buffer without a final zero.

This is a regular-file header reader, not an archive extractor. It copies path bytes literally. Branches and addresses may depend on the input. The proof does not say a path is safe to use on a file system.

## Reproduce the example

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/tar_delivery.py) creates `readers` with four libraries and Carol's `.ocl` contract. The final audit checks one library against her chosen contract ID and should report `VERDICT: shown`.

Run from the repository root with Python 3, Lean with Lake, Cargo and a C compiler. Use a directory name that does not yet exist.

```sh
(cd proof-core && lake build && lake build ode-draft)
(cd proof-core/verify2-rs && cargo build --release --locked &&
    cargo build --release --locked --features workshop --bin ode-draft2)
python3 -B paper/EXPERIMENTS/tar_delivery.py readers
./ode audit readers/scan-x86_64.o --verifier both \
    --expect-contract x5w2xjlt3kjw3tmt5qzxhsze7nvglwyqtv4mli5ptea2ogoqwcjq
```

Look for four `CLOSED` lines, one for each supplier and target. The `STOP` lines are deliberate tests. For example, `STOP arm64-other meaning` says that the equations in the dot example differ from the ones Carol specified.

<details>
<summary>Evidence and limits</summary>

The driver compares the two verifiers' input statements, instruction tables and proof records. It checks the premises of [the substitution theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Substitution.lean) on the decoded functions at the offsets in the object. The theorem covers each library's execution and trace, not equality of traces between the libraries. One author wrote both sides; this tests separate builds, not independent authors. The assembly step is specific to this example.

Without the lower bound of 345 neither verifier accepts Bob's proof. A bound of 346 rules out Alice's answer for an empty prefix. Assembly also stops on a supplier with identical instructions but a different stack allowance.

The table counts instructions in the nine functions, bytes in `.text` including alignment, and bytes in `.ode.proof`.

| Object | Instructions | Code bytes | Proof bytes |
| --- | ---: | ---: | ---: |
| `scan-x86_64.o` | 283 | 1,089 | 25,012 |
| `empty-x86_64.o` | 288 | 1,121 | 25,251 |
| `scan-arm64.o` | 285 | 1,212 | 26,928 |
| `empty-arm64.o` | 290 | 1,228 | 27,223 |

The x86-64 Linux and Apple Silicon builds produced identical files. Each host ran the libraries for its own processor. In addition to the example above, each library passed [2,050 native tests](tasks/ustar_file_native.c) and 31,200 more: 156 prefix lengths × 100 nonempty name lengths × two fillings. Linux links the object; the Apple test applies the internal branch relocations and runs the code in memory.

Carol still relies on the shared Python front end to turn the object and the contract into the statement the verifiers see. Lean proves soundness for the decoded machine, not the ELF reader, the linker, the loader or the processor. Native tests exercise that connection; they do not prove it.

</details>
