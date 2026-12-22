# The fifth word ends at byte 39

The [two packing contracts](results-two-entries.md) let the caller supply just five words. **One Lean proof now connects both the 40-byte and 48-byte contracts to the same integer remainder.** Both ordinary verifiers gave `shown` on all eight new objects. Each also passed 128 tests on the corresponding processor.

## Two different questions about size

The specification reads a word at each of the offsets 0, 8, 16, 24 and 32. The last read needs bytes 32 through 39. Let `width` be the input size Bob asks about.

* **Is it this interface?** `Layout` requires the decoded argument to be exactly `bytesConst width`. A promise for a caller supplying 48 bytes does not serve a caller who supplies 40.
* **Do the reads fit?** `read_value` proves each eight-byte read with `offset + 8 ≤ width`. The premise `40 ≤ width` suffices for all five. It is not a substitute for the first test.

[Theorem `Reduction.from_verdict`](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ReductionMeaning.lean) retains the [earlier machine hypotheses](results-reduction-bytes.md). `Linked` places the named instructions in a model world. `verdictAll` accepts the job. `covers` checks the selected export, the requested width, the resolved mathematical definitions, the five field bounds and the output clause. For every loaded entry satisfying clearance and the precondition, `RunsPlain` gives the original permissions and postcondition, **and** this equality:

```text
yi = load(entry memory, input address + 8*i, 8)    for i = 0 through 4
x  = y0 + B (y1 + B (y2 + B (y3 + B y4)))       where B = 2^51

load(final memory, output address, 32) = x % (2^255 - 19)
```

Both addresses come from the registers at entry. The loads are little-endian. The proof of the number needs no sixth input value. The older contracts still require the storage they specify. The folded temporary still has its carry in either program.

## What distinguishes the two claims

The [comparison](prereg-five-words.md) used eight distinct objects but only four distinct decoded statements: two call orders on each architecture. The separate and shared layouts of a given build give the same statement. We compared every reconstructed statement and every proof record with the pinned files.

The table counts applications of the numerical argument, **not** machine verdicts on altered programs. Each column is a requested input extent.

| Jobs | 40 bytes | 48 bytes |
|---|---:|---:|
| Eight two-entry jobs | 8 | 0 |
| Four original six-word jobs | 0 | 4 |

On separate statement copies, reordering the definitions preserved all eight applications. All 64 changes to scalar dependencies and all 80 changes to wrappers or interfaces broke the application. In the latter 80 cases the scalar test still passed. Selecting a helper or an absent name also failed. The earlier 56-byte substitution still failed the 48-byte test.

Five changes to the Lean argument failed for distinct reasons. Allowing seven bytes for a read lost the last byte. Interchanging the reads at 8 and 16 supplied the wrong limb. Allowing 39 input bytes lost room for the fifth bound. Fixing the argument at 48 lost equality with the actual environment. Omitting offset 32 lost the fifth bound itself. The final proof uses only the standard Lean axioms. The earlier [domain and trace comparison](results-reduction-trace.md) reproduced all 121 files exactly.

## Hardware and limits

Each new build ran on Linux x86-64 or Apple Silicon after fresh audits of the pinned objects and certificates. The C caller supplied a five-word array. For each of the [128 integers](prereg-reduction-component.md) it compared the four output words with an independent integer remainder, checked the whole input and checked two words flanking the output. All 512 cases on each architecture passed. Six earlier six-word builds also passed their 1,024 cases each.

These are tests, not proof of a physical link or of the absence of an extra read. The numerical theorem is conditional: it does not establish that every number has a suitable entry, or that a model world places both packing names at the same address. The earlier entry construction still tests for 48 bytes. This result concerns the separate reducer, not all of X25519.

Run [five_words.py](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/five_words.py) with `math TWO_ENTRIES_BUILD`, then `native TWO_ENTRIES_BUILD x86_64` or `native TWO_ENTRIES_BUILD arm64` on the corresponding host. The directory is the output of [two_entries.py](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/two_entries.py). No verifier, model or proof format changed.
