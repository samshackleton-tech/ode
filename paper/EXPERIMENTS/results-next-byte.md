# The byte after the input can be the first byte of the answer

Put the input at address 512 in the model. Its 40 bytes end at 551. Can the reducer change the byte at 552?

**Yes, if that is where the caller puts the output.** The same instructions and certificate serve both placements below. With the older 48-byte input contract the second placement is impossible: the two buffers would overlap.

The table describes the eight bytes starting at 552. The permissions follow from the contract. The events come from sixteen model executions on input one, with the output initially zero. Every [recorded layout](results-one-program.md) gave the same observations for each row.

| Output starts at | Readable bytes | Writable bytes | Events touching these bytes per execution | Byte 552 on entry → return |
|---|---:|---:|---:|---|
| 1024 | 0 | 0 | 0 | 0 → 0 |
| 552 | 0 | 8 | 1 | 0 → 1 |

Permission to write does not establish a change. [Theorem `Reduction.changed`](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ReductionMeaning.lean) does: for the adjacent output it constructs an entry representing one, proves the original output bytes encode zero, exhibits a returning execution and proves that **every** plain execution returning from that state leaves one at address 552. This follows from the exact little-endian result, not from counting events.

## All 255-bit inputs have entries

A guarantee about every admitted call does not establish that a call exists. `five_domain` proves both directions: the natural numbers represented at admitted entries are **exactly** those below `2^255`. It applies to all eight [five-word jobs](results-five-words.md) with the actual relative code positions, including those with two packing names at one address.

The construction writes five base-`2^51` digits to the input. It sets the argument registers, stack pointer and program counter, and gives the machine a return address of 3072. The output can start at any multiple of eight from 552 through 1752, inclusive. These 151 choices keep the whole output below the lower of the two stack frames. They suffice for the construction; they are not a restriction on every caller. `can_enter` needs no value or bound from a sixth input word.

Conversely, the actual field bounds force every represented number below `2^255`. For every admitted entry, not just those constructed here, the code returns with the original permissions and postcondition, and the 32 output bytes encode the represented number modulo `2^255 − 19`. The proof uses `RunsPlain` and supplies a returning `EndsP` execution without a step limit.

## Exactly what the caller permits

Let `I` and `O` be the input and output addresses at entry, `S` the stack pointer, and `R` the return slot size: eight on x86-64 and zero on AArch64. Each interval below includes its first address and excludes its end. `permissions` proves these equalities for the model’s data permissions, not a prediction that each permitted byte will be touched.

```text
read   [I, I + 40)  ∪  [S − 256, S + R)
write  [O, O + 32)  ∪  [S − 256, S)
```

On x86-64 the stack pointer is 2040 and the eight-byte return slot is readable but not writable. AArch64 uses a link register and starts with a stack pointer of 2048. At both placements in the table, `after_input` excludes reads of bytes 552 through 559. Only the adjacent placement permits writing them.

## Checks and limits

* The [registered test](prereg-next-byte.md) used both ordinary verifiers and the pinned certificates. On separate **statement copies** we added `linpre -1`. Both verifiers accepted all eight existing proof streams. The numerical implication still applied, but the entry test failed. `no_entry` proves why: this condition admits no state.
* The observer had an allowance of 512 fetches. The runs used 141 on x86-64 and 153 on AArch64. After the test we compared the full event lists. Moving the output changed exactly the four output addresses in each pair. The first change was event 169 on x86-64 and 175 on AArch64, counting from one. The event records address and size, not direction. The preceding fetch identifies the store at export offset +113 or +108 respectively.
* Ten isolated changes broke the intended Lean proofs, including a wrong digit, insufficient separation, a lost return slot, an extra readable byte and a different final byte. The earlier six-word domain and trace comparison reproduced exactly. The placement comparison repeated with identical results.

Run `python3 paper/EXPERIMENTS/five_words.py place TWO_ENTRIES_BUILD`. This is a result about the existing machine model. It does not establish a physical access pattern, and the sampled traces here are not a proof about traces for every input. No verifier or enrolled task changed.
