# Proposal: a `u16` is loaded and stored by one instruction

- **Date:** 2026-12-31
- **Status:** built as amended after its four reviews (Section 7).
- **What is asked.** May each processor's instruction table have a 16-bit load and a 16-bit store, and may `a[i]` of a `[N]u16`, `a[i] := v`, `b.u16(o)` and `b.u16(o) := v` each use that one instruction for memory, as they do for `u8`, `u32` and `u64`?

## 1. Why

Of the four widths of a number in memory, three are read and written by one instruction. A `u16` is not: neither table has an instruction for it. So the front end does something else than for the other three, and does it in two different ways.

- An element of a `[N]u16` is read by four instructions or more that the coder did not write: two loads of a byte, a shift and an addition. It is stored by two stores of a byte, with two masks and a shift between, and one or two variables that the front end makes up.
- `b.u16(o)` is refused in machine code, with the advice to write the two bytes out or to take `load_u16_le` from `std/bytes.ode`. The same words are allowed in a contract, where they mean the number.

Two things follow that a coder does not expect.

First, a bound on an element does not reach the code. Both verifiers know what `requires a[3] < 9` says of a `[4]u16` as a bound on the number in bytes 6 and 7. The code reads byte 6, then byte 7, and neither is that number. So this is not shown, though it is for `[4]u8`, `[4]u32` and `[4]u64`:

```ode
fn small(a: [4]u16) -> u64
    requires a[3] < 9
    ensures result < 9
    stack(0)
{ return a[3] }
```

Second, each load of a `u16` costs four instructions where the processor has one. The polynomials of ML-KEM, for example, are arrays of 256 numbers of 12 bits, which lie in memory as `u16`.

## 2. What is added

Two rows in each table. Here is what each says.

| Table | Row | Instruction | Effect |
|---|---|---|---|
| x86-64 | `movzx16_rm` | `movzx D32, word ptr [B64 + N]` | `D = mem16(B, N)` |
| x86-64 | `mov16_mr` | `mov word ptr [B64 + N], S16` | `mem16(B, N) = and64(S, 65535)` |
| AArch64 | `ldrh` | `ldrh D32, [B64, N]` | `D = mem16(B, N)` |
| AArch64 | `strh` | `strh S32, [B64, N]` | `mem16(B, N) = and64(S, 65535)` |

`mem16` is in the model of the processors in Lean already, and both verifiers have the rule for a load and a store of two bytes: it is the rule for one, four and eight. `and64` is there too. So no verifier changes, and nothing is added to what either has to be right about but the four rows.

The front end treats a `u16` as it treats a `u32`: the number of the element times two is the distance, and one instruction reads or writes there. What comes before that instruction is also as for a `u32`. A variable index is shifted and added to the address. On AArch64 a distance written into the instruction has to be a multiple of two; for an odd one, and for an array on the frame, the address is worked out first. A number too large for a `u16` is cut by the store, as by a store of a `u32`, and whether it may be cut is for the contract to say.

The grammar of what can be stored to gets `u16` beside `u32` and `u64` (`width_m` in Appendix B). No other syntax is new.

## 3. What goes

- In `ode2_lower.py`, the three places that make two bytes out of a `u16`, with the variables they make up, and the two chains of cases by width beside them: there is one line for a load of any width and one for a store.
- In `ode_hl.py` and `ode2_lower.py`, the two refusals of `b.u16(o)`.
- `load_u16_le` and `store_u16_le` in `std/bytes.ode`: `b.u16(o)` says it. The two for the other byte order stay, since they are two bytes and a shift on both processors.
- The exception for `u16` in the tests of bounds on elements.

The language has one rule for four widths in place of one for three and another for the fourth.

## 4. What it costs

- Two rows in each table. Each is compared with a processor (`core/cross.py`, `arm64/cross.py`), and for AArch64 a theorem in `arm64/agree` says that the row does what Arm's description of the instruction does.
- `std/bytes.ode` has another hash, so an import of it by the old one no longer finds it in this repository.
- Contracts do not change, nor their IDs: `a[i]` and `b.u16(o)` mean in a contract what they meant. Code that uses `u16` changes, so an object made of it has other bytes.
- Whoever holds a verifier of today cannot read an object with one of these instructions. It is refused as an instruction that is not in the table.

## 5. What else could be done

**Leave the loads as they are, and make a bound on an element say something of its two bytes.** From `a[3] < 9` follows that byte 7 is zero and byte 6 is below nine. This would be a rule in both verifiers for one width, to make up for code that no one asked for.

**Refuse `a[i]` of a `[N]u16` too, and have the coder write the bytes.** Then nothing is hidden, but a processor's own instruction stays out of reach, and a `[N]u16` could be spoken of in a contract and hardly be used.

**Rows with an index register** (`movzx eax, word ptr [rdi + 2*rcx]`). No scalar load of another width has one in the table. If they pay, they pay for all widths, and that is another proposal.

**A store of a constant** (`mov word ptr [rdi], 5`). The table has it for a byte. For a `u16` it needs a way of writing two bytes of a number into the instruction that the table's notation does not have. The front end puts the constant into a register, as for a `u32`.

## 6. How it is checked

- A bound on an element, right and false by one, for each of the four widths on both processors, in one table (`lang/test_one_kind_of_array.py`).
- For each of the four widths and both processors, an access to an element, at a place that is given, in a record's field, on the frame, and in bytes at an even, an odd and a given place: each uses one instruction for memory, of its own width (`lang/test_reads.py`).
- Two bytes that are read at once, against a contract that speaks of one byte, of two, or of the word they are half of; each with a program that is wrong by one place (`lang/test_reads.py`).
- `core/cross.py` and `arm64/cross.py` on both processors, with planted faults: a load that reads one byte, one that extends the sign, a store that writes four bytes, a distance that counts in ones.
- The theorem for each AArch64 row; the eleven soundness theorems as they are stated now.
- Both verifiers on the corpus of 44,132 questions: no two answers apart.

## 7. The reviews

Four reviews (`crucible.py audit`, two readings each by `openai/gpt-6.2-sol` and `anthropic/claude-sonnet-5.5`) all advise to add the four rows and to leave out rows with an index and stores of a constant. The table says what else they found, and what was done.

| Found | Done |
|---|---|
| `low16` is not needed: the model's store takes the low two bytes of what it is given (both readings by GPT). | It is gone. The effect uses `and64`, which is there. With the bare `S`, the rule for a store in both verifiers would have to cut the number, where now the row says it. |
| "One instruction for each access" is false for a variable index, for an odd distance on AArch64, and for an array on the frame (three of four). | Section 2 says what comes before, and the test counts instructions that touch memory. |
| `width_m` in the grammar has no `u16`, so "no syntax is new" is false (two of four). | The grammar has it, and the text says so. |
| The prefix `66` may be new to the decoders (both readings by Sonnet). | It is not: the rows for `movdqa` and `movq` have it, and the decoders take it from the table. |
| Does a store cut a number that is too large, or refuse it? It must be the same as for `u32` (three of four). | It is the same code for all widths now. |
| The old `std/bytes.ode` should stay beside the new one (three of four). | It does not. A module is known by its hash, and whoever wants the old one has it in the history. This repository keeps one version of each. |
| The corpus has no `u16`, so agreement on it says nothing of the new rows (one of four). | The suite's questions of both verifiers now include them, and random programs with `u16` are run against both (Section 8). |
| The front end's chains of cases by width should become one (one of four). | They are one. |

## 8. What random programs show

A generator writes a program at random and a contract that is right, said in another way, or a little wrong. What the verifiers show is then run on an x86-64 processor and held against the contract.

- Of 163,000 such programs (seeds from 71,000,000 to 75,014,999) none was shown to keep a contract that is false, and the two verifiers never differed.
- With a right contract, on 15,000 programs that store and load numbers of all four widths in one array, one over another: 12,273 were shown before, and 14,937 are now. On 15,000 programs of arithmetic, comparisons and arrays: 9,496 before, 9,569 now. No program that was shown before is lost.
