# Proposal: Promise a Word Array in Parts

- **Date:** 2026-12-21
- **Status:** Implemented on 2026-12-22, after a four-auditor Dual-Wirth review (`$0.8188`)

## 1. Motivation

A function may do two independent things at once. This one advances two groups of four BLAKE3 lanes and
says so in the terms each group already has:

```ode
fn process8(mut cv: [64]u32 ~> [64]u32, src: [7232]u8, ct: [16]u32, flag: u32)
    ensures cv[0..32]  == step4(low(old(cv)), src[0..3136], low8(ct), flag),
            cv[32..64] == step4(high(old(cv)), src[4096..7232], high8(ct), flag)
```

Ode refused it in three places. The source language had no `ensures` about a part of an array, and `statement.py`
had none for words. With both in place, every *call* of `process8` was still refused: "a called function that writes for its caller, but not one run of words: not here yet". The verifier
takes from a call one equation for the whole array it wrote, so the author has to invent a definition that
joins the two results. A caller whose own contract speaks of `step4` cannot use that: after the call the
words are known only as what the joining definition gives.

This costs speed. The table shows baseline NEON kernels on an Apple M6, built with the 22 vector registers
the compiler hands out. All four hash the same 1 KiB chunks, without merging parents. Each cell is the mean
rate over 40 alternating rounds, in cache, with another job running on the machine.

| Kernel | First run | Second run |
|---|---:|---:|
| Today's step: one group of four lanes | 2.25 GiB/s | 2.12 GiB/s |
| Today's step called in turn on two arrays, which needs no new rule | 2.41 GiB/s | 2.22 GiB/s |
| One step that advances two groups, compiled from Ode but not verified | 3.51 GiB/s | 3.11 GiB/s |
| Hand-written two-group kernel | 3.84 GiB/s | 3.43 GiB/s |

One group waits for its own chain of dependent steps; the second group's work fills that wait. The
contract Carol already chose for `b3_side64` speaks of groups of four, and it should not change because the
implementation did. The same gap blocks merging four parents in one call, and any function that advances two
states together (two points of a curve ladder, two SHA-256 streams).

The statement that both verifiers read has had such a clause for a long time, for bytes and for words:
`ensuresw NAME FIRST COUNT EXPRESSION` has a meaning in `Contract.lean` (`EnsureW.part`) and is checked at the
return of the function that promises it. The source language had no way to write it, and calls had no rule.
(The draft that was reviewed said that the source language had it for bytes. It did not.)

## 2. Design

### 2.1 Source language

`ensures NAME[LO..HI] == EXPR` is allowed where `NAME` is an `out` or `mut` parameter of type `[N]u32`,
`LO` and `HI` are constant word indexes, and `EXPR` gives `HI - LO` words. **The clauses for one array, in the
order written, make up the whole array:** the first begins at 0, each begins where the one before ends, and
the last ends at `N`. A gap, an overlap, a clause out of order, or a whole-array clause beside a partial one
is refused with a message that names the words. A reader can then say what the array is after the call by
reading the clauses from top to bottom, and there is one spelling for each way to cut the array, so two
people who write the same promise get the same contract ID. One clause for `[0..N]` is the whole-array clause.
The canonical contract keeps the parts in the order of the array; its other clauses are sorted as text, and as
text `a[16..24]` comes before `a[8..16]`.

The part that stays as it was is promised like any other, by a definition that picks it out of `old(NAME)`.
As in every `ensures`, a `mut` array on the right must be written `old(NAME)`, which means its contents when
the function was entered. A caller's own promise has to cut the array where the called function cuts it: the
verifier does not join or split what a definition gives.

### 2.2 Statement

`statement.py` emits the line form that exists: `ensuresw NAME FIRST COUNT (call bytes_of ...)`, where `FIRST`
and `COUNT` are bytes. No new line, field or proof token.

### 2.3 The call rule

There is one write and there are several promises about it. The call gives the caller `m` new unknown words
for the whole array it lent, once. Every promise is worked out in the same state, the one before the call.
Today one fact is then added: `Known.held g keys ids`, "these words are what definition `g` gives for these
arguments". Now one such fact is added for each promise, about that promise's new words:

```lean
structure Promise where   -- `n` of the words a call writes, from number `lo` on, are what `g` gives of `keys`
  lo : Nat
  n : Nat
  g : String
  keys : List Key

known := promises.map (fun p => Known.held p.g p.keys ((new.drop p.lo).take p.n)) ++ s.known
```

A whole-array clause is the promise with `lo = 0` and `n = m`, so word results have one rule. Records and
byte-mode arrays keep their one whole-array clause, and their two facts, unchanged. `callWby` checks for each
clause that its first byte and its size are multiples of four, that its size is above zero, that it ends
within the array, and that its value is `bytes_of` a definition's result, which is what it asks of the one
clause today. Lean's `drop` and `take` would cut a bad range short without a word and a Rust slice would
stop the program, so both check the range first. They do not ask that the clauses make up the array: that
is the front end's rule, and nothing false follows without it.

Everything else about a call stays as it is: which memory the called function may read and write, that the
array lies apart from what is read, the registers, the stack, and the trace rules. A promise says what words
are, never that they may show in the trace.

### 2.4 Soundness

`afterCallW_holds` and `afterCallF_holds` prove the state after a call. Their premise about the one definition
becomes a premise about each promise; the memory argument in both proofs is untouched. `callWby_spec` gives
the facts of each clause, and `EnsureW.holds` already gives the meaning of a clause about a part. The 11 theorem
statements in `test_sound.py` do not change. `verify2-rs/src/calls.rs` gets the same rule.

Existing proofs replay unchanged, because a whole-array clause gives the same fact as before.

## 3. Alternatives

1. **Several written arrays in one call (`mut a, mut b`).** This is more general. It needs a new memory
   argument, that each written array lies apart from every other one and from everything read, in both call
   rules (about 900 lines of proof). A caller that owns both arrays can place them side by side and use
   parts instead. This proposal does not stand in its way.
2. **A rule that opens a joining definition after the call.** The words after a call are unknowns named by a
   definition. Opening it would need a second way to say what a word is, and a choice of when to open.
3. **Write Carol's contract for eight lanes.** The contract would then follow the implementation.

## 4. Size, measured

The table gives the lines added and removed in each place. A byte-mode call now makes the same check of its one
promise as a word call does, which removed a second copy of that check from `Core.lean` and its proof.

| Place | Added | Removed |
|---|---:|---:|
| `Core.lean` | 90 | 67 |
| `SoundCallW.lean`, `SoundTail.lean` | 459 | 490 |
| `verify2-rs/src/calls.rs`, `expr.rs` | 103 | 83 |
| Front end: `ode2_type.py`, `ode2_ocl.py`, `ode2_lower.py`, `ode_canon.py`, `statement.py` | 143 | 27 |

The front end took far more than the 20 lines that were expected: it says which words are missing or promised
twice, and it now compares the length of an array with the length its definition gives.

## 5. Tests

Cold, both verifiers, x86-64 and AArch64:

1. One `mut` array in two parts through two levels of calls: on a piece of the caller's own array that does
   not begin at 0, and on an array in its frame. The caller writes the array before the call, so `old` is
   seen to mean the contents at the call.
2. Four parts, an `out` array, and a part that begins at an odd word (half of an eight-byte frame cell).
3. Refused by the front end: a gap, an overlap, clauses out of order, a whole-array clause beside a partial
   one, a bare `mut` name on the right, bounds that are not constant or lie past the end. `cv[0..N] == E` and
   `cv == E` give one contract ID.
4. Refused by both verifiers, from statement lines written by hand: a size that is not whole words, an empty
   part, a part past the end (also with a size near the largest number), a wrong run name, a wrong value in
   the second part at the function's own return, a caller that takes the two parts for each other, and a
   caller that relies on words no line speaks of. Each is a refusal with a message in both.
5. The packed object is run on the machine and its output compared, because both verifiers read the byte
   offsets that one Python file writes.
6. Every proof in the repository is replayed as it stands, then found again from nothing; every contract ID
   is unchanged.
7. `b3_side64` for AArch64 rebuilt with two groups and four parents at a time, against Carol's unchanged
   contract (`qv7jifam...`), and timed on an idle M6 against the kernel it replaces, doing the same work.

## Dual-Wirth Review

Four auditors with no history read the draft (`$0.8188`: `openai/gpt-6.2-sol` and
`anthropic/claude-sonnet-5.5`, each once with the recent changes and once without). All four recommend the
design with edits. What changed:

1. **One write, several promises (4 of 4).** The draft used one name for the place lent to the call and the
   place a clause speaks of. They are now apart, with one transition and one state for every right-hand side.
2. **The clauses make up the array (2 of 4).** Two auditors asked for this: a reader takes a gap in a `mut`
   array for "unchanged", which it is not, and free order gives several IDs for one promise. The other two
   preferred a plain conjunction. The stricter rule is taken because it can be relaxed later without
   breaking a contract. It costs the verifiers nothing, since only the front end asks for it.
3. **Could the caller take both groups in without a new rule? (2 of 4)** The step is about 2,900
   instructions and runs 128 times in `b3_side64`; copying it in is out of the question, and a loop cannot yet
   keep an array of words in the frame in its invariant. The second row of the table is the best that needs
   no new rule. The two-group step is 40% to 46% faster than that.
4. **Unlike workloads (2 of 4).** The first table set leaves alone against leaves and parents. It now has
   the same work in every row.
5. **Range checks, malformed lines, odd-word parts, a caller that swaps the parts, and a run on the machine
   (4 of 4)** are now in the tests.

## What the work showed

- **The kernel.** `b3_side64` for AArch64 now advances two groups of four lanes and merges eight parents in one
  call, each promise in the words of the contract Carol already had. Her contract, its ID (`qv7jifam...`) and the
  receipt are unchanged. On an Apple M6 it went from 1.97 to 3.44 GiB/s, with the same output on 128 sides.
- **A caller's promise has to name the definition the called function names.** `parents8` first promised
  `parent_of(src, 0)`, a definition of its own that opens to `parent_value(...)`. The caller could not use it.
- **The tests found a crash.** `ode-verify2` stopped with an overflow, where it should have refused, on a clause
  whose first byte is near the largest number. It refuses now.
- **Still refused, though apart:** two pieces of one array in one call, as in `parent(mut r + 32, r, 4)`. The
  type checker goes by the name `r`; both verifiers would accept it.
