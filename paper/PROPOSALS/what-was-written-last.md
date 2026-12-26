# Proposal: Memory Holds What Was Written There Last

- **Date:** 2026-12-25; brought up to date on 2026-12-26
- **Status:** Both questions were accepted on 2026-12-26, and both changes are published, the first before the second. One rule for all calls,
  step 3 of section 8, is not begun. In sections 1 to 7, "published" and "today" mean Ode before these changes, and "the branch" means the change
  that the section is about.
- **What is asked.**
  1. May this be published: both verifiers keep what they know of memory in one list of what was written, the newest first, in place of eleven
     records? The proof of every program then has to be made again; for all programs of the repository that takes a quarter of an hour. Contracts
     and their IDs stay as they are. Two rules become a little stricter (section 5).
  2. May a loop then have an invariant about any range of an array, `a[lo..hi] == ...`, be it an output parameter or a local array? Today it can
     have one about the first elements of an output parameter, `a[0..i] == ...`. Section 7 shows what a coder would write.

## 1. Right programs that have no proof today

A hash function pads the last block of a message with the byte 0x80, zeros, and the length. This function calls another one to fill the block with
zeros, and then puts the byte and the length over some of them:

```
fn clear(out b: [64]u8)
    ensures b == zeros()
{ for i in 0..64 invariant b[0..i] == zeros()[0..i] { b[i] := 0 } }

extern "C" fn end(out b: [64]u8, n: u64 in 0..65536)
    ensures b == end_len(n)          // zeros, but for b[0] == 0x80 and the length from b[56] on
{
    clear(out b)
    b[0] := 0x80
    b.u64(56) := n
}
```

This function is right. To show it, a verifier has to know after both stores that `b[1 .. 56)` still holds the zeros. Neither verifier has a rule
for `b[0] := 0x80`, one byte written over what a call has filled. The Lean verifier says: `a byte written to a run that words were written to: not
here yet`.

Each row below is a function that writes to one array more than once, compiled for x86-64 and for AArch64. The columns say what the published
version of Ode answers and what the branch answers. `Shown`: the function is proved to keep its contract. `No proof found`: the verifiers have no
rule for such code. `Refused with a proof`: the function is proved to break its contract; the last row is a wrong program, to compare.

| What the function does | published | branch |
|---|---|---|
| zeros by a loop, then one byte | no proof found | shown |
| zeros by a call, then one byte | no proof found | shown |
| zeros by a call, one byte, then eight bytes at once (above) | no proof found | shown |
| one byte, then a call that fills the array | no proof found | shown |
| the same contents by a loop, twice | no proof found | shown |
| a local array: zeros by a call, one byte, then handed to another function | no proof found | shown |
| zeros by a loop, then one byte **at the wrong place** | refused with a proof | refused with a proof |

Another 37 right functions, none of them in the table, were written to try stores that overlap, places that are not numbers, copies, joins and
loops. The published version shows 16 of these 37, and the branch 34. Three are left. For two of them a verifier would have to open a definition:
that of an array which a call has filled, and that of an array of bytes which was copied as words. The third needs a loop invariant that says which
bytes stay as they were, and with question 2 it can have one.

## 2. Why they have none

Each verifier keeps what it knows of memory in eleven records, and each record was made for one way of writing. In this table each row is one
record or a few of a kind.

| Record in `Core.lean` | What it holds |
|---|---|
| `frame`, `frameW`, `frameB` | a number of eight bytes, a word, a byte in the function's own frame |
| `frameRuns` | a local array, element by element |
| `wrote`, `wroteW` | a byte, a word of an array that the caller gave |
| `ranges` | the elements of such an array that a loop or a call has written |
| `intact` | which arrays nothing was written to yet |
| `muts` | an array, given or local, as one value of the contract |
| `fq`, `frq` | which parts of the frame may show in the trace |

A store has to look after all of them, and a load tries one after the other. What one record knows, another cannot use. Where two of them
would have to work together, the verifiers refuse. `Core.lean` has 19 different reasons to refuse a store. One of the limits has become a rule
of the language: a loop invariant can speak of the first elements of an output parameter, but not of a local array.

## 3. One list, and one way through it

In their place comes one list of pieces, the newest first. A piece says which bytes it is about and what is known of them: a number, words, or a
value of the contract. After the three lines in the body of `end` the list is:

```
b[56 .. 64)    the number n
b[0 .. 1)      the number 0x80
b[0 .. 64)     zeros()
```

**What is known of a byte is what the newest piece that has it says.** One routine applies this sentence. Asked about some bytes, it splits them into
stretches, each with the newest piece that has it, or with nothing known. Everything else asks this routine:

- **A store** is shown to lie inside its array, and then a new piece goes in front. What was written before is not asked about.
- **A load** puts its number together from the stretches that it reads.
- **At the return** each stretch of the array is compared with what the contract says. In `end` the number `n` is compared with elements 56 to
  63 of `end_len(n)`, and 0x80 with element 0. That leaves `b[1 .. 56)`, where `zeros()` and `end_len(n)` are compared at an unknown place that
  stands for all of them.
- **At a loop or a join** the invariants say what holds whenever a path comes there. What they say about memory are pieces too, and they go in front.
  To forget what some bytes hold is a piece that says nothing and hides the older ones. Each path that comes there has to show what the invariants
  say, and also that every older piece is still right about the bytes that no newer one covers.
- **A call** puts one piece in front for the array that the called function writes. It may say more than one thing about the same bytes: which
  words they are, and which value the contract promises.
- **The trace:** each piece has a mark that says whether its bytes may show in the trace.

A piece may leave the list only when one newer piece covers all of it. If it were taken out for another reason, what an older piece says about
the same bytes would come to light again and might be false.

Today the soundness proof of the Lean verifier has a clause for each record, which says when that record is true of memory. Two clauses take their
place. The first: a byte holds what the newest piece that has it says of it. The second is about two runs that differ only in what is kept out of
the trace: where a piece has the mark, its bytes are the same in both. The theorem is proved from these two, and it says what it said before, word
for word. The Rust verifier has no such proof. It is written to follow the same rules, and the next section says how it was tested.

## 4. What was measured

The table compares the branch for question 1 with the version that is published now; section 7 says what question 2 adds. The last three rows are
totals over all `.ode` files of the repository, 214 pairs of a file and a processor. Both verifiers ran on each. The times are means of two rounds,
in which the two versions took turns.

| | published | one list |
|---|---|---|
| records of what is known of memory | 11 | 1 |
| reasons to refuse a store | 19 | 5 |
| lines of `Core.lean`, the rules of the Lean verifier | 8,315 | 7,679 |
| lines of its soundness proof | 62,546 | 51,802 |
| lines of the Rust verifier, without its tests | 19,975 | 18,837 |
| size of the proofs, in bytes | 3,947,038 | 3,471,776 |
| time to verify them, in seconds | 48.6 | 47.1 |
| time to find them, in seconds | 932 | 887 |

In none of the 214 pairs is the proof longer than before, and in none does it take 10% more time to find it. Every program of the repository that
was shown before is shown on the branch.

How both verifiers were attacked:

- **The soundness proof** brought to light four faults in the first prototype that the attacks before it had missed. By each of them the verifiers
  could have accepted a program that breaks its contract: a piece was cut where its end lay before its beginning; a list was taken to have a value where nobody had
  shown that; stack memory that was given back brought an older number to light again; and two paths met where only one of them had the value under the bytes
  put over it. All four are repaired, and for each a program that it let through is kept as a test.
- **The Rust verifier follows the same rules.** What its states claim was compared with runs of the code, byte by byte, for 7,382 programs: all that
  the test suite asks about, and others made at random. And both verifiers were given 2.5 million programs and proofs with one or two random
  changes. That brought out two cases in which the published verifiers give different answers: a constant shifted out of a register, and a register
  written where a number belongs. On the branch both verifiers give the same answer there too.
- **New tests** are kept: 23 programs, and 13 calls written by hand, each with a false twin that is wrong in one thing. Both verifiers accept the
  one and refuse the other.

## 5. What it costs

- **The proof of every program has to be made again**, since the verifiers ask other questions. The format of these proofs stays as it is.
  Contracts stay as they are, and so do their IDs.
- **A question about memory may go through the whole list**, and every store to a new place makes the list longer. A store takes away the older
  pieces that lie wholly under it, so a register that is saved in the same slot again and again counts once.
- **Two rules become a little stricter.** A part of the frame that is handed to a function must have at least one byte. And a loop invariant such as
  `s == 1 || s == 2` may speak only of what may show in the trace in every round; today that is asked in the first round only. No program of the
  repository loses its proof by them.

## 6. What it does not change

The one list needs no new word in the language; what question 2 adds is in section 7. Some right programs still have no proof, for reasons that lie
elsewhere: for instance where a contract speaks of the words of a part of a slice.

## 7. Question 2: what a loop may say of an array

Today an invariant can say of an output parameter what its first elements are, `o[0..i] == f(s)[0..i]`. On the branch it can say so of any range,
`a[lo..hi] == f(s)[lo..hi]`, and of a local array too. The function `end` of section 1 clears all 64 bytes and then writes over nine of them. Now it
can clear just the bytes between the first one and the length, in a loop of its own:

```
{
    for i in 1..56 invariant b[1..i] == zeros()[1..i] { b[i] := 0 }
    b[0] := 0x80
    b.u64(56) := n
}
```

A loop may fill an array from the end. This function works out the eight hexadecimal digits of a number from the last to the first, in an array
of its own, and then looks at one of them:

```
spec fn rest(n: nat, k: nat) -> nat decreases k { if k == 0 { n } else { rest(n, k - 1) / 16 } }
spec fn digit(j: nat, n: nat) -> u8 { rest(n, 7 - j) % 16 }

extern "C" fn digits(out o: [8]u8, n: vartime u64 in 0..4294967296) -> vartime u64
    ensures o == [digit(j, n) for j in 0..8],
            result == if digit(0, n) == 0 { 1 } else { 0 }
{
    var t: [8]vartime u8
    var i: vartime u64 := 8
    var m: vartime u64 := n
    while i > 0
        invariant i <= 8, m == rest(n, 8 - i), t[i..8] == [digit(j, n) for j in 0..8][i..8]
        decreases i
    {
        i := i - 1
        t[i] := m & 15
        m := m >> 4
    }
    for j in 0..8 invariant o[0..j] == [digit(j, n) for j in 0..8][0..j] { o[j] := t[j] }
    if t[0] == 0 { return 1 }
    return 0
}
```

Both verifiers accept both functions. Beside the parser of the language, this changes:

- **In a proof** a place names an array, a range of it, and the list that the array holds there. An array of the caller has its name; a local one is
  named by where it begins in the frame, as a stack slot is today. In the loop's first round and after every round the verifiers ask that the list
  has these elements, and that the memory holds them.
- **What may show in the trace** the coder decides by the type: `[8]vartime u8`. The proof then has to show it, too.
- **A read of one element** gives what the definition of the list says of that element, and the proof can open that definition where it is needed:
  after a loop with `t[0..i] == [(k + j) % 256 for j in 0..i]`, `t[5] + 1` is `(k + 5) % 256 + 1`.
- **What is seen without a step of the proof:** from `i >= 8` and `j <= 7` that `j < i`. Today one fact has to say it.
- One refusal goes: an array of bytes that is changed in place can have such an invariant as well.

`Core.lean` grows by 44 lines, the soundness proof by 216, the Rust verifier by 50; the compiler becomes 60 lines shorter, since outputs are no
case of their own any more. 19 programs are kept as tests, each with a false twin. They fill arrays of 1, 2, 4 and 8 bytes an element, from either
end, from both, and in the middle; they change one in place, change one byte and keep the others, stop early, and stand in another loop. Both
verifiers show the 19 and refuse the twins. They were also given two million programs and proofs with random changes, and gave the same answers.

## 8. The order of the work

1. The one list, for given and for local arrays, the frame and the marks. It gives every row of section 1. It is published.
2. The loop invariants of the second question, on top of the first. They are published too.
3. Then I look at the rules for calls again. There were five of them; the two for functions that write words are one now, so four are left. If one
   rule for all of them changes more than the inside of the verifiers, it comes as a proposal of its own.

## 9. What was considered

- **Only the arrays that the caller gives.** It would give five of the six rows of right programs. But the verifiers would then have two ways of
  remembering memory for good, and a local block, which a hash function needs, would stay refused.
- **The missing combinations, one by one.** Each new pair of records needs rules at stores, loads, returns, loops, joins and calls. This is how
  there came to be eleven records.
- **Every array as one value of the contract**, a store being `with`, as `mut` arrays are today. It would need a value for "not known",
  comparisons of long chains of `with`, and a way for vector registers to write into it.

## 10. Dual-Wirth Review

Two reviewers read the change of question 1, and two others the proposal with the code and no history. All four are for the one list. They changed
the proposal in these points:

- **One routine.** The first draft had one list and several ways through it. Now one routine says which piece a byte belongs to (section 3).
- **One publication.** The first draft would have published given arrays first and the frame later. For some time both verifiers and the proof
  would have had two kinds of memory.
- **Two clauses.** The first draft said that one was enough. What may show in the trace is about two runs and needs its own.
- **A gap in the prototype.** Where a piece ended inside an element of several bytes, the comparison at one element that stands for all left out
  the bytes at the border. Such an element is now compared by itself.
- **Speed.** Finding the proofs took 58% longer in the first prototype. The cause was found and removed.

One proposal of the reviewers is left for later: to describe a call's effect once for all kinds of calls (step 3 in section 8).

Four reviewers read question 2 as it was first made, two of them without its history. There an invariant could speak of the first elements of an
array or of the last ones, and of nothing else; a proof had a record for each of the two. All four asked for one form, a range. It is made so. The
second record and the rule that the coder had to remember are gone.

Two of their proposals are not taken. A proof could name which of the things said of a piece a load reads. But the verifiers have one fixed order for
that, and every proof would become longer. And a place could give the length of a local array. The verifiers need to know only that the bytes lie in
the frame: whatever a place says of them has to be shown.
