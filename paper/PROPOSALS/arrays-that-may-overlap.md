# Proposal: arrays that may be the same, or overlap

Status: accepted and built.

## 1. Motivation

This is a contract for a function that C programmers often write. It changes each byte of `src` by a key and puts the result into `dst`.

```
procedure spec
    takes dst: []u8, src: []u8, key: u8
    may change dst
    requires len(dst) = len(src)
    ensures every i in 0..<len(src) has dst[i] = src[i] xor key
```

Many callers want the result in place, and pass the same pointer twice. This contract forbids it, because the memory that a procedure may change does not overlap any other memory passed to it. The code may well be right for such a call, and no contract can say so.

C libraries have four rules for this. The table gives an example of each, in the library's own words.

| The rule | An example |
|---|---|
| no byte in common | GMP, `mpn_mul`: "No overlap is permitted between the destination and either source." |
| the same array, or no byte in common | GMP, for its low-level functions in general: "in-place operations are allowed where source and destination are the same, but not where they only partly overlap". OpenSSL returns the error "partially overlapping buffers". |
| any overlap | C, `memmove`: "the memory areas may overlap" |
| any overlap, if the destination does not begin after the source | GMP, `mpn_mul_1`: "allowed to overlap provided rp <= s1p" |

Without this proposal, Accord can say the first rule only. It adds the second and the third.

## 2. Two clauses

```
    dst, src may be the same
    dst, src may overlap
```

- With the first, the caller passes either one array for both, with one address and one size, or two that have no byte in common.
- With the second, the two may lie in any way.
- Without either, they have no byte in common if one of them may change. That is today's rule, so every contract of today keeps its meaning and its ID.

**`may change dst` still says all that the procedure writes to.** The memory of `src` changes only where it is also the memory of `dst`. The two can have elements of different sizes, and with `may overlap` also different lengths: a hash function may write its digest over the message.

**A promise says `old src`.** Writing to `dst` may change `src` as well. At the return, `dst[i] = src[i] xor key` would then compare a byte with itself, which nobody meant. So where one of these clauses names an array that may not change, `ensures` and `always` name it only as `old src`, or in `len(src)`. The tools ask for that:

```
procedure spec
    takes dst: []u8, src: []u8, key: u8
    may change dst
    dst, src may be the same
    requires len(dst) = len(src)
    ensures every i in 0..<len(src) has dst[i] = old src[i] xor key
```

**The arrays come first,** as in `others may use count`. A `may` with nothing in front of it says what the procedure may do: `may change`, `may reveal`. Here it is the caller who may pass the arrays so.

## 3. The code

This function keeps the contract above. It is what one would write anyway, and it keeps the contract without the clause too.

```ode
extern "C" fn xor_to(dst, src, key) = "nl7avd33j77tycf6xnq7nuyy2s576xz55q3tkfoezacy6zwkt7ha" {
    let k = key & 255
    for i in 0..dst.len
        invariant every j in 0..<i has dst[j] = old src[j] xor key
        invariant every j in i..<len(dst) has dst[j] = old dst[j]
    {
        dst[i] := src[i] ^ k
    }
}
```

The second `invariant` says that the rest of `dst` has not been touched yet.

Code for any overlap has to know which array begins first: a copy upwards is right if `dst` does not begin after `src`, and a copy downwards if it does not begin before. So Ode gets one new word, `dst.start`, which is where the array begins. Code can compare it with where another array begins, and can do nothing else with it.

```ode
    if dst.start <= src.start {
        …  // from the first element to the last
    } else {
        …  // from the last element to the first
    }
```

## 4. How a verifier knows that the code is right

There is one new rule, and both clauses use it:

> A read of `src` gives what was there at the call, if the same bytes of `dst` are still as they were at the call.

If the two have no byte in common, nothing that was written to `dst` can have changed `src`, and the rule is true. If a byte is in both, it is the same byte, and it is still as it was. So the rule is right however the two lie, and one proof covers all of it. For `may be the same`, the same bytes have the same number in both arrays. For `may overlap` the verifier adds how far apart the two begin.

A proof says nothing new. That of `xor_to` is the same with the clause as without it, 822 bytes on x86-64 and 848 on AArch64. What the verifier needs to know of `dst` is what the second invariant says.

Code that is right only for arrays that are apart is refused, because it reads `src` where `dst` was written before. The tool also shows a call on which it goes wrong. This is what it says of a copy that only goes upwards, for a contract with `dst, src may overlap`:

```
refused with a proof: counterexample (move, probe #3):
  why:      output `dst[1]` disagrees with contract
  input:    dst=[33, 170], dst_len=2, src=dst-1=[65, 33], src_len=2
  expected: 33
  actual:   65
```

In the definition of what it is to keep a contract (`proof-core/Accord1.lean`), one condition changes. It said that no byte of an array that may change is in another array. Now it says: unless the two may overlap, or may be the same and are. The theorem about the verifier in Lean keeps its words, and is proved for the new definition. So no way to read an array has been forgotten there. For the verifier in Rust that rests on tests.

## 5. What was tried

- `xor_to` and `memmove` (`examples/accord/small`) are shown by both verifiers, for x86-64 and AArch64. So are versions with elements of 4 bytes, versions that go downwards, one with two sources (`r, a may be the same` and `r, b may be the same`), one with two results, and a digest written over its message.
- A running sum, `dst[i] = (sum j in 0..<i + 1 of old src[j]) mod 2**32`, has to go upwards. With `may be the same` it is shown, by the proof that it has for arrays that are apart. With `may overlap` it is refused, with a call on which it goes wrong.
- There are eight ways to read an array: a byte, several bytes at once, an element, a vector, and four in a called function. Each was tried before and after a write to `dst`, and each verifier was asked about it by itself. Both accept the first and refuse the second.
- The compiled `memmove` was run on a processor of each kind, for every length up to 40 and every distance of the two arrays up to 44 bytes, 3,649 calls on each. All gave what `memmove` has to give. The version that only goes upwards gave something else in 779 of them.
- 28,000 random programs were given to both verifiers under each of the two clauses, also with the proof that was made for the contract without a clause. Nothing false was shown: of those that go wrong for some place of the arrays, each was refused. In 16,000 of them the two arrays have elements of different sizes. Of the others, those that are right for every place are shown in 95 of 100 cases. The rest read an element of `src` after the same value has been written there.
- Each verifier was built without the new rule. Then it accepts copies that are wrong in place, and the kept tests fail.

## 6. What this does not do

- The tools take these clauses only where one of the two arrays may change and the other one is only read. The language does not ask for that, and the definition already says what it means for two that both change, as in `swap(a, b)` with one array for both.
- The fourth rule of the table has no clause. A contract that speaks of any overlap says more, and code that only goes upwards does not keep it.
- Ode code cannot yet pass one array for both, as in `xor_to(t, t, k)`. Nor can a function with one of these clauses hand both arrays on to another one. Calls from C are what the clauses are for. The rest belongs to the next step for arrays, which is calls that pass on an array to be written.
- If a contract lets `src` show in the timing, and not `dst`, code that branches on `src[i]` is refused. The verifiers do not use that `dst` holds the same where the two are one. `may reveal dst, src` is the way out.
- It says nothing of other threads.

## 7. Alternatives

1. *Leave it as it is, with a contract for each use.* One says that the function works on one array, the other that it takes two that are apart. But a C function has two pointers in both uses, and the first contract has one.
2. *Speak of addresses,* as in `requires start(dst) <= start(src)`. That says all four rules with one new function. But contracts would speak of addresses, which they do not do so far, and a reader would have to work out from a comparison what one of the clauses says in words.
3. *Allow overlap unless a contract forbids it.* Then the plain contract of a copy asks for `memmove`, and a reader has to think about overlap in every contract that has two arrays.
4. *Only one of the two clauses.* The running sum of Section 5 is right in place, and wrong where `dst` begins one element after `src`. So are ciphers that chain their blocks. Their contracts need the first clause, and that of `memmove` needs the second. Both clauses use one rule, and the second adds one line to it, and `.start` to Ode.
5. *A proof for each way in which the two can lie.* This was the first draft of this page. The file would bring up to four proofs for a function, and a verifier would have to know that they cover every call. The one rule of Section 4 does the same with one proof.
6. *Let `src` stand for what it held at the call, in promises too.* Then the contract of Section 1 needs the clause and no `old`. But somebody who wants `src` to be as it was would write `src[i] = old src[i]`, and that would be true of any code, also where the memory of `src` has changed.

## 8. What was decided

Accord gets these two clauses, in these words.

## 9. What it costs

The table gives the lines that were added and removed, without tests.

| Part | Lines |
|---|---|
| The definition of what it is to keep a contract (`Accord1.lean`) | +6 −2 |
| The verifier in Lean, with its readers | +103 −26 |
| Its theorems | +416 −140 |
| The verifier in Rust | +145 −33 |
| The compiler, and what reads contracts | +79 −28 |
| Calls that show what is wrong, and a hint | +41 −37 |

The report about the language gets a row in Table 1, a paragraph, a rule for what is well-formed and a line of the grammar. It still has 8 pages.

## Dual-Wirth Review

The first draft had two clauses, a case for each way in which two arrays can lie, and a proof for each case. Both reviewers found one proof and one rule to be enough for `may be the same`, and advised against `may overlap`. The rule turned out to hold for both. Two fresh reviews then read this page, the verifiers and the diff. One agrees with both clauses. The other would publish only the first, until somebody needs the second. The table says what came of their findings.

| Finding | What came of it |
|---|---|
| The page said that the two arrays can have different lengths. With `may be the same` they cannot. | Mended. |
| The case for the first clause was a cipher that nobody had tried. | The running sum of Section 5 takes its place, shown with the one clause and refused with the other. |
| The rule is applied wherever an array is read, and a way to read could be missed. | In Lean the theorem excludes it. For both verifiers, a test now has each way to read, before and after a write. |
| It was not said how many right programs are shown. | Counted: 95 of 100. |
| In Ode's own contracts, the order of `requires disjoint(a, b, 1)` and of the new relation made a difference. | Mended: both hold, in either order. |
| The definition allows two arrays that both change, and only the tools forbid it. | That is now said: the language allows it, the tools do not take it yet. |
| `old src` depends on another clause. Let `src` mean what it held at the call. | Not taken, for the reason in Section 7. |
| Ode's own contracts say the same in other words, `requires may_overlap(a, b)`. | Kept. All clauses of Ode's own contracts are in another form, beside `requires disjoint(a, b, 1)`, and a proof states its contract in it. |
| `dst.start` can only be compared. A test `before(dst, src)` would do. | Kept. `dst.start <= src.start` is what C programmers write, and it needs no new word to be explained. |
