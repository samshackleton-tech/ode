# Proposal: one kind of array

Status: built (Section 7). Sections 1 to 6 are the proposal as it was decided: "today" in them is the day before.

## 1. Motivation

A contract may speak of arrays of `u8`, `u16`, `u32` and `u64`. The readers give the verifiers three of the four as bytes. An array of `u32` alone is given as a list of 32-bit words. That one difference has grown a second set of everything that touches an array:

- two forms of a promise, `ensures` for bytes and `ensuresW` for words;
- two ways to take a call, `symCallArray` and `symCallW`;
- two tests where a function returns;
- two functions of the lowered language, `words` and `bytes_of`, that turn the one form into the other;
- three switches that look at the form of a promise and choose the way of proof by it. `mutRun` is the important one: of an array that is changed in place and promised in the general form, the words are never put into the table.

The user meets this as a rule nobody could guess. The following loop is shown when `T` is `u8`, `u16` or `u64`, and is not shown when `T` is `u32`:

```ode
spec fn stepped(a: [8]T, n: nat) -> [8]T decreases n {
    if n == 0 { a } else { stepped(a, n - 1) with [n - 1: 7] }
}
fn run(mut a: [8]T, n: vartime u64 in 0..9) ensures a == stepped(old(a), n) {
    for i in 0..n invariant a == stepped(old(a), i) { a[i] := 7 }
}
```

The same split is why only an array of `u32` may be promised in parts (`ensures a[0..8] == f(x), a[8..16] == g(x)`).

## 2. Design

**An array is its bytes, and its type says how many bytes each element has.** This is what `u16` and `u64` do now. The rule loses its exception.

**There is one form of a promise.** It names an array, a part of it, and what that part holds. The part is given by two numbers of elements, so `a[2..4]` of a `[4]u64` is its last 16 bytes. An array of any of the four widths may be promised in parts, and a call writes one part after another.

**An access decides in what portions the verifier knows an array.** A load of 8 bytes makes one 64-bit number; a load into a vector register makes four 32-bit words. Neither has to know how the array was declared or how a promise about it is written.

**One portion has one name.** Four bytes of an array at entry have the name of their first read: a number, or a word of the table. Whoever needs them later finds that name. Today they can have up to five names, and a switch (`mutRun`) chooses one of them for a whole array and a whole function. A word that nobody has read is named by its place, and becomes a term when a promise speaks of it. So an array that is only handed on costs nothing.

**A call leaves the value of an array, and its words are the reads of that value.** After `do_round(s, w, k)`, the array `s` is known to be `one_round(old(s), w, k)`. This is its value. Its first word is the read of four bytes of that value at place 0, and so on. The text of `one_round` is worked out when an element is asked for, and not at the call. A proof can then go on by the value or by the words, and the two never drift apart.

**The proof says where an array is known by its words.** An array can be followed as one value or by its 32-bit words. Both ways are sound, since a word of an array is a read of its value. They differ in cost and in what can then be shown. BLAKE3 needs the words after each round. An array of 8,192 bytes that a function hands from call to call has 2,048 words, and nobody ever asks for them.

No rule that we tried makes this choice well (Section 5). A rule that looks at how a promise is *spelled* makes it best, and that is the very thing that the user cannot guess. So the verifier does not choose. The proof has a line, `t words` or `t value`, at four kinds of points:

1. at a return, for each promise;
2. at a call that writes an array;
3. where an invariant says what an array holds, and that is to be shown;
4. where the same is taken as known.

The prover guesses by the spelling. At a return, and at a call that keeps more than one promise about an array, it tries the other way too when the first one fails. A bad guess can lose a proof. It can never make one. After this, the verifier asks only one thing of the text of a promise: whether it is a list (`[e0, e1]` or `[e for i in 0..n]`), because a list can be shown element by element. It no longer asks whether a promise is made of 32-bit words.

**A value is recognised through the definitions around it.** A promise may say `xor_out(rounds7(init(x), m))` where memory holds `xor_out(round(round(..., m), ...))`. The verifier follows `rounds7`, because its text comes to the definition that the standing value is made of. Today only the evaluator for words does this.

**`with` replaces an element, and not its bytes.** For an element of more than one byte, the readers write `x with [i: v]` today as one replacement for each byte, with a chain of divisions by 256. The words are taken apart before the verifier sees them. In this design the verifiers' form of the text says how many bytes a replaced place has: `.u32(k)` for the place is the counterpart of the read `.u32(x, k)`. The word evaluator puts one word in place. The value evaluator divides the number, as before, and only when it has to.

What a contract says, and its ID, stay as they are: only what the readers make of the text changes.

**A new element has to fit.** `a with [1: x]` has a value only where `x` is below 2^32 (for `u32`), and so has `[a[0], x, a[2], a[3]]`. The types see to it in what an honest author writes, but a maker's own definitions carry no types, so the verifier has to ask. Each of the two evaluators may take an element that it does not follow only where that is known to be a word. (Trying this showed that today's readers cut such an element silently for `u16` and `u64`. That fault is mended by a change of its own.)

**`words(b)` needs a length that is a multiple of 4.** By the report it has no value otherwise. The conversion may be left out only where the type of `b` gives such a length. Anywhere else the reader refuses it.

## 3. What was tried

**First, the readers alone.** `[N]u32` was held as its bytes, and the verifiers' rules were left as they are. The loop of Section 1 was shown, but the compression functions of ChaCha20, BLAKE2s, SHA-256 and HMAC-SHA-256 were lost, and 17 searches for BLAKE3 did not end. This was first taken for a limit of the design. It was not. The word evaluator had no rule for the two forms that the changed readers produce (`.u32` and `le_bytes(4, ...)`), so every compression function was worked out byte by byte.

**Then, the rules of Section 2**, in the verifier in Lean and in the prover, which is the same program. The soundness theorems were not built. The second form of a promise was removed together with everything that served it alone. The table compares this with the tree it started from. Each cell counts cases, one for each target processor, except in the last two rows.

| | without the change | with the change |
| --- | --- | --- |
| exported functions of the examples shown, of the 148 that are written for that processor | 148 | 148 |
| claims of the test suite shown, of 406 | 406 | 406 |
| false twins of these claims that are accepted | 0 | 0 |
| the loop of Section 1, with a store and with a call, for four widths | 12 of 16 | 16 of 16 |
| an exact sum that fits, as a new element, for four widths | 12 of 16 | 16 of 16 |
| small programs of Section 4, each promise spelled in several ways | 56 of 70 | 70 of 70 |
| false twins of these small programs that are accepted | 0 | 0 |
| time of the 134 shorter searches, added up, measured twice | 822 s, 817 s | 815 s, 798 s |
| time of the 14 longest searches, added up | 570 s | 571 s |

A false twin is the same program with one mistake in it. The searches of the first of the two rows about time had a limit of 1,500 questions each. The 14 that need more had a limit of 200,000.

The small set of programs that was used while the rules were being found passed several times when the whole set did not. The small programs then found two faults that the whole set had not shown: a promise spelled with `if` was lost, and parts were still refused for three widths. Both kinds of tests are needed.

**What went from the verifier in Lean:** every test for a promise that is made of words (`mutRun`, `isByteEnsureValue`, `opensHere`, and the question whether a contract speaks of words); the promise of words with its three tests; the separate rules for a loop over words; `words` and `bytes_of` among the functions of the lowered language, and the values that stand for them; the kind `fixed` of an argument; the separate 8-byte load of an array of words. `Core.lean` has 8,531 lines, and 8,509 without the change: the new rules take the place of the old ones. The fields for the old form are still in `Contract.lean`, and the theorems about it still in the proofs, so this number will fall when they go.

**Speed of the verifier in Lean.** On an Apple M6 with nothing else to do, 166 functions were packed with both trees and each was then verified five times, one after the other. The least of the five times counts. This was done twice, in turn. Each cell but those of the last column is the sum over all functions, in seconds.

| | without the change | with the change | ratio |
| --- | --- | --- | --- |
| first pair | 49.99 | 43.77 | 0.876 |
| second pair | 49.97 | 43.74 | 0.875 |

The same tree measured twice differs by less than 0.1%. ML-KEM's key generation takes half the time (203 ms, now 100 ms on x86-64). Not every function gains: BLAKE2s takes 27% longer (114 ms, now 145 ms), SHA-256 on AArch64 22 to 26%, and the worst is a function of a BLAKE3 stream with 16 ms, now 25 ms.

The profile of the slow ones shows three causes. The verifier asks of each word that is named or cut whether it is below 2^32, and looks through the list of all facts for the answer. A word that is read as a part of an array's value brings two facts into that list, and the words of the old form brought none, so every later look takes longer. And the words of an array are named at a call and compared again at the return. All three are costs of the experiment's code. The first attempt at the second one failed (Section 5).

The proofs are 0.2% longer. The verifier in Rust has not been changed yet, so nothing is known about its speed.

## 4. What building it takes

1. The readers, all three of them, and `refute_conc.py`, with the refusal for `words(b)`.
2. The verifier in Rust, by the same rules.
3. The proofs of soundness. The rules that conclude something new are few: the words of a value, a number that is a word of the table, a replaced element, a word that is not followed, what a definition gives of words that were named later than the call, and a call that writes several parts. The rest choose a way and conclude nothing.
4. The old form goes everywhere: the fields for it in `Contract.lean`, what reads them, and the theorems about them.
5. The corpora of questions are written in the verifiers' form and have to be written anew. A question that is asked in the old form has the same verdict in the new one, or the difference is explained.
6. The tests that were written for this experiment are kept: one promise spelled in six ways (as a list, by `with`, by a definition, through `let`, through `if`, element by element); promises in parts, at a return and across a call; an earlier value that a later call has written over; and elements that do not fit, asked at the verifier's own door, where no typed reader stands before it. Each has a false twin, for each of the four widths.
7. The report: the section on contracts says in what unit a part is given, and loses the paragraph with the exception. So does the quick start.

**What must hold at the end.** Every contract has the ID it had. Every function that is shown now is shown then, with no bound on the search. Everything that Section 3 counts as shown is shown by both verifiers, and they agree on every question of both corpora. The 11 theorems of soundness are unchanged. No verifier is slower in the sum over the basket, and the functions that become slower are explained.

## 5. What was considered and left

- **The type decides between words and wide reads.** This was the first version of this text. With one name for each portion there is nothing to decide.
- **An array is one of words where its address is a multiple of 4.** All four reviewers rejected it: an array of `u8` that is asked to be aligned would lose proofs.
- **The text of each promise is worked out at the call.** SHA-256 then holds 1,694 facts after sixteen rounds, more than the prover takes.
- **The words of every array are named at the call.** One function of our own verifier then took more than six minutes, and not 13 seconds.
- **A word that is read brings no facts, and is only marked as a word.** Eight functions were lost, Poly1305 among them: an arithmetic question takes its bounds from the facts.
- **Words are never named after calls whose promise is not made of 32-bit elements.** It lost 18 cases, BLAKE3's among them: its blocks are bytes and are read as words.
- **The verifier looks at how the promise is spelled.** This was the previous version. It loses nothing, but it is the old switch under a new name, as all four reviewers said.
- **A fixed rule that does not look at the text**, "an array that was known by its words before a call is known by them after it". Most searches for BLAKE3 then did not end within a minute, and six other rules of this kind, each tried alone, lost something too. That is why it is a choice, and the proof makes it.

## 6. Dual-Wirth Review

Four readers without any history reviewed the text twice on 30 December 2026: two of them saw the change of the experiment as well, two saw the whole language.

**The first review** ($0.57) was of a version in which the type of an array, or its alignment, decided between words and wide reads. All four agreed that one form of a promise is the right end, that alignment must not decide, that `words(b)` must not be left out silently, and that to build only a part of it is no way out. The text has followed them since.

**The second review** ($0.69) was of a version in which the verifier named the words at a call where the promise was *spelled* with 32-bit elements. All four said: the design is right, and this exception must go, because it is the old switch again. What they asked for, and what became of it:

| They asked | Answer |
| --- | --- |
| No test in the verifier for promises that are spelled in words (all four) | Done and tried: the proof says it (Section 2). |
| Name words only on demand, and never at a call (three) | Tried. It loses cases, so it is a choice. The fourth reader proposed what is now in the text: the prover decides. |
| A new element in `with` must fit, as in a list (two) | Done and tried. It also led to a fault in today's readers. |
| Promises in parts for every width, across calls too (all four) | Done and tried. The version they saw claimed it and did not have it. |
| The old form must go everywhere, its fields and theorems too (all four) | In Section 4. |
| Say in what unit a part is given (three) | In Section 2, and for the report in Section 4. |
| Look for the cause of the slower functions (two) | In Section 3. |
| One evaluator in place of two, later (one) | Not part of this proposal. With one form of a promise it can be judged on its own. |
| The verifier in Rust, the proofs, and tests at the verifier's door (all four) | In Section 4. |

## 7. As built

Built on 30 December 2026 by the rules of Section 2: in both verifiers, in the prover, in the readers of contracts in Lean, Rust and Python, in the definition of what a contract means, and in the search for a counterexample. The 11 theorems of soundness are as they were, and rest on Lean's standard axioms alone.

Three things came out otherwise than the text above has them.

- **A call that keeps several promises.** With one promise of the whole array, `t words` gives its words beside its value. With promises of parts it gives the words in place of the values, because a list that is made element by element as an argument has no value yet. A guess can then lose a proof, so the prover tries both ways there, as it does at a return. Without that, a caller could not say of a `[4]u32` what the parts of it were, although it could of the other three widths.
- **A word cut by a mask with gaps**, as `c & 0xdf`. The verifier asked whether the contract speaks of words, and then took such a number either as one unknown or as the sum of the pieces that the mask leaves. It now has one unknown and knows the sum.
- **An array of `u32` as a parameter** had a kind of its own in the readers, too. One rule still depended on it: a contract could bound an element of any array, `requires b[3] < 9`, but not of a `[N]u32`. Both are gone.

The test in `lang/test_one_kind_of_array.py` has the programs of Section 4, each with its false twin, and asks both verifiers.

**What it costs and gains in time.** Both verifiers were timed on an Apple M6 with the 166 functions of the examples, before and after, in two pairs of runs that alternated. The table has the sum over all functions, the least of five times for each.

| Verifier | Before | After | After / before |
|---|---|---|---|
| Lean | 50.3 s | 40.4 s | 0.80 |
| Rust | 6.2 s | 6.0 s | 0.96 |

The proofs are together 0.6% shorter.

The function that gained most is the compression of BLAKE2b: 1.6 s before and 0.12 s after in Lean. It reads words of 64 bits. Each was a sum of eight pieces with facts about every piece, and 90% of the time went into walking through those facts. Now each word is one number. The three functions of ML-KEM take between a half and two thirds of the time that they took in Lean.

The function that lost most is the compression of SHA-256: 54 ms before and 101 ms after in Lean, 13 ms and 26 ms in Rust. It makes 16 calls that each promise eight words. Each of these words is now a number of its own with two facts, and every question about the size of a number walks through all of them. In Rust the larger part of the loss was copying, and was removed after these runs: what a definition is used with is now shared. Since then the function takes 19 ms in Rust.

**What is still missing.** A bound on an element of a `[N]u16` is accepted in a contract and can not be used in a proof: the language has no instruction that reads or writes 16 bits, so a program reads such an element as two bytes, and the bound says nothing about either of them.
