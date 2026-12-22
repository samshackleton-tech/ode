# What separates two proof records?

Status: accepted, option A. See the [record rule](../../proof-core/README.md#proof-records) and [delivery tests](../EXPERIMENTS/results-record-delivery.md). This decision concerns raw `.statement` and `.proof` records, not the expression grammar of `.ode` or the presentation of a contract.

## The result that needs a decision

Bob should be able to give the same statement and the same certificate to either verifier. If those files contain `t open 1`, there should be one answer to a prior question: what words did the author write?

We built the doubling example in [the induction experiment](../EXPERIMENTS/results-advance.md) and used its directed proof. These results hold on both x86-64 and AArch64 at `600f7da`. Each pair below gives Lean first, Rust second. **Yes** means exit 0 with `shown`. **No** means the reader or verifier stopped. `audit` reads the packed proof before passing its raw portion to each verifier. The statement variants go directly to the two standalone readers.

| Input to the tools | Standalone | Via `audit` |
|---|---|---|
| Original proof (LF) | Yes, yes | Yes, yes |
| Change every LF to CRLF | Yes, yes | Yes, yes |
| Change every LF to CR | No, no | Yes, yes |
| First `t open` becomes `t o<CR>pen` | Yes, no | No, no |
| First `t open` becomes `t<HT>open` | No, yes | No, yes |
| First statement `fn` becomes `f<CR>n` | Yes, no | — |
| First statement `fn ` becomes `fn<HT>` | No, yes | — |

`<CR>` is one carriage return, `<HT>` one horizontal tab, LF a line feed. To reproduce, check out `4e81fba6`, build the tools and run `python3 paper/EXPERIMENTS/advance.py NEW_DIRECTORY`. For each target use `twice.statement`, `directed.proof`, and the target's table. Change only the indicated bytes, in binary mode. For the audit use `twice.o`, both verifiers and ID `bfvrdkg63xr7m3jwotwpqnraljjxofuqrqpwehnksjvr5h2p2q5a`.

Lean splits at LF and deletes every CR, even inside a word. `Reader.words` splits at spaces. Rust uses `str::lines`, trims the line and admits several ASCII separators. The Python file reader used by `audit` maps each of LF, CRLF and CR to a newline before splitting a bundle. The viewer makes a similar conversion. No false arithmetic conclusion was demonstrated. This is a disagreement about which bytes constitute the same input. It survives `audit` for the tab example.

## Alternatives

In all options a writer emits LF and ASCII spaces. Decide separately what a reader accepts. Preserve repeated spaces, leading and trailing spaces, empty records, and a last record with no line ending. A line break must never concatenate two parts of a word. Do not change tokens within a record, the arithmetic rules, `r+ s* q` grouping, or the meaning of a complete item at the end of a session batch.

**A. Keep the common file convention.** Accept LF and CRLF, reject other CR. Use only ASCII space between tokens. Reject tabs and other whitespace characters within raw records. A front end must inspect the original bytes before a text reader can normalize a lone CR. This narrows what `audit` accepts. Applying this to the whole bundle would also change the policy for helper source text; avoid that scope change.

**B. Treat line breaks the way the existing audit does.** Accept LF, CRLF and CR as line endings, with CRLF counting once. Require ASCII space within a record as in A. This retains the front end's handling of earlier files but extends what the standalone readers can take. It changes the interpretation of a CR in Lean from deletion to a record boundary. Consider whether an input could acquire a different valid reading instead of simply being rejected.

**C. Accept horizontal tabs too.** Use either line policy and treat HT as an additional separator, including where the readers tokenize expressions. This admits a spelling not emitted by the tools. Do not treat all characters recognized by some library's whitespace predicate as interchangeable. The source tokenizer permits letters beyond ASCII; a blanket ASCII-only restriction would be a separate decision.

## Boundaries and tests

- Keep the record rule in one place per independent implementation. Trace whole-file verification, the interactive head and batch reader, location and outline replay, the Rust entry points, packing of supplied proofs, cached proofs, the viewer and `audit`. A session's control lines and the experimental adviser's empty request line are framing, not proof items. Preserve that distinction.
- The header of a proof bundle carries helper contracts. Preserve their syntax and name separation. Distinguish their source lines from the raw proof records after the marker. Check the numbers of physical lines reported by the viewer. Do not alter the canonical `.ocl` bytes, IDs, ELF objects, proof output, or the instruction tables. The front end cannot establish standalone parity by rewriting a file before dispatch.
- Test each cell above and include trailing CR, CRLF at EOF, a numeric token, two consecutive separators, whitespace around the first and last fields, expression delimiters, and a break inside an arithmetic group. Include a bad derivation with valid spelling. Compare acceptance, decoded items and the actual mathematical outcome. Preserve the eleven theorem statements: the input readers are outside them.
- Require both implementations on the same frozen statements and certificates on both architectures, the full suite with cache off, and mutations restoring the original disagreement in each direction. Check the claims against the files the tools actually write. State any change in the set of previously accepted inputs. Do not add a compatibility mode.

## Questions for review

Which policy gives Bob the clearest, smallest guarantee? What can be deleted? Which behavior actually has to be common across file and streaming interfaces? Where must we look for an implicit conversion, a different tokenization inside an expression, or a change in what a previously accepted file would mean? Scope the decision to the demonstrated problem. Distinguish reader agreement from the much stronger claim of a proof about reading.

## Dual-Wirth Review

At `0367c09`, GPT-6.2 Sol and Claude Sonnet 5.5 each reviewed this proposal twice in separate contexts: with the recent advice diff and with only the proposal, code excerpts and manuals. All four rejected B and C. A carriage return should never paste two parts of a token together or create a record on its own. No writer needs a second field separator.

**The disagreement is about CRLF.** Both Sonnet reviews and the fresh Sol review preferred a fourth option, **D: LF only**. The raw reader then has just two separators to recognize, space and LF. Reject any CR, including CRLF. The delta Sol review preferred A. It preserves CRLF in both standalone file readers at the cost of recognizing the pair at each record boundary. In either case ordinary spaces may repeat and an empty line in a file contributes no item. Neither option requires spelling every decimal number canonically.

**What the extra tests found.** We changed only the first directed `t open 3` after the doubling loop's entry header, on each architecture. The direct Lean reader accepted `t open 0<CR>3` as `t open 03`; Rust refused it. With a leading nonbreaking space (U+00A0) or a trailing line separator (U+2028), Rust accepted the file and Lean refused it. The incremental Lean driver accepted a CRLF decision as part of its head file but refused the same bytes as a counted record on its input stream. These are actual differences, not evidence that two successful readings established different propositions.

We also inspected the raw proof portions of the fourteen [frozen pairs](arithmetic-premises.md) and the [complete ladder](../EXPERIMENTS/results-ladder-continuation.md). In 11,224,209 bytes the only byte outside the printable ASCII range was LF. This is evidence about the writers, not a restriction on the letters in names. The viewer has a positive CRLF regression with long decimal spellings, and the experimental advice stream has a separate CRLF test. D would change working inputs. It would require an explicit decision and separate positive tests for all the properties those tests exercise today.

**Recommended decision: A.** Preserve the working LF and CRLF file cases and make one record rule apply to counted payloads too. Consume CR only immediately before LF, never before EOF. Reject tabs, other control characters and non-ASCII whitespace in raw records, using the same explicit set in both implementations. Preserve non-ASCII letters. D is smaller and is the alternative if retaining CRLF is not worth this one distinction. Neither choice changes instruction semantics or the eleven theorem statements. Count the reader changes separately from the kernel. Agreement on this test set would not prove reader equivalence.

**What the implementation must remove.** Delete the repeated CR deletion in Lean, the differing whitespace predicates and broad trimming in Rust, and the Python front end's rewriting of the raw suffix. Keep one implementation per independent reader. Extract the bundle header separately, retaining its existing treatment of helper source, and pass both verifiers the exact suffix. Check this byte for byte on accepted *and* rejected files. The viewer should use the same boundary for physical lines and retain the digest of the original bundle. A cached or supplied proof ending with a lone CR must not become valid by having LF appended during copying.

**Framing is not a proof rule.** A batch of `N` records needs all `N`; early EOF is not an empty record. The experimental adviser's empty line asks a question. A line of spaces is not that request. The existing end-of-batch check refused a partial arithmetic group at both LF and CRLF requests. Keep the positive case of a complete item midway through a proof and the negative cases at EOF. Mutate file, stream and bundle handling independently, including the interpretation of a CR before a digit.
