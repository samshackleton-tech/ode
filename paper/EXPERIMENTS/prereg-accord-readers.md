# Can a reader who has never seen Accord say what a contract means?

Registered before any model was asked. The contracts are in `paper/examples/accord-language/`; the questions and the right answers are in `accord_readers.py`.

**Readers.** Five models, each in three roles: a security auditor, a person who wants to use a program, and a programmer new to specifications. They get nine contracts with their comments and no explanation of the language. Models know more programming languages than most people, so a line that they misread is a bad line, and a line that they read well is not yet a good one for people.

**Comparison.** Half see `every i in 0..<index has a[i] != b`, and half see `a[i] != b for every i in 0..<index`, and likewise in the other contracts, one of them with two nested.

**What decides.**
- A question that fewer than 13 of the 15 readers of either group get right marks a construct to change or to explain in the report.
- The order of `every`: the one with more right answers on `find_absent`, `find_first`, `two_right`, `tickets_same`, `editor_send` and `adler_wipe` together, if they differ by 4 or more of 90. Otherwise the order is chosen by how it reads, and the result is reported as no difference.
- What readers call the hardest line is read by hand.

## Amendment before the second round

In the first round, two of the five models were not available, so 18 of 30 readers answered. The order of `every` made no difference (54 and 53 right of 54 on the six questions named above), and it is chosen by a reason instead: with `a and b for every i in ...` a reader cannot see whether `every` covers `a`.

The second round asks the same questions of readers who have the report. The two missing models are replaced by `google/gemini-3.8-flash` and `mistralai/mistral-large-4-0`. All readers see `every` in front. A question that fewer than 13 of 15 get right marks a passage of the report to rewrite.

## Results

**First round, no explanation.** 18 of 30 readers answered (two models were not available). 12 of the 26 questions had at least one wrong answer. The wrong answers cluster by model. Several readers did not guess that silence is strict, and so assumed that `find` may use some stack, or that `copy` may open other files. Such a reader expects less of the code than the contract promises.

**Second round, with the report.** 14 of 15 readers answered, and 357 of 364 answers were right. Two questions fell below the mark, `copy_fail` and `range` with 11 of 14 each, all six wrong answers from `qwen3-coder-30b`. Both passages were rewritten. Most readers called the nested `every` of `tickets.acc` the hardest line, and that contract now names the list first.

**Implementing the report.** A model that had only the report's text wrote a program that makes canonical texts and IDs. It gave the same ID as ours for all 16 contracts, and so did a second program written from the final rules. Another model returned a stub with no parser, which tests nothing.

The report was changed after the second round, and the readers have not been asked again. All readers here are models.

## Third round, registered before it is run

The same readers get the final report and the final contracts. `editor_often` now asks about whether and when the editor connects, since its contract allows one connection at most. The mark is the same: a question that fewer than 13 of 15 get right (12 of 14, if one does not answer) marks a passage to look at again.

**Result of the third round.** 14 of 15 readers answered, and 356 of 364 answers were right. The same two questions are below the mark, `copy_fail` and `range` with 11 of 14 each. All six wrong answers are again from `qwen3-coder-30b`, and the 11 readers of the other four models are right on both. The report states the answer to `range` in so many words (`0..<3` is `[0, 1, 2]`), so this is put down to that model, and the rewritten passages have not been shown to be any clearer than before.
