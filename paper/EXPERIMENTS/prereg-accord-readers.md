# Can a reader who has never seen Accord say what a contract means?

Registered before any model was asked. The contracts are in `paper/examples/accord-language/`; the questions and the right answers are in `accord_readers.py`.

**Readers.** Five models, each in three roles: a security auditor, a person who wants to use a program, and a programmer new to specifications. They get nine contracts with their comments and no explanation of the language. Models know more programming languages than most people, so a line that they misread is a bad line, and a line that they read well is not yet a good one for people.

**Comparison.** Half see `every i in 0..<index has a[i] != b`, and half see `a[i] != b for every i in 0..<index`, and likewise in the other contracts, one of them with two nested.

**What decides.**
- A question that fewer than 13 of the 15 readers of either group get right marks a construct to change or to explain in the report.
- The order of `every`: the one with more right answers on `find_absent`, `find_first`, `two_right`, `tickets_same`, `editor_send` and `adler_wipe` together, if they differ by 4 or more of 90. Otherwise the order is chosen by how it reads, and the result is reported as no difference.
- What readers call the hardest line is read by hand.

## Amendment before the second round

In the first round, two of the five models were not available, so 18 of 30 readers answered. The order of `every` made no difference (52 and 51 right of 54 on the six questions named above), and it is chosen by a reason instead: with `a and b for every i in ...` a reader cannot see whether `every` covers `a`.

The second round asks the same questions of readers who have the report. The two missing models are replaced by `google/gemini-3.8-flash` and `mistralai/mistral-large-4-0`. All readers see `every` in front. A question that fewer than 13 of 15 get right marks a passage of the report to rewrite.
