# Where did that inequality come from?

This is the first view at `1139aca`. The [case view](results-proof-cases.md) now identifies the two split assumptions and the instruction behind the first two premises in this example.

In [the four-case proof](results-proof-choice.md), the machine adds two bits and masks the sum. In the first case both bits are zero. How does the argument connect that fact to the return value? A cOder can now ask about a particular deduction in the supplied certificate.

With both verifiers and `odeprove` built, reproduce the small examples in a new directory and inspect one:

```sh
python3 paper/EXPERIMENTS/proof_choice.py results
f=results/changed/arm64/changed
python3 lang/ode_tool.py advise "$f.o" --proof "$f.proof"
python3 lang/ode_tool.py advise "$f.o" --proof "$f.proof" --line 33 --asm \
    --expect-contract 2odwsvgzjoia3ehmrp7epdqvemkwsqbafj6cmqfcx7iqi3y7ctsq
```

The first view counts certificate items and arithmetic steps for each function, locates the group with the most steps, and lists proof splits. The second explains the group containing line 33. Here is the deduction, with its file line on the left and its local row number in brackets:

```text
  +12  .ret
  Before this group: need entail
  To show: v34 <= 0
  v34 = (v0 + v1) % 2
     33  [0] v33 >= 0    in prefix context
     34  [1] v0 + v1 >= 2*v33 + v34    in prefix context
     35  [2] v0 <= 0    in prefix context
     36  [3] v1 <= 0    in prefix context
     37  [4] v34 >= 1    negated goal
     38  [5] v0 + v1 >= v34    2 * [0] + 1 * [1]
     39  [6] v0 + v1 >= 1    1 * [4] + 1 * [5]
     40  [7] v1 >= 1    1 * [6] + 1 * [2]
     41  [8] -1 >= 0    1 * [7] + 1 * [3]
  Last row: contradiction.
```

Suppose the remainder were positive. Lines 33 and 34 then force the sum of the inputs to be positive. But this case has both inputs at most zero. Line 41 exhibits the contradiction. The column names refer to symbolic values, not the current contents of physical registers.

Now inspect line 14. The prefix asks for a specification decision (`need spec`). The next items divide the proof into `v0 <= 0` and `v0 >= 1`. The producer originally tried opening a definition, reached a comparison, then went back and inserted the split earlier. **The finished proof records the split, not the abandoned attempt.** The view cannot reconstruct search cost from the file.

## What the view reports

`--line N` takes a physical line of the supplied `.proof`, counting any helper contracts. Select a tag, a row, a step or its `q`. A split and its row form one display group; a dead branch and its refutation do too. The item count counts tags, `k` rows, `clear` items and complete refutations separately. One `s` is one arithmetic step, regardless of coefficient size. A non-unit divisor comes from that actual step, not a fresh choice of greatest common divisor. The constant rounds toward negative infinity.

`--fn SYMBOL` restricts the view to a binary symbol, including a helper such as `h9`. `--asm` shows decoded instructions with function-relative byte offsets. `--json` provides the same information for another tool. `--target` can require a particular ISA. Without `--expect-contract`, the display explicitly says it used the embedded contract alone.

The [viewer](../../lang/ode_proof_view.py) snapshots the supplied files and requires both verifiers to accept them before displaying any steps. It never asks for another proof. It locates a group by replaying the same statement with just the preceding items for that function, retaining the declarations. The diagnostic replay and the arithmetic display are advice for the cOder; Bob does not rely on either for the verdict. A premise in the prefix context may be a case assumption. The view does not yet trace every premise back to its introduction. It reports a missing origin rather than attributing it to a guessed source line.

## Registered controls

The [protocol](prereg-proof-view.md) fixes fourteen pairs of objects and proofs. Independent line counts matched the view across 264 function instances, 32,719 proof items and 37,291 arithmetic steps. For each pair we inspected one arithmetic group. The cells below give the physical proof lines, the instruction offset in bytes and the number of rows including derived rows. The two X25519 sources are different programs for the same contract.

| Program | x86-64: lines, offset | AArch64: lines, offset | Rows per ISA |
|---|---|---|---:|
| `adjust` | 2–5, +13 | 2–5, +8 | 3 |
| `either`, dead branch | 4–8, +4 | 4–8, +4 | 3 |
| `changed`, first remainder | 33–42, +10 | 33–42, +12 | 9 |
| Recovered X25519, `h5` | 3427–3587, +247 | 3427–3587, +256 | 160 |
| Reference X25519, `h9` | 3285–3567, +385 | 3285–3567, +288 | 282 |
| Zstandard frame, `h9` | 2040–2057, +103 | 1768–1785, +108 | 17 |
| Zstandard Huffman, `h33` | 7363–7400, +278 | 6802–6839, +264 | 37 |

For the four larger programs we selected the first group with the most arithmetic steps in each file. All fourteen selected groups yielded a location and a final negative constant. Every starting row in those groups matched a fact or a negated goal in the replay. This does not establish that every item in every file can be explained. No speed or productivity comparison was made.

On both ISAs, changing a multiplier to zero or supplying a different expected ID prevented the view. Isolated changes that ignored the helper header, divisor or expected contract each failed a regression test. The verifier kernels and language are the same as at `d7c1c25`.
