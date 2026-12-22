# Three cases instead of four

To tell whether two bits differ, add them and take the low bit. The [previous proof](results-named-cases.md) considered all four inputs. This one asks a different question: **which of the three relations between the two numbers holds?**

```text
                     a >= b ?
                  yes        no
               b >= a ?      a < b
              yes     no
              a = b   a > b
result          0       1      1
```

The equal case includes both `0 + 0` and `1 + 1`. We can settle it once. The proof uses 23 arithmetic steps instead of 41. The machine still executes the same four instructions.

## The whole decision

When neither answer to an order question follows from the available facts, divide the proof of the return on the difference `d` that the question supplies. The two cases are `d >= 0` and `d < 0`. For a three-way comparison, consider `-d` too. Use the first row for which arithmetic rules out neither case. If a comparison remains after the first division, apply the same procedure again.

For `a == b`, the first row is `a - b`. The negative case establishes `a < b`. In the other case, `a >= b` already holds, so asking that question again would achieve nothing. Use `b - a` to separate equality from `a > b`.

This [procedure](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/comparison_cases.py) does not look up the inputs, their registers or their bit bounds. It sees a comparison and the available facts. The bounds still matter to the **proof**: when `a > b`, for example, the bounds force `a = 1` and `b = 0`.

## Read the proof of the equal case

Build the ordinary tools, then use a fresh directory:

```sh
python3 paper/EXPERIMENTS/comparison_cases.py trials
python3 lang/ode_tool.py advise trials/changed/arm64/changed.o \
  --proof trials/changed/arm64/changed.proof --line 28 \
  --expect-contract 2odwsvgzjoia3ehmrp7epdqvemkwsqbafj6cmqfcx7iqi3y7ctsq
```

At the return at byte offset 12, the proof has both `a >= b` and `b >= a`. The mask instruction at offset 8 supplied the relation between the sum, a quotient `q` and the low bit `r`:

```text
a + b = 2*q + r,    0 <= r <= 1
```

Suppose the desired `r <= 0` were false, so `r >= 1`. The following deductions are the actual steps at lines 27–31, with `a`, `b`, `q`, `r` for the display's `v0`, `v1`, `v33`, `v34`.

```text
27    2*b >= 2*q + r      since b >= a
28      b >= q + 1        since r >= 1 and b, q are integers
29    2*q + r >= 2*b      since a >= b
30      q >= b            since r <= 1 and q, b are integers
31     -1 >= 0            adding lines 28 and 30
```

That contradiction proves the bound. The two divisions by 2 in the arithmetic evidence need no parity rule in the verifier. In particular, rounding down the constant `-1/2` on line 28 gives `-1`, not zero.

## Does the idea travel?

The [registration](prereg-comparison-cases.md) added two programs. In `low` the inputs are full words. The compared bits are computed inside the program. The difference in the question refers to columns 18 and 20 on x86-64, 34 and 36 on AArch64. The same two decisions work without naming either value.

In `distance`, the machine selects the greater and lesser words and subtracts. On the path where `x < y`, the comparison is settled already. On the path where `x >= y`, only the division on `y - x` is needed. The conditional moves and selects are machine instructions. The extra proof division is not.

Every row below represents two objects. A pair within a cell gives x86-64 first and AArch64 second. The counts of divisions, incremental requests and arithmetic steps agreed across targets. Both ordinary verifiers gave **shown** on every proposed complete file. The final column gives the result of ordinary automatic discovery, separately.

| Program | Code bytes | Divisions | Requests | Steps | Proof bytes | Ordinary search |
|---|---:|---:|---:|---:|---:|---|
| `changed` | 11 / 16 | 2 | 19 | 23 | 1,308 / 1,500 | no proof found |
| `low` | 22 / 32 | 2 | 19 | 23 | 1,812 / 2,708 | no proof found |
| `distance` | 27 / 32 | 1 | 20 | 6 | 558 / 426 | no proof found |
| `adjust` | 26 / 24 | 1 | 19 | 12 | 820 / 578 | shown |
| `either` | 58 / 56 | 2 | 46 | 29 | 1,572 / 1,494 | shown |

The three earlier programs kept their exact objects. The two successful automatic controls gave the identical proofs. The other six automatic attempts all stopped at `need compare`. On `changed`, against the earlier names in declaration order, requests fell from 31 to 19 and proof size fell by 40.6% on x86-64 and 31.6% on AArch64. These are counts, not timings.

## Controls and limits

Reversing the initial sign on each three-way comparison exchanged the two strict cases in `changed` and `low`. In `distance` the same fact already ruled out one division in either order. The certificates were identical there. Reversing a row **without** rebuilding its evidence is different. Both verifiers rejected that alteration and the loss of the last required application in all 16 files, 32 negative controls altogether.

Discovery used 246 requests for the ten forward attempts and 116 for the six reversals. Inspection used 316 separate prefix replays plus one case outline per file. Replay checked the proposed rows and their positions at actual returns. The original and name-based experiments reproduced their earlier files separately.

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/proof_choice.py) still knows how to find the beginning of a case in these particular return proofs. In general a question may arise inside a loop or before the values in its row even exist at the proposed division point. This experiment establishes neither a general insertion method nor a reason to split every difficult proof. No production search policy or verification rule changed.
