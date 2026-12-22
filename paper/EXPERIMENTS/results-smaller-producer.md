# Give the direction first

On eighteen small return proofs, a guided producer with a 44-line decision loop got the same fourteen successes and exactly the same certificates as one with a 677-line loop. **Most of the saving came from when we gave the direction, not from deleting the other strategies.**

The direction was the same for every function: if arithmetic cannot settle an order question at return, divide the proof on the comparison itself. The [adviser](results-case-start.md) supplies the beginning of the current return case, which columns exist there and how much division depth remains. No list of variables, instruction offsets or positions comes from an earlier proof.

Consider `changed`. The code adds two bits and keeps the low bit. The specification asks whether they differ. The proof can [divide on their order](results-comparison-cases.md), then distinguish equality from the remaining strict case. What should the producer do when the first comparison stalls?

* **Full, guided** first tries to finish without a division. It retries with divisions permitted. Discovery took 25 requests on each target.
* **Early** permits the division on the initial attempt. Everything else about the full search stays the same. It took 21 requests.
* **Small, guided** uses the same arithmetic and the same position. It continues from each proposed division directly rather than first probing the division and then asking about it again. It took 19 requests.

All three produced the same evidence on each architecture. Each made three further requests to see whether it could trim the proof. The CPU did not branch on the bits.

## What we kept and what we took out

In the small loop, answer an arithmetic question with the existing solver. At a branch, refute the path if possible, otherwise keep it. On a disequality use `live`. Carry the one available candidate or open the single applicable definition. For a comparison, keep the full producer’s order of arithmetic tests. When a division is needed, rewind to the one indicated point. Stop on ambiguity or a question outside the loop’s repertoire. The loop tries no rival opening, alternate path or different position.

This is **not a 44-line prover**. The count is the physical span of `_solve_from`, including its signature. The disposable Python producer went from 2,990 lines to 2,357. It still contains parsing, the arithmetic solver, budget handling, loop preparation, trimming, diagnostics and support routines the smaller loop need not call. The ordinary version has 2,983 lines. The measured adviser has 1,031 Lean lines versus 1,004 in the ordinary one. The compiler and both final verifiers stayed fixed.

## What the work counts mean

Each row covers the same nine functions on both architectures, including failures, retries and both efforts where applicable. Discovery and trim are Python requests. Replies count actual responses read from the adviser, including the first response in each session. The producer charges one fact unit per request plus one per returned fact row. Arithmetic units are the existing solver’s charges. Neither measure counts machine instructions or time.

| Producer | Shown | Discovery | Trim | Replies | Fact units | Arithmetic units |
|---|---:|---:|---:|---:|---:|---:|
| Ordinary (P0) | 4 | 288 | 12 | 290 | 12,778 | 75,734 |
| Full, guided (P2) | 14 | 402 | 30 | 394 | 16,680 | 119,334 |
| Early | 14 | 312 | 30 | 318 | 12,370 | 99,519 |
| Small, guided (P1) | 14 | 288 | 30 | 318 | 11,680 | 99,505 |
| Small, position withheld | 0 | 188 | 0 | 188 | 9,116 | 74,506 |

P0 delivered 4,464 certificate bytes with six divisions. Withholding the position from P1 delivered no certificate. Neither of these two versions does any extra leaf evaluation. P1 and P0 happen to have the same discovery count. P1 proves ten more cases and charges 23,771 more arithmetic units. Spending less by giving up sooner is not a gain.

Against P2, P1 saved 114 discovery requests and 19,829 arithmetic units. Early alone accounts for 90 requests and 19,815 units. Each guided producer needed 96 extra adviser evaluations of return leaves to locate its questions. A producer request and an adviser evaluation measure different work.

**Where did the last 24 requests go?** In a separate replay we counted calls of `Session.ask` and reads of actual replies. Early asked twice in immediate succession about the same prefix at every one of the 24 divisions. The second request always reused the reply in Python. It still charged a request and counted the facts again. Removing those repeats from the log left exactly P1’s observed prefixes, questions, positions and read counts. Removing those requests saves 690 fact units but no adviser replies.

The remaining 14 arithmetic units were seven per architecture on `either`. The full procedure investigates which side of a disequality is possible. The small one goes straight to `live`. Both made the same choice here. This is no evidence that direct choice is sufficient elsewhere.

The ordinary producer also charged six immediate repetitions at successful divisions. They account for 232 fact units. This is a reason to test passing the reply forward instead, separately from changing the search order.

## Controls and limits

* P0 proved `adjust` and `either`. The guided versions also proved `changed`, `low`, `distance`, `keep_left` and `inline_change`. The fourteen certificates total 15,714 bytes, with 24 divisions and 232 arithmetic steps. Both verifiers rejected all fourteen copies missing the first division. We matched each P1 division to its exact submitted prefix, position and replayed return tree.
* Without a position P1 lost all fourteen proofs. It has no alternative position search, even for `adjust` and `either`. In `before_return` the comparison belongs to loop entry. In `parity` the return-case position precedes the columns in the comparison. Neither prompted a division. The procedures stopped at the same questions on both targets.
* Measuring individual messages preserved the recorded search events, outcomes and proof bytes. Fresh builds reproduced the results. This is a deliberately selected set of return problems, not an argument for deleting the full search in production. No change was installed.

Use [the driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/smaller_producer.py) at the revision of this report: `python3 paper/EXPERIMENTS/smaller_producer.py NEW_DIRECTORY`. The [registration](prereg-smaller-producer.md) fixes the inputs and procedures. The driver builds a separate adviser, runs each pack in a fresh process with proof caching off and compares the objects with the frozen bytes. Bob’s verifiers consume ordinary certificates without the experimental producer.
