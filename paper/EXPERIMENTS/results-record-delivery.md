# The bytes that reach the verifier

A proof says `t open 03`. Put a carriage return between the two digits. Does the proof still say to open call 3?

At `1634795` the Lean reader said yes. The Rust reader stopped. Going through `audit` changed the carriage return to a line break before either verifier saw the file. The [record rule](../../proof-core/README.md#proof-records) gives one answer: reject that spelling. An auditor who sends the same certificate to both verifiers now gives them the same bytes that arrived.

## Files

We used the [doubling loop](results-advance.md) on x86-64 and AArch64. Each row below gives counts of trials, before and after the repair. There were 48 file trials per target: 47 distinct pairs of statement and proof, with the LF control repeated in both series. The audit trials are a subset: the statement came from the object, and we supplied the proof.

| Observation | Before | After |
|---|---:|---:|
| Standalone readers disagree on acceptance | 28 of 96 | 0 of 96 |
| Verifiers disagree through `audit` | 16 of 60 | 0 of 60 |
| Both verifiers receive the exact raw proof in `audit` | 50 of 60 | 60 of 60 |
| All five file paths accept | 28 of 96 | 22 of 96 |

The five paths are Lean, Rust, location replay, outline replay and the interactive program starting from a complete file. After the repair they agreed on the other 74 refusals too. A separate arithmetic control changed a premise from `r 100 …` to `r 99 …`. The spelling was legal; the derivation failed. A refusal can contain the word “shown”, so the driver tests the verdict at the start of the reply.

What stopped passing? A lone CR at EOF and a tab inside an expression could pass both standalone readers. A file with CR alone between records could pass both through `audit`, even though neither accepted it directly. These inputs now fail. CRLF, a final record ending at EOF, repeated ASCII spaces, blank lines, names beyond ASCII and leading decimal zeros still work. The packer emits LF. The helper declarations at the front of a bundle retain their source syntax. The proof viewer counts physical lines from one and hashes the whole file as received.

## A question must include all its records

The last seven records of the directed proof complete it. We sent `lines 8`, those seven records and EOF. The old driver reported `shown`: it counted EOF as the eighth record. The repaired driver stops. An actual blank eighth record succeeds. A complete arithmetic group can end a batch; part of a group cannot. Among 20 stream trials the old driver missed six valid requests and accepted two short ones. The new driver accepted the ten valid requests and stopped on the other ten. A malformed count or UTF-8 sequence gets a diagnostic and an end marker.

Three more distinctions mattered:

* **Declarations and items.** A `check` and a false `fact` added in a batch were parsed and then discarded. The interactive driver now requires declarations in the initial file. In both file readers, starting a proof item closes the preceding declaration. A later field cannot reach back across the item.
* **A reply and its question.** After a complete initial proof, the Python session returned the same `shown` even for a request with `t extra` appended. A changed question now gets a fresh replay. The added item fails.
* **One function and a file.** `--only` legitimately ignores other functions’ deductions. A proof fragment in the cache could therefore pass the test for one function while carrying another section. Cached and supplied fragments must belong to one section. A separate complete file may of course contain many.

These were differences in reading or submitting a proof. None demonstrates a false mathematical conclusion by the verifier.

## Evidence and limits

The [registered tests](prereg-record-delivery.md) included 28 isolated reversals: 19 in Python, eight in Lean including the experimental adviser, and one in Rust. All 28 failed the intended checks. The Rust change also failed its parser unit test. The 27 record tests passed before the reversals and again in a fresh copy afterwards. In particular, they capture the actual bytes on both successful and failed audits of a raw function, a function requiring only a header, and a two-function bundle. Invalid UTF-8 in helper source stops in the front end; in the raw suffix it reaches both verifiers and both reject it.

* Both verifiers accepted all 14 [frozen pairs](../PROPOSALS/arithmetic-premises.md), with 89,799 code bytes and 9,271,748 proof bytes. The twelve loop fixture files, including objects and certificates, matched the earlier builds byte for byte.
* The [conditional caller](results-contract-first.md) and [four compositions](results-delivery.md) gave identical Lean reports with LF and CRLF. The [relay](results-machine-relay.md) reproduced its binding, image and native test records on both hosts. The [two-entry reducer](results-two-entries.md) reproduced all 164 files, its 40 negative cases and its [placement report](results-placed-traces.md). The full-run study identifies the exact rule sources separately from the historical prefix experiment (`1634795`).
* With the proof cache off, 274 tests and 4,069 subtests passed. Three platform-specific skips passed on hosts with the required tools or processor. All 37 Rust tests, the eleven Lean statement checks and the axiom checks passed. All six reference builds passed the offline preflight. The saved X25519, frame and Huffman pairs also passed both verifiers and 26, 50 and 56 native cases respectively on each target. No live cOder trial.

`Reader.lean` grew from 482 to 525 lines and the Rust parser from 1,557 to 1,583 including its tests. The fifteen Python files in the audit inventory grew by 30 lines in total. `Core.lean` stayed at 8,184 lines. The soundness proofs stayed at 51,959. The theorems concern the decoded job, not the readers. Agreement on these tests is not a proof that the readers agree on every input.

## Reproduction

[Build the verifiers](../../proof-core/README.md#replay-a-proof), then run these commands from the repository root. Choose a new output directory for the loop.

```sh
ODE_PROOF_CACHE=0 python3 proof-core/test_records.py
python3 paper/EXPERIMENTS/advance.py loop
python3 paper/EXPERIMENTS/record_delivery.py loop
ODE_PROOF_CACHE=0 sh run-tests.sh
```

The [comparison](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/record_delivery.py) prints five acceptance bits for each file trial, then the two audit bits and `same` or `changed` where applicable. A stream trial has one bit. `!` marks a process or framing error. For the earlier reading, build `1634795` in another directory, copy only `record_delivery.py` into its `paper/EXPERIMENTS/`, and point it at the same loop directory. It reports 54 rows differing from the rule and exits 1. The repaired readers report zero and exit 0.
