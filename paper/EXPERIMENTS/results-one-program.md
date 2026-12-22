# One program meets both contracts

In the shared x86-64 layout the two packing calls enter at address 4256 in the model. One asks for a promise about a six-word temporary, the other a promise about a five-word input. [Theorem `Reduction.one_program`](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ReductionMeaning.lean) establishes both promises for **the very same program `p`**:

```text
Meets world pieces first.contract  defs p
Meets world pieces second.contract defs p
```

Each `Meets` has its own entry conditions, permissions and postcondition. This does not let a caller supply five words to the six-word contract. [Exchanging the promises](results-two-entries.md) failed at exactly that call.

## Why the name matters, and where it stops mattering

A call looks up its target by name. Keep the world fixed, including that lookup. Once the machine is running a particular function, fetching uses its address and code, not the name on that program. `run_as` proves this by induction on `RunsPlain`. At a call the callee, its execution and its promises stay fixed. The induction applies to the caller’s continuation. A tail call needs no continuation.

`meets_at` then transfers an entire contract when the program addresses and complete decoded code agree. `verify_all_sound` supplies the original two `Meets` conclusions, one per name. `one_program` takes the program found for the first name and transfers the second conclusion to it. This proof neither redirects a call nor assumes that one contract implies the other.

## Where the instructions are

The [registered comparison](prereg-one-program.md) used all eight [pinned jobs](prereg-five-words.md), both ordinary verifiers and the complete certificates. The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/five_words.py) read the symbol offsets and extents from each audited object. We set the section origin to 4096. These are model addresses, not addresses observed on hardware. Both call orders gave the following placements. The packing columns follow call order, not argument type.

| Target | Layout | Fold | First pack | Second pack | Export |
|---|---|---:|---:|---:|---:|
| x86-64 | Separate | 4096 | 4256 | 4384 | 4512 |
| x86-64 | Shared | 4096 | 4256 | 4256 | 4384 |
| AArch64 | Separate | 4096 | 4272 | 4416 | 4560 |
| AArch64 | Shared | 4096 | 4272 | 4272 | 4416 |

All eight placements passed. The one-program argument applies directly to the four shared layouts. In the separate layouts the code matches but the addresses differ. This argument does not assert that the two copies behave differently.

## What `Linked` says

For each function in the job, `Linked` requires a program under that name with its decoded instructions and room for them in the address space. `binds_iff` proves that the experiment’s lookup test is equivalent to exactly that hypothesis. It does **not** compare one function with another or check an object’s symbol sizes.

We therefore checked more. The names must match in order without repeats. The instructions of each function must cover its positive extent consecutively from offset zero. Ranges must be separate or coincide exactly. At a common base the decoded code must agree, including offsets, effects, operand bindings, next positions and feature requirements.

We applied each model control to all eight jobs. The verdict on the object is not a verdict on a changed model description.

| Control | `Linked` | Full placement test |
|---|---|---|
| Omit a name or repeat one in place of another | No | No |
| Shorten a range by one byte | Yes | No |
| Leave a gap by dropping the first instruction of the fold in a model copy | Yes | No |
| Overlap part of the two packing ranges | Yes | No |
| Coincide, but remove an operand binding from one decoded copy | Yes | No |
| Coincide with identical code | Yes | Yes |
| Move every function by 16 bytes | Yes | Yes |

A model can thus pass the placement test without describing the recorded object. The observation about a particular layout also depends on matching the offsets to the object. We made that comparison separately. The physical linker remains outside the proof.

Run `python3 paper/EXPERIMENTS/five_words.py place TWO_ENTRIES_BUILD`. The reported flags are range and name checks, `Linked`, equal code at equal bases, a common packing address, and the full placement test. The gap check supplements the registered controls. Removing address or code agreement from the argument broke the corresponding Lean proof. The original numerical comparisons still passed. We did not change the model or either verifier.

This supplies the `Linked` premise of the [numerical result](results-five-words.md) for these worlds. It does not construct a caller state for every number.
