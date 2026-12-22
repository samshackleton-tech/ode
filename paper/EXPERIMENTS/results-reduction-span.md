# Five limbs fit. Their description does not travel with them.

We predicted that the [reducer](results-sixth-word.md) could take a 40-byte input with the same instructions and proof records. **Both verifiers rejected all four such proofs.** The surprising case is that even a 48-byte caller lost its proof when we asked the packing helper to require just 40 bytes.

The [comparison](prereg-reduction-span.md) crossed the export’s input size with the packing helper’s. Each cell covers both orders of the calls on x86-64 and AArch64. We predicted twelve successes and got four.

| Caller supplies | Helper asks for 48 bytes | Helper asks for 40 bytes |
|---|---|---|
| 48 bytes | 4 shown | 4 proofs rejected at first output store |
| 40 bytes | 4 proofs rejected at call with original input | 4 proofs rejected at first output store |

These are failures of the supplied proofs. They do not show a wrong answer or an access outside the input. The [trace observation](results-reduction-trace.md) did not establish the smaller contract either. The numerical and hardware stages required four successful short jobs, so we did not run them.

## Two calls, two reasons

```ode
fold(&out t,s0,s1,s2,s3,s4)
pack_limbs(&out a,&t)
pack_limbs(&out b,y)
let c = t.c
out.w0 := select(c == 1,a.w0,b.w0)
```

**The caller’s input `y`.** When the helper requires 48 bytes but `y` grants only 40, the call cannot establish the helper’s field bounds. The lookup for the containing region requires room for the helper’s entire argument. Both verifiers named the export and the missing bound. Location replay identified +85 and +71 in the two orders on x86-64, +84 and +72 on AArch64.

**The temporary `t`.** It still has 48 bytes. The first five words are the folded limbs, the sixth the carry. The verifier records the mathematical definition of this sequence. When the packer takes the whole sequence, the verifier can in turn describe each word of its output `a` by the packing definition applied to that sequence.

For a 40-byte request the verifier finds the right ten consecutive four-byte word identifiers, but the sequence has twelve. [Lean `keyToSVal`](../../proof-core/Core.lean) and [Rust `key_to_spec_val`](../../proof-core/verify2-rs/src/calls.rs) both require an exact byte count and matching identifiers to recover the sequence. The [Lean probe](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ReductionSpan.lean) replayed the straight path through the first select and observed the distinction at the call itself:

| Argument to `pack_limbs` | Word identifiers match the requested part | Sequence recovered | Packed output tracked by element |
|---|---|---|---|
| All 48 bytes of `t` | Yes, 12 | Yes | Yes |
| First 40 bytes of `t` | Yes, 10 | No | No |

The helper’s own proof still passes. The first visible failure comes later, when `red` stores the selected word, at +113 on x86-64 or +108 on AArch64. On the folded path the symbolic value is now a sum of two halves instead of one value attached to a definition. For example, the first store in the original x86-64 order asks for

```text
v101 + 4294967296 × v102 ≥ 0
```

Each half already has bounds from 0 to `2^32 − 1`. The requested inequality is true, but it is not a single known row. The next proof item is `t open 0`, a request to open a definition at return, not arithmetic evidence for the store. Giving this inequality a proof would not by itself restore the missing connection to `fold`.

## What changed, and what did not

We derived the expected contracts from the pinned Ode sources before comparing proofs. Changing the input length consistently in the export, the word selector and the serializer changed three bytes in the 1,515-byte canonical text:

* 48 bytes: `rogqtvyq6l7gzx343hk7orhwixz2tg63dfbhchejwasn6anjnujq`
* 40 bytes: `7lesukzigwpzbdqbpkswykwa2a2sapv5twyz7ldkny4p57ohmlsa`

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/reduction_span.py) packaged separate copies of the Ode code, not a new source implementation. Instructions, relocations and symbol layout matched, apart from the export spelling. In the proof header the helper input length changed together with its two wrappers. Apart from the export name, every proof record stayed the same. The 48/48 control reproduced the entire earlier object and certificate. All crossed identities failed. Two repeats matched all 106 files exactly.

Run `python3 paper/EXPERIMENTS/reduction_span.py SIXTH_WORD_BUILD NEW_DIRECTORY` with the normal verifiers. The probe reports intermediate facts; it does not grant a verdict. The exact-length restriction blocks this reuse. Changing what the verifier retains would need its own soundness proof and compatibility tests. No verifier, model or active task changed here.
