# Two contracts, one packing body

**The 40-byte input works with the ordinary verifiers.** We gave the two calls different contracts and proved both against one range of instructions. We did not change the verifier’s rules, search for a proof or change the export’s requested contract.

```ode
fold(&out t,s0,s1,s2,s3,s4)
pack_limbs(&out a,&t)
pack_five(&out b,y)
let c = t.c
out.w0 := select(c == 1,a.w0,b.w0)
```

Both packers read five 51-bit limbs and assemble four words. The difference is what their callers can say about those limbs:

* `t` is the whole six-word sequence that `fold` produced. The sixth word is a carry below eight. Asking for all 48 bytes preserves the mathematical description of that sequence. The caller uses the carry to choose the answer.
* `y` is the caller’s entire input, just 40 bytes. The shorter contract gives the packer all it needs without asking for a sixth word.

A [single packing contract](results-reduction-span.md) failed in both directions. The 48-byte version asked too much of `y`. The 40-byte version lost the link from `a` back to `fold`. [Keeping more facts in the verifier](results-frame-prefix.md) helped here but broke an older certificate elsewhere. Choosing a contract at each call solves this example without changing how Bob reads anyone else’s proof.

## What the two names buy

The [experiment](prereg-two-entries.md) used two typed Ode declarations with identical bodies. The compiler emitted two separate leaf functions. We first proved that layout. The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/two_entries.py) then checked the units for equality apart from the spelling of the entry, checked the calling convention and placed both local symbols on one complete range. Each call still names one of them. This was an explicit choice in the experiment, not an optimization in the compiler.

**Exchanging just the two promises failed even at the same address.** For each target we had a second valid certificate, from the opposite call order. The proof records after the header were identical. Only the assignments of the local contracts to `h1` and `h2` differed. With the other certificate both helpers still passed. The export failed at the call that supplied `y` to the 48-byte contract. Location replay gave these byte offsets in the export for both layouts:

| Target | Pack `t` first | Pack `y` first |
|---|---:|---:|
| x86-64 | +85 | +71 |
| AArch64 | +84 | +72 |

Removing either packer’s proof records stopped verification in that helper, not the other one. So did changing just its fifth limb read from offset 32 to 24 in the mathematical promise. Both verifiers rejected all 40 altered pairs: two omissions, two wrong promises and one exchange per build. The front end separately rejected all eight attempts with the previous 48-byte export ID.

## Costs

Both verifiers gave `shown` on all eight builds. The two orders gave the same counts in each row. Instructions count distinct starts. Each object has four named functions, one export and complete coverage. Section sizes include alignment padding. All sizes are bytes.

| Target | Packing layout | Instructions | `.text` | Object | Certificate |
|---|---|---:|---:|---:|---:|
| x86-64 | Separate | 141 | 605 | 3,032 | 156,692 |
| x86-64 | Shared | 113 | 477 | 2,904 | 156,692 |
| AArch64 | Separate | 153 | 648 | 3,072 | 193,965 |
| AArch64 | Shared | 120 | 504 | 2,928 | 193,965 |

The shared layouts have exactly the `.text` of the earlier three-function 40-byte jobs. Both packer symbols cover bytes `[160,274)` on x86-64 or `[176,308)` on AArch64. The relocation sites, kinds, addends and target ranges match those earlier jobs. The symbol references differ. The new objects cost 32 more bytes than those earlier objects, not one more instruction.

**Sharing code did not save a proof.** We kept the `fold` and export records and copied the original packer argument twice. The extra copy has 425 lines: 13 `t open` records, 206 premises, 182 arithmetic steps and 24 conclusions. Including headers, the certificates grew by 36,437 bytes on x86-64 and 43,079 on AArch64 over the earlier 40-byte attempts. Each verifier establishes each promise separately. For a given source and target, both layouts have byte-identical certificates and decoded statements.

## Scope and reproduction

The expected export is `7lesukzigwpzbdqbpkswykwa2a2sapv5twyz7ldkny4p57ohmlsa`, with `stack(256)` and `trace nothing`. Both sources on both targets gave the earlier canonical bytes. This is the separate reduction component, not the complete X25519 program. The object audit ends before linking. The earlier [numerical and entry argument](results-reduction-entry.md) specifies a 48-byte input, and its model gives each name a separate address. It does not establish those conclusions for the new builds. We did not run them on hardware here.

Run `python3 paper/EXPERIMENTS/two_entries.py SIXTH_WORD_BUILD SPAN_BUILD NEW_DIRECTORY` with the outputs of [sixth_word.py](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/sixth_word.py) and [reduction_span.py](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/reduction_span.py). With proof search barred, the driver reproduced all sixteen prior outcomes: four `shown` and twelve proofs rejected. Repacking each separate layout directly from source with the supplied certificate reproduced the object. Two fresh repeats matched all 164 files. Changing one packing body or the argument registers stopped the sharing test on both targets.
