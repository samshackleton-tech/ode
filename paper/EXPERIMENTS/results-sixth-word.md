# The caller need not bound the sixth word

The reducer accepts any 64-bit value in its sixth input word. **The old restriction came from the contract of a helper.** On both architectures, in both orders of the calls, we removed that restriction without changing an instruction or a proof step. The caller must still supply all 48 bytes.

## Two words in the same position

The [reducer](results-reduction-component.md) represents an integer by five 51-bit limbs. It packs two candidates into four words each. Here are the calls and the first selection:

```ode
pack_limbs(&out a,&t)
pack_limbs(&out b,y)
let c = t.c
out.w0 := select(c == 1,a.w0,b.w0)
```

`t` is the result of adding 19 and propagating the carries. `y` is the original input. Both have a word at byte offset 40, but **`t.c` is the computed carry and `y.c` is not**. The selection uses `t.c`. Packing uses only the first five words of either argument.

In the original source the two buffers share a structure with a field `c: u64<0..8>`. This one declaration put a bound on the caller’s input, a demand on both calls of `pack_limbs` and a guarantee on the output of `fold`. We kept the guarantee and its proof in every case. We varied the other two obligations separately.

## Which change matters?

Each cell gives the result of checking four complete programs: the [two call orders](results-reuse-arithmetic.md) on x86-64 and AArch64. Both ordinary verifiers agreed in every case, as [predicted](prereg-sixth-word.md).

| What the caller supplies | `pack_limbs` requires sixth < 8 | `pack_limbs` accepts any sixth word |
|---|---|---|
| Sixth < 8 | 4 shown | 4 shown |
| Any sixth word | 4 proofs rejected at the call with `y` | 4 shown |

Removing only the caller’s obligation leaves `red` unable to establish the helper’s precondition for `y`. Both verifiers named the export and the missing field bound. A location replay found the second pack in the original order and the first in the exchanged order: +85 and +71 bytes on x86-64, +84 and +72 on AArch64. This is a failure of the supplied argument, not a counterexample to the computation.

Removing only `requires x.u64(40) < 8` from the helper’s contract leaves the caller’s contract and the object intact. It removes 27 bytes from the certificate. Removing the caller’s obligation too **changes the contract the caller should ask for**. The independently computed canonical texts differ by precisely `requires a1.u64(40) < 8` with its indentation and newline, 1,543 bytes versus 1,515.

* Original: `j5iofpyr4qvod63qy4hnfog4ne525hsk42gvhqc4bs5ulnzgqm3q`
* Any sixth word: `rogqtvyq6l7gzx343hk7orhwixz2tg63dfbhchejwasn6anjnujq`

The [return theorem](results-reduction-bytes.md) applies to all twelve accepted jobs. For a linked program and a loaded entry meeting the contract and clear of writes to the program, the 32 output bytes give the little-endian remainder of the five-limb integer modulo `2^255 − 19`. The original permissions and postcondition still hold. The new ID retains both alignments, five limb bounds, `stack(256)` and `trace nothing`.

## Why not drop the fifth bound too?

The top word in `pack_limbs` is `(x.l3 >> 39) + (x.l4 << 12)`. We also dropped the helper’s bound at offset 32. Both verifiers rejected all eight such proofs in the helper. The location replay identified the shift by 12 at +102 on x86-64 and +116 on AArch64.

Here there **is** a numerical counterexample to the proposed helper contract. Give it four zero limbs and a fifth limb of `2^52`. [Theorem `Reduction.fifth`](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ReductionMeaning.lean) proves that the resolved mathematical definition gives exactly `2^64` for the top word and no value below `2^64`. No 64-bit word can supply it. This input is outside both export contracts. It does not show that `2^51` is the tightest possible bound for the helper.

## Evidence and reproduction

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/sixth_word.py) used `pack` with supplied certificates and audited the resulting binaries separately. It barred proof discovery. In all 24 cases, apart from the export name in `for`, the proof records matched the corresponding earlier certificate byte for byte: 125 decisions, 588 premises, 520 arithmetic steps and 68 group endings across the three functions. In the bundle header we rebound the name in `order:` and varied only the indicated helper requirements. Asking for the other ID failed on every accepted pair.

For a fixed call order and architecture, `.text`, call relocations and the symbol table apart from the export spelling matched the original. Each row below describes **each order** with both sixth-word demands removed. The audit covered all of `.text`, including alignment padding.

| C boundary | Instructions | Code bytes | Proof bytes | Hardware cases |
|---|---:|---:|---:|---:|
| SysV AMD64 | 113 | 477 | 120,255 | 1,024/1,024 |
| AAPCS64 | 120 | 504 | 150,886 | 1,024/1,024 |

On matching hardware, all 4,096 cases passed, including 3,072 outside the old domain. We checked four output words against integer remainder, both flanking words and the entire input. These are tests, not the proof. In two controls, we supplied a valid certificate with an extra newline or the valid object from the other call order. Both passed audit. The separate digest checks stopped each control before execution.

Use the earlier component and transfer builds as inputs. Run each `native` command on its own architecture with the corresponding audited files. A fresh build reproduced all objects, statements and certificates exactly.

```sh
python3 paper/EXPERIMENTS/sixth_word.py build COMPONENT_BUILD REUSE_DIRECTORY OUT
python3 paper/EXPERIMENTS/sixth_word.py native OUT x86_64
python3 paper/EXPERIMENTS/sixth_word.py native OUT arm64
```

This is a separate reduction component, not a change to the X25519 task. No compiler, verifier or proof rule changed.
