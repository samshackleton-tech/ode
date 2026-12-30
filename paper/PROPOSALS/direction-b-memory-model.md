# Proposal: Width-Indexed Memory Facts and Uniform Word Arrays (Direction B — Option 3)

Status: built (Option 3 of the review). Sections 1 and 3 are the proposal as it was reviewed; Section 2 says what was built.

## 1. Motivation

Memory on x86-64 and AArch64 is bytes, and a type says how many bytes to read at once and how to interpret them. Today three separate mechanisms make proofs over multi-byte arrays larger and slower than the code warrants:

1. **O(N) 32-bit word expansion on non-word calls (`Core.lean:symCallB`).** On every call to a helper writing an `out` byte array (`pack_ek_dk`, `encode12`, `sha3_256_800`, `fe_mul`, ...), `symCallB` eagerly runs `callTouch` + `callFrameTouch` + `callB` -> `Sym.newWords`, allocating `n / 4` fresh 32-bit word unknowns and pushing `n / 2` `ranged32` linear facts into `s.facts` even when the caller uses no 32-bit word-table or SIMD operations. On ML-KEM-512, this alone pushes three straight-line 8-line wrapper functions over the 1,600 linear-fact cap (`kg_pack_all`: `1,703` facts = `16 + 192 + 192 + 1,216` from 4 calls + `87`; `pke_enc_v`: `1,656`; `pke_decrypt`: `1,731`), blocking all three ML-KEM-512 operations on baseline `89c7624b`.
2. **Byte expansion on multi-byte snapshot reads (`Core.lean:readBytes`, `readMutBytes`).** Machine loads of 2, 4, or 8 bytes from read-only `region`s or mutable snapshots (`.inRun`, `.mutCall`) spawn `w` byte unknowns, `2w` range facts, and a `w`-term linear sum (`b0 + 256*b1 + ...`). Three separate read caches exist (`Sym.bytes`, `Sym.mutBytes`, `Known.load`), alongside `rowUpper`/`symSplit` recovery helpers.
3. **Representation-tracking byte packing in the contract readers (`ExecRead.lean`, `exec_read.rs`, `ode2_acc.py`).** Byte views `a.u16(i)`..`a.u64(i)` expand into byte sums (`bytesAt`). Fixed arrays `[N]u16` and `[N]u64` are byte-packed through ~450 lines of width-tracking code (`packWidth`, `packedIn`, `isPacked`, `packedWidth`, `adaptArr`, `elementOf`, `withBytes`), while `[N]u32` uses a separate integer-list path (`words`, `ensuresW`).

### Measured baseline on `89c7624b` (cold, `ODE_PROOF_CACHE=0`, `--verifier both`)

Measured on x86-64 Linux (and M6 basket where noted):

- `keccak_f1600`: x86-64 5.26 s pack, 5,004 B proof (`q=80, d=58, t=10`), Lean 1,200.6 ms / Rust 41.4 ms; arm64 5.76 s pack, 5,120 B proof (`q=76, d=58, t=10`), Lean 1,202.0 ms / Rust 40.7 ms (M6: Lean 961.1 ms / Rust 24.3 ms). One `u64` lane load creates 8 byte unknowns (`32..39`), 10-term `d` rows up to `2^56`, and an 8-step `256`-chain `q` refutation.
- `x25519`: x86-64 21.05 s pack, 68,082 B proof (`q=725, d=964, t=159`), Lean 4,533.9 ms / Rust 151.4 ms; arm64 24.77 s pack, 68,491 B proof (`q=683, d=964, t=159`, 73 explicit `256`/`2^56` byte-recombination `q` chains), Lean 5,420.2 ms / Rust 157.9 ms.
- `ed25519_pubkey`: x86-64 21.82 s pack, 62,774 B proof (`q=624, d=807, t=157`), Lean 4,615.7 ms / Rust 156.0 ms; arm64 25.97 s pack, 63,714 B proof (`q=588, d=807, t=157`), Lean 5,477.7 ms / Rust 168.5 ms.
- ML-KEM-512 `ntt_bfly_out` (15-line `[256]u16` loop, arm64): 9,502 B proof, 379 lines (`q=173, d=136, t=49`) with repeated `d -1 v0:-1 v1:-256` and `q ... 256 ...` chains.
- ML-KEM-512 `keygen` / `encaps` / `decaps` (x86-64): all three fail at `kg_pack_all` (1,703 > 1,600 facts), `pke_enc_v` (1,656 > 1,600 facts), and `pke_decrypt` (1,731 > 1,600 facts) due to `callB` (`Sym.newWords`).
- Record fields: replacing `__ode2_rd_u64` with inline `b.u64(o)` lost `test_31`'s proof (32 asks spent) because `b.u64(o)` expanded to 8 bytes.

Proofs are written by smart intelligences using simple proof-writing tools, not primarily by smart proof-writing compilers. Width belongs to an access, not to the identity of memory or the representation of an array.

## 2. Design, as built

Machine memory remains `mem : Nat -> Byte`, `Val` remains `.int | .bool | .list`, and all 11 top-level soundness theorem statements in `proof-core/test_sound.py` are as they were. `Piece` remains the authority for *current* writable memory (`frame` and `out w`); `Sym.tab` / `Says.words` remains the path for 32-bit SIMD lanes. What changed is what a *read* is: **a read of 1, 2, 4 or 8 bytes is one number, in code, in contracts and in proofs.**

### 2.1 Part A: the bounds of a word when the word is used

`Sym.newWords` keeps `Known.word32 s.nvars (s.nvars + m)` and no longer adds `2 * m` facts to say that each new word is below `2^32`. `valOfTerm` adds the two bounds of one word where a scalar operation uses it. A call that writes a byte array adds `O(1)` facts, not `O(n)`.

### 2.2 Part B: one table of reads, and one step that splits a read

`Sym.spans : List (Nat * SVal * Row * Nat)` replaces the two tables of bytes. `(v, src, o, w)` says that the unknown `v` is the `w` bytes of `src` from `o` on, the lowest first (`loadN`, one decoder for memory and for lists). `src` is what does not change: an input array, what a `mut` array held at entry, or the bytes that a call gives. A new read adds one unknown and two facts. The table also says of each read that it lies in its source; so that is shown once, and a read of the same bytes again asks nothing of the proof.

Four rules say when two reads are the same number. None of them searches.

1. **A word keeps the form of its first read** (`Sym.readBefore`): the unknown that it was read as, or else the sum of its two halves, where these were read.
2. **A field of a word is a narrower read** (`Sym.cut`): of a word that was read whole, `v % 256^k` and `v / 256^k` are the reads of its bytes before and from `k` on.
3. **A sum that is a word is that word** (`Sym.whole`): a sum of `n` numbers that the facts plainly say is a word read before, by `n` equal parts. So a contract may spell a word out, `b[o] + 256 * b[o + 1]`, by whatever definitions.
4. **An array is compared as wide as it was written** (`Owed.run`): bytes that were written as one number of 2, 4 or 8 bytes are compared with one read of the array that is promised.

One proof step relates reads of different widths: `t split1 v`, `t split2 v`, `t split4 v`, "the word `v` is the sum of its parts of this width", with `v = 0` for the read that is being made ("read this by parts"). It stands before a read, at most once for each word read before, and only where another read may share a byte with this one. It adds one equality: the word stays the one unknown that it is, and is also that sum. `t nosplit 0` ends such steps.

### 2.3 Part C: one read in the contract too, and a type that says how an array is held

- `a.u16(i)`, `a.u32(i)`, `a.u64(i)` reach the verifiers as calls of the language itself (`.u16`, `.u32`, `.u64`; a name with a dot in front is no name that a contract can define). Their value is what the sum of bytes was (`digits`). A definition whose whole body is one read, `spec fn rd32(b: []u8, o: nat) -> nat { b.u32(o) }`, is that read wherever it is used, so a name for a read costs no proof step (`Core.readOf`). A call that returns such a number gives it by the name that it has: the register then holds the word that was read, not another number equal to it (`Core.Sym.returned`). The code that wrote these sums out, in three readers, and the code that recognised them again, in two verifiers with its proofs, is gone; so are the definitions `__ode2_rd_uW` that the front end made for the fields of records.
- The type of an array says how it is held, wherever it stands: `[N]u16` and `[N]u64` as bytes, any other as the list of its elements, and a list written out as a list of numbers. The tracking of names in the three readers is gone. A new element of such an array is written as its bytes in the form in which the verifier takes a stored word apart, by one division by 256 after another. (This part went to `main` first, by itself: the tracking misread an array of `u64` inside an array.)

**What was planned and not built.** *Typed arrays as lists of integers at every boundary* (`.ints2`, `.ints8`, a width on `SVal.put`): the tracking code that it was to remove is gone without it, and it would add a second form of every `mut` array to `Core.lean`. What it would still give is one step, not `W/8`, for `a with [i: v]` on `[N]u16` and `[N]u64`. *A rule that joins narrow reads* was dropped in the review; rule 1 does that work.

### 2.4 Measured, as built

Every exported function of the repository that both can prove, 160 with both targets, packed and then verified with `main` and with Direction B on an idle machine (five times each, the least time taken). Each cell has the sum for `main`, then for Direction B.

| | x86-64 Linux machine | Apple M6 |
| --- | --- | --- |
| Lean verifier | 105.1 s, 63.1 s (-40%) | 79.5 s, 48.3 s (-39%) |
| Rust verifier | 12.5 s, 11.0 s (-12%) | 6.5 s, 5.9 s (-9%) |
| Finding the proofs | 1,210 s, 865 s (-29%) | 1,014 s, 704 s (-31%) |
| Proofs | 5,465,176 B, 4,620,107 B (-15%) | the same |

The machine code is byte for byte what it was. The three operations of ML-KEM-512, which `main` cannot prove, take 2 to 3.5 s to prove for either target, and 0.2 to 0.4 s to verify in Lean.

What it costs:

- *Lines.* `Core.lean` has 90 lines more (8,397 to 8,487), `Contract.lean` 12, the Rust verifier 160, the soundness proofs 499. The readers have 60 lines less, after 108 that went to `main` with the mend of Part C.
- *A few slower checks.* In Lean on the M6: `sha512_compress` by 5 to 7%, `elf_gate` by 4 to 6%, and some programs that take 4 to 7 ms by up to 0.4 ms. Two proofs grew by more than 3%, those of `sha3_256`.
- *Some slower searches.* Of the 160 packs 33 take longer, most of them by hundredths of a second; the greatest loss is `aead_open`, 1.2 to 2.5 s.
- *Other IDs.* The text of 12 function contracts and 5 program contracts of the examples now says `b.u32(o)`; a contract that reads a field of a record of 2, 4 or 8 bytes has another ID too.
- *Proofs that were made before.* Of 11,203 recorded proofs that `main` accepts, 142 are refused, since a step of theirs is needed no more or has another form. The prover makes them again. None that `main` refuses is accepted.
- *One form is harder.* A contract that spells a word out as a sum of bytes at a computed place can end without a proof; `c.u64(8 * i)` is shown.

## 3. Meters & Acceptance Gates

- **Meter 1 (Accord & Ode language reports):** +0 Ode productions, +0 Accord productions, +0 reserved names in `Contract.own`, +0 added report pages; the canonical `.acc` of a contract that is not rewritten, and does not read a record's fields, is byte-identical.
- **Meter 2 (recipient verifiers):** track verifier lines (`Core.lean` + `verify2-rs`) and reader lines (`ExecRead.lean` + `FnRead.lean` + `exec_read.rs` + `fn_read.rs`) separately from Python/prover lines; require net negative combined lines and flat or faster cold M6 verification on every case of the fixed basket (including SIMD regressions BLAKE3, ChaCha20, SHA-256).
- **Local cold-load delta:** `w -> 1` unknown, `2w -> 2` range facts, `w -> 1` terms in the returned row (`-1/-3/-7` unknowns, `-2/-6/-14` facts at widths 2/4/8).
- **Soundness & parity:** 11/11 `proof-core/test_sound.py` theorem statements intact, standard axioms only, zero open gaps, zero heartbeat overrides, `/tmp/unusedlean.py proof-core == []`, `corpus3 apart = 0`, adversarial overlap/rejection tests on both ISAs, cold dual-ISA green.
- **Staging:** measure Part A, Part A+B, and Part A+B+C separately against the same frozen `89c7624b` baseline (and test an in-place `[N]u16` update separately without modifying measured benchmark kernels).

## Dual-Wirth Review

Four independent reviews (GPT-6.2 Sol Delta & Fresh, Claude Sonnet 5.5 Delta & Fresh; `$0.7876`) audited the initial draft against primary source excerpts (`Core.lean`, `Contract.lean`, `ExecRead.lean`, `SoundState.lean`). All four agreed on the diagnosis and rejected the initial draft as written in favor of Option 3, producing six concrete changes adopted above:

1. **Drop `join` and drop eager splitting (4/4).** Keep one checked partition rule (`t split{1,2,4} v`) that reuses existing narrow spans; this covers wide-first, narrow-first, and shifted overlaps (`4@0` with `2@3` via width-1 partition) with zero verifier search.
2. **Do not add bare `read`/`le_ints` to `Contract.own` (3/4).** Taking bare names steals user identifiers and breaks canonical ID stability; collision-proof internal names (`.u16`/`.u32`/`.u64`, `.ints2`/`.ints8`) keep Meter 1 at +0 reserved names and preserve 100% of existing canonical `.acc` IDs.
3. **Use one function-backed `loadN` decoder and validate only the `w` accessed bytes (4/4).** `loadN (f : Nat -> Nat) o w` unifies `s0.mem` and semantic byte lists with one recursive split lemma (no `Finset`), and checking only `o..o+w` preserves exact definedness equivalence with `bytesAt`.
4. **Keep `Piece` for live writable memory and `Sym.tab` as a measured exception (3/4; one fresh review suggested immutable `Piece`s, which Delta Sonnet 5.5 noted would require nonlinear `div`/`mod` via `partOf` on bare unknowns).** Unify the snapshot read caches with one shared deduplication rule (`plainEq` + generalized `samebyte`).
5. **Carry width on `SVal.put` and audit `Known.load` provenance before merging it (3/4).** Keep current memory distinct from entry snapshots; do not silently byte-expand mismatched mutable reads.
6. **Gate on `__ode2_rd_*` deletion, frozen benchmark kernels, separate verifier/reader/prover line accounting, and per-case M6 timings (4/4).** Measure Part A, Part B, and Part C cleanly against the pinned `89c7624b` baseline before any merge to `main`.
