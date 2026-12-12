# proof-core: a small verifier with a machine-checked soundness theorem

[DESIGN.md](../DESIGN.md) section 7 asks that the verifier's verdict (its answer: accept or reject) rely on
a small core only, and that an auditor be given reasons he can check for relying on that core. This folder
is the first version of such a core. It contains:

- a **verifier**, written in Lean 4. It takes a compiled function, a contract and a proof, and either
  accepts or rejects;
- a **soundness theorem**, checked by Lean: if the verifier accepts, the function satisfies its contract.
  The theorem holds for every possible proof input, so a wrong or malicious proof cannot make the verifier
  accept a wrong function.

Today it handles both x86-64 and AArch64. It verifies five of the twelve small shipped functions, a
function that calls one of them, and **all fourteen of the fourteen functions of the single-threaded
x86-64 BLAKE3 hash** (3,761 of the 3,761 instructions in `kcheck/b3hashr.o`, or 100%) in a single
`odeverify` run (~26 s, 457 kB combined proof file; see `test_hashr.py`): the two one-block
compression kernels (AVX-512 and SSE4.1); `b3l_node_out`; the 16-way kernel `p16`; the 32-way kernel
through both entries (`p32` and `k32`); `b3l_pad`; `b3l_chunk_node`; the AVX-512 tree-folding functions
`b3l_wide32` and `b3l_wide128`; and the four recursive tree functions (`b3l_take`, `b3l_part32`,
`b3l_subtree`, and the top-level entry `b3l_hashr`), with direct self-recursion, logarithmic stack
bounds (`bits(...)`), and read-only value arrays (`cvs`) proved sound under the exact same top-level
soundness theorems. On **AArch64**, it verifies the **complete single-threaded AArch64 BLAKE3 hash**
(all seven functions, 1,832 instructions = 7,328 bytes, including the 4-way NEON 4-KiB subtree kernel
`b3l_wide4_arm64`, verified together in one `odeverify` run using the 79 kB kept proof
`proofs/b3hashr_arm64.proof`; see `test_hashr_arm64.py`):
`blake3_servil_compress_in_place_arm64`, `b3l_pad_arm64`, `b3l_node_out_arm64`, `b3l_chunk_node_arm64`,
`b3l_subtree_arm64`, and `b3l_hashr_arm64` (with `trace depends on len` only).

Lean is how this version is implemented. Nobody needs Lean in order to use Ode: the proof that an author
ships is a plain text file, and a verifier for it can be written in any language.

## Try it

    cd proof-core
    lake build                           # builds the verifier and checks the theorems (Lean 4.34.1)
    python3 lean_verify.py ../kcheck/programs/common/common.spec proofs/ode_common.proof \
            ../kcheck/programs/common/odecommon.o:ode_common
    python3 lean_verify.py examples/equal/equal.spec proofs/ode_equal.proof \
            ../kcheck/programs/common/odecommon.o:ode_common examples/equal/odeequal.o:ode_equal
    python3 lean_verify.py ../kcheck/programs/adler32/adler32.spec proofs/ode_adler32.proof \
            ../kcheck/programs/adler32/odeadler32.o:ode_adler32
    python3 lean_verify.py ../kcheck/programs/adler32/adler32.spec proofs/ode_adler32_blocks.proof \
            ../kcheck/programs/adler32/odeadler32.o:ode_adler32_blocks
    python3 lean_verify.py ../kcheck/programs/adler32/adler32.spec proofs/ode_adler32_blocks4.proof \
            ../kcheck/programs/adler32/odeadler32.o:ode_adler32_blocks4
    python3 lean_verify.py ../kcheck/programs/varint/varint.spec proofs/ode_varint.proof \
            ../kcheck/programs/varint/odevarint.o:ode_varint
    python3 lean_verify.py examples/low/low.spec proofs/ode_low.proof examples/low/odelow.o:ode_low
    python3 lean_verify.py examples/table/table.spec proofs/ode_third.proof examples/table/odethird.o:ode_third
    cat ../kcheck/blake3.spec examples/kernel/kernel.contract > /tmp/kernel.spec
    python3 lean_verify.py /tmp/kernel.spec proofs/blake3_servil_compress_in_place_avx512.proof \
            ../kcheck/b3hashr.o:blake3_servil_compress_in_place_avx512
    cat ../kcheck/blake3.spec examples/kernel/kernel_sse41.contract > /tmp/kernel_sse41.spec
    python3 lean_verify.py /tmp/kernel_sse41.spec proofs/blake3_servil_compress_in_place_sse41.proof \
            ../kcheck/b3hashr.o:blake3_servil_compress_in_place_sse41
    cat ../kcheck/blake3.spec examples/kernel/kernel.contract examples/kernel/kernel_sse41.contract \
            examples/kernel/node_out.contract > /tmp/node_out.spec
    cat proofs/blake3_servil_compress_in_place_avx512.proof proofs/blake3_servil_compress_in_place_sse41.proof \
            proofs/b3l_node_out.proof > /tmp/node_out.proof
    python3 lean_verify.py /tmp/node_out.spec /tmp/node_out.proof \
            ../kcheck/b3hashr.o:blake3_servil_compress_in_place_avx512 \
            ../kcheck/b3hashr.o:blake3_servil_compress_in_place_sse41 \
            ../kcheck/b3hashr.o:b3l_node_out
    cat ../kcheck/blake3.spec examples/kernel/p16.contract > /tmp/p16.spec
    python3 lean_verify.py /tmp/p16.spec proofs/blake3_servil_avx512_p16.proof \
            ../kcheck/b3hashr.o:blake3_servil_avx512_p16

Each command prints the contracts and then the word `shown`, which is how the verifier says "accepted".
The arguments are a specification file, a proof file, and one or more `OBJECT-FILE:FUNCTION` pairs.

The functions it verifies today:

| function | what it does | size | proof | time to verify |
|---|---|---|---|---|
| `ode_common` | length of the common prefix of two buffers | 45 instructions, 1 loop | 55 lines, 646 bytes | 3.5 ms |
| `ode_equal` | whether two buffers are equal, by calling `ode_common` | 10 instructions | 9 more lines | 3.5 ms for both |
| `ode_adler32` | the Adler-32 checksum, reducing modulo 65521 at every byte | 55 instructions, 1 loop | 260 lines, 3 kB | 4 ms |
| `ode_adler32_blocks` | Adler-32, reducing once per block of up to 5552 bytes, by shifts and masks | 116 instructions, 2 nested loops | 1,154 lines, 15 kB | 14 ms |
| `ode_adler32_blocks4` | the same, four bytes per iteration; this is the fast one (87% of the speed of the usual C) | 164 instructions, 3 loops | 1,815 lines, 23 kB | 22 ms |
| `ode_varint` | encodes a number as a varint into a 10-byte buffer supplied by the caller; returns the length | 35 instructions, 1 loop of at most 10 iterations | 79 lines, 453 bytes | 5 ms |
| `ode_third` | returns the third number of a table of constants that lies in its object file's read-only data | 3 instructions | 1 line, 14 bytes | 3 ms |
| `ode_sum` | adds a number of a table in its own object file to what `ode_third`, a function of another object file, returns | 7 instructions | 1 line, 12 bytes | 3 ms for both |
| `ode_second_block` | compresses the second 64 bytes of a message into a chaining value, by calling the SSE4.1 kernel with the address of those bytes | 8 instructions | 5 lines, 57 bytes | 6 ms with the kernel |
| `ode_absorb` | compresses two blocks into a chaining value kept in the second half of a 64-byte record, by calling the SSE4.1 kernel twice with the address of that half | 21 instructions | 1 line, 15 bytes | 6 ms with the kernel |
| `ode_tail` | pads the bytes of a message from byte 16 on into the 64-byte block of a record, by calling the hash's `b3l_pad` | 7 instructions | 5 lines, 49 bytes | 4 ms with `b3l_pad` |
| `ode_keyed` | copies a 32-byte key out of a 40-byte record, reads the flags that lie beside the key, and compresses one block from them, by calling the SSE4.1 kernel | 11 instructions | 1 line, 14 bytes | 6 ms with the kernel |
| `ode_left_block` | compresses the last block of the left part of a message of 2049 to 4096 bytes, by calling the SSE4.1 kernel; the contract says where the block lies by the specification's `left_chunks` | 8 instructions | 5 lines, 55 bytes | 6 ms with the kernel |
| `ode_split_block` | the same for a message of 1025 to 4096 bytes: it finds the size of the left part from a quotient, `(len - 1) / 1024`, which it compares with 2 | 14 instructions | 33 lines, 351 bytes | 6 ms with the kernel |
| `ode_left_last` | the same for a message of 1025 bytes or more: it finds the size of the left part with the loop of the hash's `b3l_take`, in which `k` takes the value of its double while the double is below the number of chunks | 21 instructions, 1 loop of at most 53 iterations | 2,568 lines, 30.6 kB | 0.02 s with the kernel |
| `ode_far`, `ode_near`, `ode_less` | add 2^63 to a number below 2^63; subtract 2^63 from a number of 2^63 or more; subtract 8 by adding 2^64 - 8 | 4, 5 and 3 instructions | 1 line each | 3 ms each |
| `ode_empty` | the root node of the empty message: makes a block of 64 zero bytes in its own stack frame and gives the SSE4.1 kernel its address | 17 instructions | 1 line, 14 bytes | 6 ms with the kernel |
| `ode_parent` | a parent node of two blocks: its 64-byte block is in its stack frame; the SSE4.1 kernel writes each half of it, then reads the whole | 39 instructions | 1 line, 15 bytes | 6 ms with the kernel |
| `ode_turns` | the same parent node, made in a loop of two iterations whose counter is kept in the stack frame and read again after each call of the kernel | 46 instructions, 1 loop of 2 iterations | 1 line, 14 bytes | 6 ms with the kernel |
| `ode_high` | compresses one block from a key with the record's flags and PARENT, handing the SSE4.1 kernel those flags packed into a larger number (`flags \| (2^34 \| 4)`) | 15 instructions | 1 line, 13 bytes | 6 ms with the kernel |
| `ode_quad` | the parent of two parent nodes, by two calls of the 16-way kernel: the table of sixteen addresses and the 512 bytes each call writes are in its stack frame, and the second call's lanes read what the first call wrote | 85 instructions | 1 line, 13 bytes | 0.13 s with the kernel |
| `ode_rounds` | a loop of three iterations counted in the lowest byte of `rax`, while the other bytes of `rax` hold a byte of a hidden buffer | 7 instructions, 1 loop of 3 iterations | 1 line, 15 bytes | 3 ms |
| `ode_quad32` | the parent of two parent nodes as `ode_quad` makes it, by two calls of the 32-way kernel, which reads a table of constants in its object file | 133 instructions | 1 line, 15 bytes | 0.61 s with the kernel |
| `blake3_servil_compress_in_place_avx512` | BLAKE3's compression function on one 64-byte block: the hash's one-block kernel, written with AVX-512 instructions on 128-bit registers | 76 instructions, 1 loop of 7 iterations | 9 lines, 131 bytes | 5 ms |
| `blake3_servil_compress_in_place_sse41` | the same compression function for processors that have SSE4.1 and no more. It rotates a word by two shifts and an OR, or by a byte shuffle | 94 instructions, 1 loop of 7 iterations | 10 lines, 137 bytes | 5 ms |
| `b3l_node_out` | reads a 120-byte node record from memory, packs its flags, and calls the AVX-512 or SSE4.1 kernel | 18 instructions | 4 lines, 38 bytes | 7 ms with both kernels |
| `blake3_servil_avx512_p16` | the hash's 16-way kernel: sixteen chunks at once, each of `n` blocks read through a table of sixteen addresses, with AVX-512 instructions on 512-bit registers | 460 instructions, a loop over the blocks around a loop of 7 rounds | 205 lines, 2.4 kB | 0.11 s |
| `blake3_servil_avx512_p32` | the hash's 32-way kernel, entered where every chunk gets the same counter: thirty-two chunks at once, each of `n` blocks read through a table of thirty-two addresses | 699 instructions, a loop over the blocks around a loop of 7 rounds | 332 lines, 4.2 kB | 0.58 s |
| `blake3_servil_avx512_k32` | the same kernel entered where chunk `i` gets the counter `t + i`: the entry the hash calls. Six more instructions make the thirty-two counters, with compares into mask registers | 702 instructions, of which 699 are the function above | 332 lines, 4.3 kB | 0.56 s |
| `b3l_pad` | copies the `n` bytes of a chunk's last block into a 64-byte block and fills the rest with zeros; the input bytes are kept out of the trace | 39 instructions, 1 loop of 64 iterations | 38 lines, 451 bytes | 4 ms |
| `b3l_chunk_node` | for a chunk of at most 1024 bytes: compresses each 64-byte block but the last into the chaining value of a 120-byte record, by calling one of the one-block kernels; calls `b3l_pad` to write the last block into the record; stores the chunk's number, the last block's length and the flags there; the input bytes are kept out of the trace | 81 instructions, 1 loop of at most 15 iterations | 663 lines, 5.4 kB | 0.16 s with the three functions it calls |
| `b3l_wide32` | shipped AVX-512 32-chunk (32 KiB) subtree folding function: calls `k32` once and `p16` five times | 259 instructions | 1 line, 15 bytes | 0.8 s with its kernels |
| `b3l_wide128` | shipped AVX-512 128-chunk (128 KiB) subtree folding function: calls `k32` four times and `p16` seven times | 670 instructions | 1 line, 16 bytes | 2.6 s with its kernels |
| `b3l_take` | recursive tree folding over a read-only chaining-value array `cvs` (`decreases len`, logarithmic stack `bits((len - 1) / 1024)`) | 133 instructions, 1 loop, 2 recursive self-calls | 4,701 lines, 54.3 kB | in the 26.1 s full-hash run |
| `b3l_part32` | folds up to 32 KiB of chunks by calling `k32`, `p16`, `b3l_chunk_node`, and `b3l_take` | 76 instructions | 5,713 lines, 55.5 kB | in the 26.1 s full-hash run |
| `b3l_subtree` | recursive BLAKE3 subtree over arbitrary message lengths (`decreases len`, logarithmic stack `bits((len - 1) / 1024)`) | 189 instructions, 1 loop, 2 recursive self-calls | 13,811 lines, 152.6 kB | in the 26.1 s full-hash run |
| `b3l_hashr` | top-level single-threaded BLAKE3 hash function (`bytes_of(hash_words(words(key), flags, input))`, stack `18688 + 384 * bits(len / 1024)`, also verified with `trace depends on len, plat` omitting `flags`) | 265 instructions, 1 loop | 16,491 lines, 177.4 kB | 26.1 s for all 14 functions together (457 kB total) |
| `b3l_pad_arm64` | AArch64 chunk-tail padding function verified against `kcheck/blake3.spec`'s `padded(src)`; input bytes kept out of the trace | 15 instructions (60 B), 1 loop of 64 iterations | 459 bytes | 0.14 s |
| `blake3_servil_compress_in_place_arm64` | AArch64 NEON 7-round one-block BLAKE3 compression kernel (zero stack, zero read-only data, constant-time), verified against `compress` | 116 instructions (464 B), 1 loop of 7 iterations | 10 lines, 137 bytes | 0.17 s |
| `b3l_node_out_arm64`, `b3l_chunk_node_arm64`, `b3l_wide4_arm64`, `b3l_subtree_arm64`, `b3l_hashr_arm64` | complete single-threaded AArch64 BLAKE3 hash (`examples/arm64/hash_arm64.ode` + 4-way NEON 4-KiB subtree kernel `examples/arm64/wide4_arm64.ode`; `trace depends on len` only; stack `1120 + 272 * bits(len / 1024)`), verified together with `compress_arm64` and `pad_arm64` (`test_hashr_arm64.py`) | 1,701 instructions (1,832 total across all 7 functions = 7,328 B) | 79.2 kB (`proofs/b3hashr_arm64.proof`, all 7 functions) | 3.3 s for all 7 functions together |

`ode_equal`, `ode_low`, `ode_eighth`, the four functions of `examples/table/` (`ode_third` is one of
them), the two functions of `examples/sum/`, `ode_second_block`, `ode_absorb`, `ode_tail`, `ode_keyed`, `ode_left_block`, `ode_split_block`, `ode_left_last`, the three functions of `examples/far/`, `ode_empty`, `ode_parent`, `ode_turns`, `ode_high`, `ode_quad`, `ode_rounds` and `ode_quad32` are small examples written for this folder. Five are shipped functions from `kcheck/programs/`. Fourteen (`blake3_servil_compress_in_place_avx512`, `blake3_servil_compress_in_place_sse41`, `b3l_node_out`, `blake3_servil_avx512_p16`, `blake3_servil_avx512_p32`, `blake3_servil_avx512_k32`, `b3l_pad`, `b3l_chunk_node`, `b3l_wide32`, `b3l_wide128`, `b3l_take`, `b3l_part32`, `b3l_subtree`, `b3l_hashr`) are all fourteen functions in the shipped
BLAKE3 object file `kcheck/b3hashr.o` (3,761 of its 3,761 instructions = 100%), verified together in one `odeverify` run (`test_hashr.py`), and the last six are all six functions of the complete single-threaded AArch64 BLAKE3 hash verified together in one `odeverify` run against the same specification (`test_hashr_arm64.py`). Each one-block kernel's contract says that the eight 32-bit words
at `h` end up holding `compress(h, m, t, length, flags)`, as `kcheck/blake3.spec` defines it.
`b3l_node_out`'s contract says that `out` ends up holding `bytes_of(node_value(nd, root))`. The 16-way
kernel's contract says, for every `n` from 1 up, that the sixteen chaining values at `out` are
`chunk(key, t, flags, start, end, length, n, inputs[i])` for the sixteen lanes `i`.

## The soundness theorem

    theorem verify_all_sound (world : List Program) (pieces : List Piece) (defs : List Def) (fns : List Fn) :
        Linked world fns → verdictAll pieces defs fns = none →
        ∀ f ∈ fns, ∃ p, findProgram world f.name = some p ∧ Meets world pieces f.contract defs p

In words: suppose the verifier accepts a list of functions (`verdictAll pieces defs fns = none`; `none`
means "no objection"). Then every function in the list satisfies its contract (`Meets`), wherever the
program is loaded.

- `fns` is the input: for each function its name, its instructions, its contract, and the author's proof.
- `pieces` is input too: the constants of the object files. For each object file in which a function takes
  the address of a constant, it holds the bytes of the file's read-only data and their alignment.
- `defs` are the definitions from the specification file, which contracts refer to.
- The proofs inside `fns` are not constrained in any way. The theorem holds whatever they contain.
- `Linked world fns` is the one assumption. It is explained below.

### What "satisfies its contract" means

`Meets` is defined in Contract.lean, in terms of the machine model in Machine.lean. Start the function in
any machine state in which the program is loaded and which satisfies the caller's obligations (both are
listed below). Then:

- **Control flow.** The machine executes only instructions of this function and of the functions it calls.
- **Memory safety.** The function reads only the buffers declared for reading, its own stack frame, and
  its return address. It writes only its own stack frame and the buffers declared for writing. A buffer
  declared as output-only cannot be read. The `stack` line gives the size of the stack frame in bytes.
  Every function may also read the constants of the program: the read-only data of its object files.
  Functions it calls obey the same limits.
- **Termination.** After finitely many instructions it returns to the return address its caller pushed.
- **Result.** At that point: the stack pointer is just above the return address; the callee-saved
  registers (rbx, rbp, r12 to r15) have their original values; memory outside the stack frame and the
  output buffers is unchanged; `rax` holds the value that the contract's `returns` line specifies; and
  every `ensures` line holds. An `ensures` line has the form `BUFFER[lo .. hi] = LIST` and says that those
  bytes of an output buffer equal a list defined by the specification.
- **Secrets (constant time).** The machine model keeps a mark on each general register, each flag and each
  byte of memory. The mark means "this may depend on a secret". The model moves marks as it moves values:
  a result is marked if any of its inputs is. A vector register always counts as marked. A general register
  has a second mark, for its lowest byte, which the model looks at only where the register is marked: after
  `mov al, 7` into a register that holds a secret, the register is still marked and its lowest byte is not,
  so a count kept there may decide a jump. The marks change
  no value. The model *stops* where something marked would become observable: where it is part of an
  address, where it decides a conditional jump, and where it is the address a `ret` returns to. `Meets`
  says that the function never stops in this way. At the return the stack pointer is not marked, nor is
  `rax` where the contract returns a number, and memory outside the stack frame and the output buffers has
  the marks it had. Of the other registers that are not callee-saved nothing is said: they may be marked,
  and a caller may rely on nothing about them. The next section says what follows from this.

**The program is loaded** (`Loaded` in Contract.lean). An object file can hold constants beside its code,
in its read-only data. For each such file the machine state holds the address at which that data lies
(`State.data`). The program is loaded when, for each file, the file's bytes are in memory at that address,
the address is a multiple of the file's alignment, the data ends below 2^64, and none of its bytes is
marked. The addresses themselves are arbitrary, so the theorem holds wherever a linker and a loader put
each file. No contract mentions constants. On a real machine the linker and the loader make this true, not
the calling code. That they do is not proved here; it is listed below with the link step.

The caller's obligations (`Contract.pre`, `Contract.clear`):

- every register holds a 64-bit value;
- `stack` bytes below the stack pointer are available;
- every input buffer is mapped memory and does not overlap the stack frame or the return address (that
  it holds bytes is no obligation: in the formal model a memory cell is a byte by its type);
- every output buffer is mapped memory and does not overlap the stack frame, the return address, any input
  buffer, or any other output buffer;
- a contract can also name a fixed-size read-only buffer, and a fixed-size buffer that is both read and
  written. They have the same obligations, and the read-and-written one counts as an output buffer;
- where the contract bounds a number argument (`length: word`), the number is below the bound;
- the function's code is in memory;
- nothing that the function may write is part of the program itself (`Contract.clear`): the stack frame,
  the return address and every output buffer lie apart from the read-only data of every object file and
  from the code of every function. (An input buffer may lie in read-only data: both are only read.) In the
  formal model a store cannot change code, because code is not kept in memory there. On a real processor
  it can, so the obligation says what the model would otherwise take to be so without saying it;
- about marks (`Contract.quietAt`): the stack pointer is not marked; the register of an argument is not
  marked, unless the argument is a number that the contract lists as `hidden`; the return address is not
  marked; and no byte of an input buffer is marked, except in the buffers that the contract lists as
  `hidden`. Every other general register may be marked: it holds whatever the caller left there. A
  read-only buffer or a number argument is `hidden` when the contract's `trace depends on` line does not
  name it. A register that holds a buffer's address is never hidden: the function reads or writes there,
  so the address shows.

### Constant time: what an observer can see

    theorem verify_all_trace (world : List Program) (defs : List Def) (fns : List Fn) :
        Linked world fns → verdictAll defs fns = none →
        ∀ f ∈ fns, ∃ p, findProgram world f.name = some p ∧
          ∀ a b, f.contract.pre p a → f.contract.quietAt a → f.contract.pre p b → f.contract.quietAt b →
            Alike a b →
            ∀ a' b', EndsP world p a.plain a' → EndsP world p b.plain b' → a'.trace = b'.trace

In words: suppose the verifier accepts a list of functions. Take one of them, and two machine states `a`
and `b` at its entry. Run the function from each to its return. Then the two runs have the same trace.
The conditions are these.

- Both states satisfy the caller's obligations listed above, including the ones about marks. The marks
  say which registers and bytes are secret, and the obligations limit them. The stack pointer, the
  register of every argument that the contract does not list as `hidden`, the return address, the file's
  data and every input buffer that the contract does not list as `hidden` must not be marked. Anything
  else may be: the hidden buffers, the registers of the hidden numbers, every general register that holds
  no argument, the flags, and memory that is not an input.
- `Alike a b`: the two states have the same marks, are at the same instruction, and agree on every
  register, flag and memory byte that is not marked, and on the lowest byte of every register whose lowest
  byte is not marked. They may differ in everything that is marked.
- The *trace* of a run is the list of what the model takes to be observable: the address of each
  instruction executed, and each memory address read or written, with its size.
- The runs are runs of the *plain machine* (`EndsP`, in Plain.lean). The plain machine has no marks and
  forbids nothing: `a.plain` is the state `a` with its marks erased, and every memory access succeeds. So
  the marks appear in this theorem only as a way to say which inputs are secret. The machine that runs
  the function does not have them.

So the theorem says: what an observer of this kind sees does not depend on the secrets.

It is put together from three results, each checked by Lean.

- `ends_trace` (Trace.lean) is about the machine with marks alone, with no verifier and no contract in
  it. That machine moves the marks as it moves values, and it *stops* where something marked would become
  observable. The theorem: two runs of that machine from states that are `Alike`, each reaching the
  function's return, have the same trace.
- The soundness theorem above says that an accepted function never stops that machine.
- `runs_endsP` (Plain.lean) connects the two machines. Where the machine with marks runs a function to
  its return without stopping, every run of the plain machine from the same state is that same run with
  the marks left out. Two lemmas carry it: the marks change no value (`execQ_exec`, `exec_plain`), and
  an instruction that succeeds while only some memory may be touched does the same when all memory may
  be touched (`exec_all`).

Two more consequences are stated on their own. `runs_plain` and `runs_free` say that a run of the machine
with marks, to states of which a property `Q` holds, is a run of the plain machine to those states without
their marks: first with the same memory limits, then with none. So what the soundness theorem says a
function computes, it computes on a machine without marks and without limits.

A called function runs under the same rule. Across a call, the callee-saved registers get back the marks
they had before the call. That is justified because the called function must return them holding the
values they held. Every other general register counts as marked after the call, except the stack pointer,
and `rax` where the called function's contract returns a number: the contract says nothing about the rest.

What this does **not** cover:

- **Only this level of observation.** How long an instruction takes for given operands is outside the
  model. So are speculative execution, caches shared with other programs, power and frequency. Each needs
  assumptions of its own.
- **Things the verifier refuses although they are true.** The number a function returns must not be
  marked. So a function that only computes a number from a number, such as `ode_far`, has to name that
  number in `trace depends on`, although its trace depends on nothing (`test_far.py` keeps this as a
  limit). Whether a contract should promise that of the number it returns is not decided. A value read
  back from the stack frame counts as marked unless the verifier knows its cell holds nothing marked. It
  knows that of
  eight bytes of the frame after a store there of a value that is not marked, until those bytes are
  stored to again, any other store to memory that is not such a store to the frame is made, the path
  comes to a loop invariant, or a function is called while the cell is below the stack pointer. So a
  function that keeps a public count in its frame across a call and then branches on it is verified
  (`test_call.py` has such a caller, and three that keep something secret there and are refused); a
  function that keeps it there across a store to an output buffer or around a loop is still refused.
- **What a function leaves behind.** A function may rely only on what a contract says about a register:
  its own contract at its entry, and the called function's contract after a call. So a called function
  may leave a secret in a register that is not callee-saved, and in the part of the stack it used, and its
  caller cannot let that show. When verified code returns to code that is not verified, nothing here
  says what is left in those registers and in that part of the stack. A contract clause for such an
  entry point is not designed.

### The one assumption: `Linked`

`world` stands for the set of functions that exist when the code runs. `Linked world fns` says that each
function name in the input refers, at run time, to a function with exactly the instructions given in the
input, present in memory. In the model, a call instruction goes to the function with the called name. That
the real linker arranges this is not proved here. (It is not proved in `kcheck/` either;
[VERIFY.md](../kcheck/VERIFY.md) says so.) The same holds of "the program is loaded", above: that each
object file's constants are in memory where that file's instructions take them to be is the linker's and
the loader's part.

### Axioms

Lean reports which axioms a theorem depends on. For these theorems it reports `propext`,
`Classical.choice` and `Quot.sound`, which are the three standard axioms of Lean itself.
`test_sound.py` checks this, checks that the theorem statements are the ones printed above, and checks
that no proof is left unfinished.

## How the verifier works

The verifier executes the function symbolically. It keeps, for every register and stack slot, a symbolic
expression over unknowns, plus a set of linear inequalities known to hold between those unknowns. It
follows every path through the code. What an instruction does is not built into the verifier: it is looked
up in the instruction table `../core/x86.tab`.

The proof file supplies only what the verifier would otherwise have to search for: loop invariants, and
proofs of arithmetic facts. Everything in the proof file is checked. Nothing in it is believed.

**Arithmetic.** When the verifier needs a fact such as "this index is inside the buffer", the proof gives a
short derivation: add up some of the known inequalities, with integer multipliers, and reach a
contradiction with the negation of the fact. The verifier just does the additions.

**Loops.** A loop is handled by a loop invariant that the proof supplies, attached to an instruction inside
the loop. The proof file calls such a point a `place`. An invariant states which registers still hold
their earlier values, some facts, and a termination measure (a quantity that is never negative and
decreases on every iteration). The first time a path reaches the invariant's instruction, the verifier
checks that the invariant holds, and then continues from a generalized state in which only the invariant
is known. Each path that comes back around the loop must re-establish the invariant with a smaller
measure. Soundness for loops is proved by induction on the measure. A function may have several
invariants, and loops may be nested.

An invariant can also say what the loop has written so far to an output buffer. The line names the buffer,
a position `lo` in it, and an application of a definition whose text is a list built element by element
(`[e for k in 0..hi]`). It says: every position `j` of the buffer from `lo` up to `hi` holds element `j`
of that list. On reaching the invariant the verifier checks the positions that are new since the last
time (at most 64 of them): each must be a byte it knows was stored, equal to the element's expression
evaluated at that position. A later single-byte store to the buffer must go below `lo`. At the return, an
`ensures` clause that names the same application of the definition is accepted if `lo` is 0. The verifier
never builds the whole list.

An invariant can also list registers that may be marked (may depend on a secret) when a path comes back
to it, although they were not marked the first time. Without such a line every register that was not
marked on first arrival must still be so on every later arrival.

An invariant can also say what vector registers hold. Such a line names some 512-bit registers and a
definition of the specification, with the things the definition is applied to written in terms of a lane
number. It says: in each of the sixteen lanes, the words of those registers are the list of words that the
definition gives. The first time a path reaches the invariant, and each time a path comes back to it, the
verifier evaluates the definition on its terms for 32-bit words and compares the result with the terms
the registers hold. In the generalized state each of those words is a fresh unknown, and the verifier
records that the definition, applied to those things, gives exactly those words. When the specification
is evaluated later and reaches the same application, the recorded words are used. Two applications count
as the same when their arguments are the same terms, or are numbers that the known inequalities show
directly to be equal.

**Shifts to the left.** A 64-bit shift to the left can push bits out of the register. Where the known
inequalities show directly that the shifted number is small enough, the verifier takes the result to be
the number times 2^k. Where they do not, the proof says which case holds. `t exact` is followed by an
arithmetic proof that the number is small enough. `t wrap` tells the verifier to keep only the part of the
number that survives the shift: its remainder modulo 2^(64-k), times 2^k. Both answers are sound. A wrong
`t exact` fails at its arithmetic proof.

**Calls.** A call is handled using only the contract of the called function. The called function must
appear earlier in the input and must already have been verified. So nothing is assumed about any function,
and recursion (direct or mutual) is impossible. At a call the verifier checks the caller's obligations
from the callee's contract: that the callee's stack frame and return address fit in what is left of the
caller's frame, and that each buffer passed lies in one of the caller's own buffers: the same buffer
whole, or a part of it. A part that the callee only reads must lie in one of the caller's read-only
buffers. A part that the callee writes must be whole 32-bit words of a buffer that the caller
may read and write. After the
call it keeps only what the callee's contract guarantees: the callee-saved registers, memory outside the
callee's frame, and the returned value in `rax`. All other registers and the flags become unknown.

Two theorems state the soundness of calls. `verify_sound` is about one function, assuming the functions it calls satisfy
their contracts. `verify_all_sound`, above, removes that assumption by going through the functions in
order.

**Constants in the object file.** A function can take the address of a constant in its object file's
read-only data, as `lea rdi, [rip + table]` does. The instruction table gives that instruction the value
`data(I)`: the address at which the file's data lies, plus the constant's offset `I` in the data. Each
instruction carries the number of the object file it is in, and `data(I)` is an address in that file's
data. The verifier keeps one unknown for the address of the data of the function's own file and accepts
`data(I)` when `I` is inside that data. A load of 1, 4 or 8 bytes whose address is the data's address plus
a known number, and whose bytes all lie inside the data, gives a known number: the one that the file's
bytes make there. The verifier reads those bytes from the input file. Such a load is not marked, because
the constants of a file are no secret. A store to the data is rejected.

A function that reads constants can be called like any other, from its own object file or from another.
Its contract says nothing about constants, and the caller has nothing to show about them at the call:
the program is loaded at the call because it was loaded when the caller was entered, and the caller can
have written none of it. What the called function may write lies inside what the caller may write, so it
lies apart from the program's constants and code as well. Where functions in the input read constants,
`lean_verify.py` prints, after its verdict, that the place of each file's data in memory is the linker's
and the loader's part, and that the verification relies on them for it.

**Output buffers.** A contract may give the function a buffer to write, for example `out: 10 bytes`, with
an `ensures` line about its contents. The verifier tracks single-byte stores into such a buffer. For each
store it checks that the address is inside the buffer and that the stored value is a byte, and it records
the offset and the value. It requires all recorded offsets of a buffer to be provably distinct, and rejects
a store whose offset it cannot distinguish from an earlier one. At the return it evaluates the list in each
`ensures` line from the specification, element by element, and checks that the recorded byte at each
offset equals the corresponding element.

**Vector registers and 32-bit words.** BLAKE3 computes with 32-bit words: additions that wrap around,
exclusive-ors, and rotations. Linear inequalities cannot describe those. So the verifier describes each of
the four low words of a vector register by a *term*, which is an expression tree. Its leaves are words
that the function loaded from its input buffers, and numbers taken from general-purpose registers. An
inner node is the sum of some terms, the exclusive-or of two terms, a term rotated right by n bits, or a
term shifted left or right by n bits.
Terms are stored in a table and referred to by their index, and equal terms get the same index. A sum is
stored as the sorted list of everything added, so `(a + m) + b` and `(a + b) + m` are the same term. The
two operands of an exclusive-or are stored in sorted order.

The instruction table says how each vector instruction moves or combines words, and the verifier applies
that to the terms. A 16-byte load from a buffer of words gives the four terms "word k of this buffer as it
was at entry". A 16-byte store into a buffer that the function may write records which term each of the
four words now holds. A vector register can also be filled from a 64-bit general-purpose register. The
verifier then needs the low and the high 32 bits of the value separately, and it checks that what it
takes for the low part is below 2^32. The AVX-512 kernel's proof file holds two small arithmetic proofs and
nothing else. They show that adding the length byte to the flags byte shifted left by 32 bits gives a
number between 0 and 2^64 - 1, so the addition does not wrap around.

The SSE4.1 kernel differs in three ways. Its proof has one more line, `t wrap`: the kernel shifts the
whole flags register left by 32 bits, and its contract says nothing about the upper 32 bits of that
register, so the shift discards them. Its contract says that the caller keeps the length below 2^32
(`length: word`), because the kernel adds the whole length register to the shifted flags. And it has no
rotate instruction. It rotates a word by shifting one copy left and another copy right and combining the
two with OR, or, for rotations by 8 and 16 bits, by a byte shuffle with a constant. The verifier
recognizes exactly these two ways. An OR of one term shifted left by k bits and the same term shifted
right by 32 - k bits is that term rotated right by 32 - k bits. A byte shuffle by one of the two
constants that the kernel uses is a rotation by 8 or by 16 bits. The verifier rejects any other OR of
vector registers and any other byte shuffle. It accepts a blend of 16-bit halves where both halves of
each 32-bit word come from the same register.

At the return, the verifier evaluates the specification's expression (for the kernel,
`compress(h, m, t, length, flags)`) on terms, where the Lean model evaluates it on numbers. It uses the
same table. Each word of the result must be the same term as the one stored at that position of the
output buffer. The verifier knows no algebra beyond the normal form described above. So a function is
accepted only if it computes each word by the same additions, exclusive-ors and rotations as the
specification. The order of the additions is free. Hand-written kernels are built that way.

Each kernel's loop runs seven times, counted down in a one-byte register. The verifier follows that
counter as a known number, so it executes the seven iterations one after the other. No loop invariant is
needed.

## Reliance sets: who relies on what, and for what

A *reliance set* belongs to one reader and one conclusion. It is everything that must work correctly for
that reader's conclusion to be right. The term is Mark S. Miller's; [DESIGN.md](../DESIGN.md) section 2
says more. The conclusion here is: "the verifier accepted this function, so the function meets its
contract on a real processor". Two readers can have different reliance sets for it, because there is more
than one way to become confident in the verifier's rules.

**In every reader's reliance set.** No reader can avoid these two.

| A reader relies on | for | How it can be checked |
|---|---|---|
| The formal model: Table.lean (reads `../core/x86.tab`), Machine.lean (the effects on registers, flags and memory, and the marks), and Contract.lean (the meaning of contracts and specifications). 1,058 lines of code. | what the soundness theorem says about the processor and the contract | Read it. The tests below compare parts of it with separate implementations. |
| The steps outside the theorem | what each entry of the second list below says | They are tested, not proved. |

**For the verifier's rules, the reader chooses.** The rules are Core.lean (2,947 lines of code) and the
arithmetic rule in Arithmetic.lean. All the clever parts are here or in the prover. The rules are relied on
for accepting only what the formal model implies.

| A reader who | relies on | and does not rely on |
|---|---|---|
| accepts Lean's kernel, the program that verifies Lean's proofs | Lean's kernel, for the soundness theorem above really being proved. An independent verifier of Lean proofs can check the proofs again. We have not yet run one on them. | his own reading of Core.lean. He need not read it. |
| does not accept it | his own reading of Core.lean and Arithmetic.lean | Lean |

Two more ways are planned and not built: a second verifier written independently, and a verifier written
in Ode that verifies itself ([DESIGN.md](../DESIGN.md) sections 7 and 12).

**In no reader's reliance set:** the prover, the compiler, the assembler and the author. Whatever they
produce is checked. They are in the *author's* reliance set, for another conclusion: "my function will be
accepted".

Tested but not proved:

- **The machine model against a second model.** `test_machine.py` compares Machine.lean with the Python
  model `../core/conc.py` on 90 instruction forms from random states. This includes the 512-bit forms
  used by the 16-way and the 32-way kernel, and the forms that use mask registers. `core/cross.py` compares the Python model with real processors.
- **The specification evaluator against a second evaluator.** `evalSpec` in Contract.lean is compared with
  `../kcheck/ode.py`: 2,700 evaluations of 18 definitions, 600 lists, 4,000 random expressions, 300
  sequence elements, and 2,040 evaluations of 17 further definitions that use the newer forms (words,
  records and so on). It is also run on BLAKE3 itself: evaluating `../kcheck/blake3.spec` in Lean
  reproduces the 105 official BLAKE3 test vectors (`test_spec.py`).
- **The arithmetic rule against a second implementation**, `../kcheck/varith.py`, on the 7,649 arithmetic
  proofs in the shipped files (`test_arith.py`).

Outside the theorem. Every reader relies on each of these today, for what its entry says:

- **Decoding bytes into instructions.** The theorem is about functions given as a list of instruction
  forms from the table. Turning the object file's bytes into that list is done by `statement.py` using
  `../kcheck/kdecode.py`. That code is Python. It also parses the ELF file and resolves the names of called
  functions. Where a function takes the address of a constant, it also takes the bytes of the read-only
  data from the object file, with their alignment, works out which offset in that data the instruction
  refers to, and says which object file the function is in.
- **Parsing the specification.** `statement.py` uses `../kcheck/ode.py` to parse the specification text,
  and writes the contracts and definitions in the line format that the Lean program reads. A sequence
  given by a first element and a step is written out as the recursive definition it stands for.
  What is tested here: for each of the eight functions of the hash that are verified, and for twelve
  of the examples, the formal model in Lean evaluates the `ensures` line that `statement.py` wrote, on
  random inputs, and the result is compared with `../kcheck/ode.py`'s evaluation of the contract's
  expression, with each argument read by its kind by hand (`test_meaning.py`, `test_node.py`,
  `test_chunk.py`, `test_part.py`, `test_record.py`, `test_tail.py`, `test_keyed.py`, `test_left.py`,
  `test_split.py`, `test_doubling.py`, `test_empty.py`, `test_parent.py`, `test_turns.py`, `test_high.py`, `test_quad.py`). That is a test on some inputs. It
  is no proof that `statement.py` is right.
- **Reader.lean and the compiled program.** Reader.lean parses the input and proof files. The theorem is
  about the Lean function `verdictAll`. For the compiled executable computing that function, a verdict
  relies on Lean's compiler and runtime library (which includes Lean's array and hash map: the table of
  terms is an array, and a hash map says where a term may be found).
- **Processor features.** The machine model has every instruction in the table. A real processor has only
  the instruction sets it supports. So `statement.py` looks at the kind of each instruction: AVX-512, AVX
  or SSE4.1, recognized by the encoding prefix as in `kcheck`. It refuses a function that contains a kind
  missing from the `needs` lines of its contract. That check is Python, outside the theorem.
- **That the instruction table matches real processors.** This rests on the comparison done by
  `cross.py`. That comparison cannot execute a `call` or a `ret` in isolation, so what those two
  instructions do is stated directly in Machine.lean.
- **Linking and loading** (the `Linked` assumption above, and "the program is loaded"). Each called name
  leads to the function of that name. Each object file's read-only data is in memory where that file's
  instructions take it to be, on the file's alignment. The model has one address for the data of each
  object file; which file an instruction is in comes from `statement.py`. For `../kcheck/b3hashr.o`, which
  holds code and constants in one section of 17,856 bytes, the data that `statement.py` gives is that
  whole section.

A proof file cannot change what is being proved. The input (what is to be proved) and the proof are two
separate files, and a line of an input kind inside a proof file is rejected. The only string in the input
that comes from the author is the name of a called function. The decoder rejects a name that is not a
single plain word, and `statement.py` rejects a line containing a line break.

## What is supported so far

**Instructions.** Instruction forms over the general-purpose registers, the zero and carry flags, and
memory operands of 1, 4 and 8 bytes; jumps; calls to functions in the same input. The verifier has rules
for: add, subtract, compare, shift left by a constant, shift right by a constant, AND with a mask of the
form 2^k - 1, taking the low 32 bits or low 8 bits of a register (`mov ecx, esi`, `movzx eax, dil`),
8-byte stores to a stack slot, 1-byte stores to an output buffer, 8-byte stores of a number into a
buffer of 32-bit words (as its two words), and setting or decrementing the low byte of a register
(`mov al, 7`, `dec al`).

Taking the low 32 bits or the low 8 bits of a number normally makes two new unknowns, a quotient and a
remainder. Where the facts show at once that the number is already below 2^32 (or below 256), the low
part is the number itself, and no unknown is made. Where a number that the facts bound is divided, the
verifier also records the bound that follows for the quotient. So a byte taken out of a register by a
shift and a mask is one unknown, whichever 32-bit moves lie between the shift and the mask.

Two rules deal with numbers that are not sums of multiples of unknowns. For each of them the verifier
introduces one unknown and remembers what it stands for, so that the code and the specification refer to
the same unknown:

- an 8-byte read at a constant offset of a read-only buffer of fixed size (a field of a record). The
  buffer cannot change while the function runs, so one unknown stands for one offset. It is below the
  bound that the record's layout gives for that field;
- the bitwise OR of two registers. The result is at least as large as each operand. Where both operands
  are known to be below 2^8, 2^16 or 2^32, so is the result.

It also has rules for the 128-bit vector instructions that the two one-block kernels use:

- 16-byte loads and stores, and loading a constant;
- filling a register from general-purpose registers;
- addition, exclusive-or and rotation of 32-bit words;
- the instructions that only move words around (shuffles, blends, unpacks);
- shifts of 32-bit words by a constant, and OR, in the one combination that makes a rotation;
- byte shuffles by the two constants that rotate each word by 8 or by 16 bits;
- blends of 16-bit halves in which both halves of each word come from the same register.

**Contracts.** Arguments that are numbers, read-only input buffers, and write-only output buffers of a
fixed size; `returns`; `stack`; and `ensures BUFFER[lo .. hi] = LIST`. Also buffers of 32-bit words of a
fixed size, either read-only (`m: block`) or read and written (`h: cv`), with `ensures h = EXPRESSION`
saying which words the buffer holds at the return. A number argument can carry a bound or a width:
`length: word` means that the caller keeps the number below 2^32, and `flags: low word` means that only
the low 32 bits of the register are the argument. A contract says nothing about constants. The input
file gives the read-only data of an object file once, for every file in which a function takes the address
of a place in that data; `statement.py` writes it, and no line of the specification is needed for it.

**Specifications.** Definitions that are a single expression built from numbers, names, arithmetic,
comparisons, remainder and quotient by a constant, `if`, a byte of a buffer, `len`, list literals, list
concatenation, and calls of other definitions (including recursive ones), plus sequences defined by a
first element and a step. When checking a fact, the proof tells the verifier where to unfold a definition;
unfolding nests up to eight deep. Subtraction is defined only when the result is not negative, as in the
specification language, and the verifier demands a proof of that wherever a subtraction occurs.

The quotient and remainder of a value by a given divisor are introduced once. A later shift or mask of the
same value in the code, or a later `/` or `%` of it in the specification, refers to the same unknowns. That
is what lets shift-and-mask code be matched against a specification written with `/` and `%`.

`statement.py` refuses any contract line it does not support, so that nothing is silently dropped. Today
it refuses `requires` (other than `requires no_overlap`), other forms of `ensures`, `writes` and `calls`.
A `needs` line (the processor feature a function requires, such as `needs avx512`) is carried through. It
has no meaning in the machine model, which has every instruction of the table. The verifier does check
that a caller's contract repeats every `needs` of the functions it calls. `statement.py` checks that a
function's own instructions are of kinds its `needs` lines name. A read-only buffer that the `trace depends on` line does not name becomes a `hidden` line: its bytes may be secret. This holds for a fixed-size buffer and for one whose length is an argument. A number argument that the line does not name becomes a `hidden` line too: its register may hold a secret. (A function that calls another may hand it a hidden buffer only if the called function's contract hides it too.) It refuses specifications that use a kind, a lemma, or a definition that can fail. A layout is read where an argument is a record of that layout.
A contract with an output buffer and another buffer must state `requires no_overlap` over all of them,
because the model demands that of the caller.

**Further than the verifier goes.** The Lean definition of the specification language (the evaluator
`evalSpec`) covers more than the verifier can reason about symbolically: `let`, 32-bit words and their
operations, counters, list comprehensions, slices, list update, records, "the least number such that",
"the greatest power of two such that", and conversion between bytes and words. That is everything
`../kcheck/blake3.spec` uses. This matters for facts about numbers: loop invariants, `returns`, and
`ensures` of bytes. There the verifier rejects a function whose verification would need to unfold one of
these forms. The message is "not here yet". For an `ensures` of a buffer of words, the verifier evaluates
these forms on terms, as described above. Its limits there: the ends of a slice must be numbers the
verifier holds, and a comparison must be one that the known inequalities decide: at once where one of
them says it, and otherwise by arithmetic that the proof file gives at that point.
For four kinds of 128-bit vector instruction the verifier has rules only for the uses
that the SSE4.1 kernel makes of them: byte shuffles, shifts, OR, and blends of 16-bit halves. The machine
model defines them in general.

**The constant-time promise of the kernels' contracts is proved.** The one-block kernels' real contracts
(`../kcheck/proofs/inner.spec`) have no `trace depends on` line: the execution trace must depend on
nothing that is passed, so not on the message block, the key or the chaining value, and not on the block
length, the counter or the flags. The wide kernels' contracts say `trace depends on n`: the trace depends
on the number of blocks and on nothing else. The contracts used here (the five kernel contracts in
`examples/kernel/`: the 32-way kernel has one for each of its entries) say the same, and the verifier
accepts each. `test_kernel.py` changes each one-block kernel so that it branches on a word of the message
block, on the length, on the counter or on the flags: each is refused, and each is accepted once the
contract names what the branch is on. `test_p16.py` and `test_p32.py` mark the table of block addresses
as secret too: refused, because the blocks are read at those addresses. They also leave out the `trace`
line, so that the number of blocks is hidden: refused at the loop's jump. The contract of `b3l_node_out`
says `trace depends on plat`: which kernel is called depends on `plat`, and the node record is hidden.

**A loop that fills a buffer: `b3l_pad`** (`test_pad.py`). The function copies the `n` bytes of a chunk's
last block into a 64-byte block, from the last position down, and writes zeros where the input has ended.
Its contract is the one in `../kcheck/proofs/inner.spec`, unchanged: `ensures block = padded(src)`, where
`padded` is `[if k < len(bytes) then bytes[k] else 0 for k in 0..64]`. The contract says
`trace depends on n`, so the input bytes are secret; the function branches on `n` and on its counter
only. The loop invariant (written at the loop in `../kcheck/hash.ode`, in `fn pad`) is four lines: the counter `i` is at most 64, the
block holds `padded(src)` from position `i` on, and `i` decreases. The prover adds that `rax` may be
marked on a later arrival (it holds the byte just copied). The proof is 451 bytes.

**Constants in the object file: `examples/table/`** (`test_table.py`). Four small functions take the
address of a table of eight 32-bit numbers in their object file and read from it: four bytes; eight
bytes; one byte, after moving the address on by four; and four bytes that then decide a jump. The
verifier accepts all four, and each proof is the one line that names the function. The tests change the
code in ten ways and the contracts in four, and the verifier refuses each. Among them: another number of
the table is read, a read ends past the end of the table, the table is stored to, the table holds another
number. The tests also change the input file itself. Without the function's `data` line, taking the
address is refused. With one byte of the file's data changed, the value returned is no longer the
contract's. With the data cut short, the read is outside it.

A call of a function that reads constants is `examples/sum/`, below.

This is the first step of a new way to describe memory, in which each run of memory that a function may
touch is a declared *piece* and no address exists without its piece ([DESIGN.md](../DESIGN.md), section
5). The file's data is the simplest piece: read-only, with known bytes. The stack frame is to
follow, and then the buffers of a contract.

### Known limitations

These are cases where the verifier rejects a correct function:

- The object file's read-only data can be read by loads of 1, 4 and 8 bytes, at an address that is the
  data's address plus a known number. A table indexed by a register whose value is not a known number
  (`[table + 4*i]`) is rejected. Vector loads from the data have no rule of this kind yet. The forms that
  the kernels use (a constant repeated in every lane, a 16-byte constant, a 64-byte constant added) are
  still decoded with the constant's value written into the instruction, as before. A function can take
  addresses only in the read-only data of its own object file (it may read any file's, through a function
  it calls). The address just past the end of the data cannot be taken.

- A buffer that a called function only reads can be a part of one of the caller's read-only buffers, or
  a part of the caller's stack frame (whole 8-byte cells, each of them known; so far only where the
  called function also writes one buffer of words). A
  buffer that it reads and writes can be a part of a buffer that the caller may read and write, in whole
  32-bit words; so can a buffer that it only writes. For a buffer of words the offset must be a known
  number. For a read-only buffer whose length is an argument the offset may be a linear expression that
  the known inequalities bound (the proof file gives the arithmetic where no one of them does). A
  callee that writes more than one buffer, or that also returns a number, is not called yet.
- The return value of a called function is known only as "the value of this call of this definition". It
  can be used where the caller's contract mentions the same definition with provably equal arguments.
- No rule yet for: AND with a constant that is not a mask, OR, shift by a register, a 4-byte load.
- Nothing may be written below the stack pointer.
- Output buffers of bytes: only single-byte stores (and, into a buffer kept as 32-bit words, 8-byte stores
  of a number at an offset that is a known multiple of four); the function cannot read back what it wrote; single
  bytes written before a loop invariant are forgotten at the invariant, unless the invariant says what the
  buffer holds from some position on (one such line per invariant, growing downward, compared with a
  definition that is a list built element by element from 0); a called function cannot write to the
  caller's output buffer. A store to the stack frame, a vector store, or a call makes the verifier forget
  what an invariant said about an output buffer.
- A loop invariant's `lane` and `cell` lines are evaluated on values the verifier has already computed. A
  number that such a line names, and that the code does not compute on every path to the invariant, must
  also be named by a fact of the invariant (the 32-way kernel's invariant has two such facts).
- `ensures` has one form for a buffer of bytes and one for a buffer of words, neither with a condition.
- Buffers of words: 16-byte loads and stores only, at constant offsets that are multiples of 4. A buffer
  that is read and written cannot be read after the first store to it. Bytes and words cannot both be
  stored to one buffer. Such a buffer cannot be passed to a called function.
- What is known about vector registers, and about words stored to a buffer, is forgotten at a loop
  invariant and at a call.
- Words are compared as terms. A function may compute the right words by other operations than the
  specification, for example `a + a` for `2 * a`. Such a function is rejected. Two exceptions are built
  in, because the SSE4.1 kernel needs them: a rotation done as two shifts and an OR, and a rotation done
  as a byte shuffle.
- A function whose contract bounds a number (`length: word`) cannot be called by another function yet.
- One contract that is true of the SSE4.1 kernel is rejected: the one with `flags: number` in place of
  `flags: low word`. The specification's `word(flags)` and the low 32 bits that the kernel takes from the
  flags register are the same value, but the verifier holds them as two different terms. A test records
  this (`test_kernel.py`).

The verifier can follow 512-bit register moves, broadcasts, adds, exclusive ORs, rotations and shuffles.
It must know all sixteen lanes before reading a wide register. A 128-bit write forgets the upper lanes
of its destination, and `vzeroupper` forgets the upper lanes of registers 0 through 15. The same load
and store rules cover both four and sixteen words. The 512-bit rules support unaligned instructions
at fixed offsets in a buffer. A load can add an index register if the resulting offset is still fixed.
A broadcast can read one word from a buffer and repeat it in every lane. A store forgets the old values
at exactly the words it replaces. These load rules reject a read from a buffer after a store to it.
An addition or an exclusive OR can take its second operand from memory (`vpaddd zmm, zmm, [mem]`). The
verifier reads the sixty-four bytes first, by the rules for a load, and then combines the lanes.

A test verifies a six-instruction function from its object file against a contract that adds sixteen
pairs of words. It refuses a version that reads both operands from the same vector.

The verifier can also follow an `and` that rounds the stack pointer down to a 64-byte boundary. When
the exact offset from the entry stack pointer is unknown, the proof must show that the new pointer
stays within the frame and that any saved words stay at or above it. The verifier records those facts
rather than asking for the same proof at each instruction. A test checks the same proof with and
without 80 intervening instructions that do not change the stack pointer.

The verifier can also write and reload 64-byte vectors in the aligned stack frame. It checks the
whole slot, its alignment, and that the store ends before any saved scalar word. It remembers every
vector stored, each with its slot's offset. A new vector store keeps the slots that it can see are 64
bytes or more away (their offsets differ from the new one's by a number alone) and forgets the others.
A scalar store, a call or exit from the aligned frame makes it forget all of them. It verifies copies
from object bytes that clear the registers between the stores and the reloads, with one slot and with
two side by side. Tests reject a reload from another slot (with two slots: each read back from the
other's, which is a false statement), a slot stored to twice and read as holding the first vector, a
store whose address lacks the required alignment, and a stack adjustment that would leave the slot
below the stack pointer.
A vector stored to such a slot can also be read by an unaligned 64-byte read at exactly the slot's
address. That address may be the sum of a register that points into the frame and a number that the
function read from a table of constants.

`test_p16_one.py` combines those rules on a 418-instruction fixture taken from `../wide/p16.ode`: P16's
prologue, stack realignment, key broadcasts, 64-instruction input transpose, seven compression rounds with
four aligned stack spills and reloads, feed-forward XORs, output transpose, stores, and epilogue, with 16
contiguous block loads in place of the pointer array and outer block loop. The verifier accepts its
408-byte proof against sixteen `compress` calls from `../kcheck/blake3.spec` at the exact 367-byte stack
bound, and rejects a 366-byte bound as well as changed rotations, shuffles, spill slots, and store offsets.

A contract can now give a function a table of addresses. The table is a run of a fixed number of bytes.
Each eight bytes of it are the address of `n` blocks of 64 bytes that the function may read, where `n` is
another argument. The formal model asks the caller to keep those blocks in memory, apart from the stack
frame and from every run the function writes. A contract can also say that a number is at least some
value. In the specification the table's name is the list of its lanes, and each lane is the list of its
blocks, sixteen words each.

The verifier follows a 64-byte load through an address that it read from such a table. The proof must show
that the load lies within that lane's blocks. The offset may be a number that is only known through the
facts, such as 64 times a loop's count. The sixteen words become new unknowns, and the verifier records
which block of which lane they are. When the specification asks for a block of a lane, the verifier finds
the words that the function read at that offset.

`test_p16_table.py` uses the same instructions as `test_p16_one.py` and also keeps P16's sixteen pairs of
a table read and a block load. The 437-instruction fixture is verified against a contract that gives
sixteen lanes of `n` blocks with `n` at least 1. The proof is 760 bytes. The verifier refuses the same
code when the lower bound is missing, when the contract names another block, when the run is not declared
as a table, when one lane reads another lane's address, when an address is taken from between two table
entries, and when the load starts before the lane's blocks.

**The 16-way kernel is verified for every number of blocks.** `test_p16.py` verifies the shipped bytes
of `blake3_servil_avx512_p16` (460 instructions in `../kcheck/b3hashr.o`). Its contract is
`examples/kernel/p16.contract`: the contract of `../kcheck/proofs/inner.spec`. It says
`trace depends on n`, so the trace depends on the number of blocks, and on no byte of the blocks or of the
key, nor on the counter or the four packed bytes. The addresses in the table `inputs` are read as
addresses, so the trace does depend on them: a table is never hidden.
`statement.py` now reads the three kinds of argument that this contract uses. `16 inputs` is the table of
addresses described above. `16 cvs` is a buffer of sixteen chaining values, with one `ensures` that speaks
of each of them. `statement.py` writes one line for each value: the 32 bytes of that value in the buffer
are the bytes of the words that the contract gives it. `bytes flags start end length` is one register whose four low bytes have names;
`statement.py` writes each name as that byte of the register's low 32 bits. A contract can also say
`requires n >= 1` or `requires n < 2` of a number.

The kernel loops over the blocks of a chunk. Its loop invariant is written in the source (`../wide/p16.ode`, as `place { ... }`) before
the last instruction of the loop body, where the block count has not been decremented yet. The compiler
works out how many bytes into the function that is, and the prover is given the invariant with that count
(`python3 ../lang/odec.py ../wide/p16.ode p16 --places` prints this):

    place +0x9a7 {
        name left = r13
        name off = r14
        fact left >= 1
        fact left <= n
        fact off == 64 * (n - left)
        lane i: zmm0 .. zmm7 = chunk(key, t, flags, start, end, length, n, inputs[i]) after n - left + 1
        decreases left
    }

`left` is the number of blocks still to do, counting the one just compressed. So `n - left + 1` blocks are
done. The `lane` line says that in each lane `i` the registers zmm0 to zmm7 hold the chunk's chaining
value after that many blocks. `chunk` is a sequence with a count in the specification; `after K` names
its value after `K` steps. `prove.py` writes that line for the verifier as a use of the definition
`chunk.h`, which is how `statement.py` writes the sequence. The prover also finds which registers the
loop leaves alone.

With that invariant the verifier accepts the contract as it stands, for every `n` from 1 up. The proof is
2,350 bytes and the verifier takes 0.12 s. It walks six paths: the first block with `n` equal to 1 and
with `n` greater; from the invariant to the return, twice; and once round the loop to a block that is
the last and to one that is not. Without the invariant the path goes round the loop without end, and a
test records that the prover gives up.

Two things in the verifier had to change besides the invariant itself. The blocks of a lane lie apart
from the eight bytes of the return address, so they end at least 64 bytes below 2^64; the verifier now
starts from that fact, which shows that `add r14, 64` does not wrap. And the blocks of a lane can be one
of the things a recorded application of a definition is applied to.

The tests change the contract in ten ways, the code in six and the invariant in fifteen, and the
verifier refuses each. Among the contracts: the first block's flags exchanged with the last block's, which
is false as soon as there are two blocks; one block fewer than the code compresses; another lane's blocks;
no lower bound on `n`. Among the instructions: the flags of the first block kept for every block; the
next block read two blocks on; the last block's flags or its length left out. Among the invariants: the
chaining value after one block fewer or one block more; two registers exchanged; nothing said of the
vector registers; no upper bound on `left`; a measure that does not decrease; a register kept that the
loop changes.

The same test file also narrows the contract by one line, `requires n < 2` or `requires n < 3`, and gives
no invariant. The verifier then follows each count of blocks as a path of its own. For one block a lane
the proof is 921 bytes and the verifier takes 35 ms. For one or two blocks the proof is 1,440 bytes and
the verifier takes 95 ms. Those tests refuse ten changed contracts and four changed instructions.

Two more rules were needed. A broadcast of a register's low 32 bits makes the word of the register's
number directly, so that the specification's `lo(t)` is the same term. And in the specification, numbers
that the verifier holds as sums of unknowns can now be added, subtracted, divided by a constant where the
state already holds that quotient, and compared. A comparison is decided only where the facts show at
once that the two numbers are equal, or that one is the greater.

One limit to know of: the verifier takes an OR of three numbers only in the grouping the code computes.
With one block a lane, a contract that exchanges the first block's flags with the last block's says the
same thing, since all three bytes go into one word. The verifier refuses that contract. It refuses a true
statement there; it does not accept a false one.

**The 32-way kernel.** `test_p32.py` verifies the shipped bytes of `blake3_servil_avx512_p32` (699
instructions in `../kcheck/b3hashr.o`) against the contract of `../kcheck/proofs/inner.spec` (here
`examples/kernel/p32.contract`). It does so twice: first with the contract narrowed by one line and no
loop invariant, then with the contract as it stands.

Narrowed by `requires n < 2`, for one block a lane, the proof is 1,270 bytes and the verifier takes 95 ms.
Narrowed by `requires n < 3`, for one or two blocks, the proof is 2,127 bytes and the verifier takes 0.29 s.

This kernel differs from the 16-way kernel in two ways that needed new rules. First, it looks up the order
of the message words for each round in a table in the object file (the rule for constants, above). Second,
it keeps the message words in sixty-four-byte slots of its stack frame and adds them straight from memory:
`vpaddd zmm0, zmm0, [rsi + rax]`, where `rsi` points into the frame and `rax` holds the number just read
from the table. The formal model had no meaning for an operation with a memory operand. So the model
changed as well as the verifier: Machine.lean now says that such an operand is the sixteen words at that
address, and `test_machine.py` compares that row with the Python model.

The tests change the contract in twelve ways, the code in eleven and the data in two, and the verifier
refuses each. Among them: the two halves of the lanes exchanged; lane `i` given the counter `t + i`, which
is what the kernel's other entry computes; another message word added; sixty-four bytes read across two
slots; the table's address moved by four bytes; one number of the table changed.

The contract as it stands, for every `n`, needs a loop invariant, as the 16-way kernel's does. It is written at the
loop in `../wide/k32.ode`, as `place "blake3_servil_avx512_p32" { ... }`: the function has two entries, and a
place says which entry's proof it is for. As the prover is given it:

    place +0xf44 {
        name left = r13
        name off = r14
        fact left >= 1
        fact left <= n
        fact off == 64 * (n - left)
        fact end <= 255
        fact length <= 255
        lane i: zmm0 .. zmm7 = chunk(key, t, flags, start, end, length, n, inputs[i]) after n - left + 1
        lane i: zmm8 .. zmm15 = chunk(key, t, flags, start, end, length, n, inputs[i + 16]) after n - left + 1
        cell [rsp + 2048]: word i = lo(t)
        cell [rsp + 2112]: word i = hi(t)
        cell [rsp + 2176]: word i = lo(t)
        cell [rsp + 2240]: word i = hi(t)
        decreases left
    }

Three things in it are new.

- There are two `lane` lines, one for each half of the thirty-two lanes.
- There are four `cell` lines. Before its loop the kernel stores the counter's low and high words in four
  sixty-four-byte slots of its stack frame, and it reads them back in every iteration. A `cell` line says
  what such a slot holds: word `i` of the sixty-four bytes at that distance above the stack pointer is the
  given word of the specification. On every arrival at the invariant the verifier checks the line against
  the vector it knows was stored there. In the iterations that follow it reads the slot as holding those
  words. Without the line it would know nothing about the slot: what it knows about stored vectors is
  forgotten at an invariant unless the invariant says it.
- There are two facts that look idle, `end <= 255` and `length <= 255`. The kernel computes the last
  block's flags and its length only when the block is the last one. The `lane` lines name both numbers on
  every path. The verifier evaluates a `lane` line on values that it has already computed, and it computes
  a number of the specification itself only where a fact names it. The two facts make it compute them.
  Without them the invariant is still true, and the verifier refuses it. That is a limit of the verifier,
  and a test records it.

One rule of the verifier changed. When the specification divides a number that is known at once to be
non-negative, the verifier now records the same facts about the quotient as it records when the code
divides: the quotient is non-negative, and it is bounded where the dividend is. Before, a quotient first
met in the specification was not recognized when the code computed it later. Two stored proofs
(`ode_adler32_blocks` and `ode_adler32_blocks4`) were found again because of this change.

With the invariant the verifier accepts the contract for every `n` from 1 up. The proof is 4,178 bytes.
The verifier takes 0.58 s, and the Python verifier takes 0.40 s for the same function. (It took 1.2 s
when this was first verified, 0.60 s after the speed round of November 20, and 0.68 s two days later,
after more rules had been added; the section on speed below says what was mended each time.) This function and its
other entry have the slowest ratio of any function here. The cause is known. The verifier stores an
inequality as a list with one entry for every unknown, this function has more than 1,300 unknowns by its
end, and the unknowns of a later iteration come last.

The tests change the contract in twelve ways, the code in seven and the invariant in fourteen, and the
verifier refuses each. Among the invariants: a slot said to hold the counter's low words where it holds the
high ones; a slot four bytes further on; the two halves of the lanes exchanged; nothing said about a slot;
nothing said about the upper half of the lanes. Among the instructions: the counter's low words read from
the slot of its high words; a message word stored over one of the counter's slots.

**The entry the hash calls.** The hash calls this code through its other entry,
`blake3_servil_avx512_k32`, which gives lane `i` the counter `t + i`. `test_k32.py` verifies it: 702
instructions, of which 699 are the function above, against the contract of `../kcheck/proofs/inner.spec`
(here `examples/kernel/k32.contract`). Its `ensures` line is
`out[i] = chunk(key, t + i, flags, start, end, length, n, inputs[i])` for the thirty-two lanes.

Entered here, the kernel executes six instructions that the other entry jumps over. They make thirty-two
counters from the one given.

- Two add the numbers 0 to 15 and 16 to 31 to the counter's low word (`vpaddd zmm2, zmm0, [rip + ...]`).
  The sixteen numbers are a constant in the file's read-only data, and the decoder puts them into the
  instruction.
- Two compare each sum with the low word and write the result into a mask register, one bit a lane
  (`vpcmpud k1, zmm2, zmm0, 1`). The bit is set where the sum is the smaller, which is exactly where the
  addition wrapped at 2^32.
- Two add one to the high word in the lanes whose bit is set (`vpaddd zmm5{k1}, zmm1, zmm4`).

The formal model had no mask registers. It has them now. Machine.lean gives a meaning to a compare into
one of the registers k1 to k7 and to an addition under one, and `test_machine.py` compares both rows of
the table with the Python model, together with the row that adds a constant of the file. The model keeps
a mask register's sixteen bits as sixteen lanes, beside the lanes of the vector registers. It gives no
meaning to an instruction that names k0: where an instruction is written under a mask, k0 tells the
processor "no mask".

The verifier got two new kinds of term for a 32-bit word: "1 if this word is below that one, else 0", and
"this word if that one is not zero, else a third". On the specification's side there are two new rules. A
number added to a counter gives a counter, so `t + i` can be evaluated. And the high word of such a
counter is looked up in the form in which code computes it: the high word of `t`, or that plus one,
chosen by whether the low word of the sum is below the low word of `t`. A lemma (`hiPlus_sound`) proves
that this is the high word of `t + i` for every 64-bit `t`, including the values at which the low word,
or the whole counter, wraps.

The loop invariant is the other entry's with the counters changed (written beside it in `../wide/k32.ode`, as `place { ... }`): lane `i`
of the first half has the counter `t + i`, lane `i` of the second half has `t + i + 16`, and the four
slots hold `lo(t + i)`, `hi(t + i)`, `lo(t + i + 16)` and `hi(t + i + 16)` in word `i`.

With it the verifier accepts the contract for every `n` from 1 up. The proof is 4,331 bytes. The verifier
takes 0.56 s, and the Python verifier takes 0.40 s.

The tests change the contract in ten ways, the code in fourteen and the invariant in five, and the
verifier refuses each. Among them: every lane given the counter `t`, which is what the other entry
computes; the kernel entered with the other entry's setting; two of the sixteen numbers exchanged; the
compare the other way round; no carry into the high word, which is wrong only for the few counters whose
low word is about to wrap; the first half's high words changed under the second half's mask; an addition
under a mask register that no instruction has set.

**A called function is given a part of a buffer: `examples/part/`** (`test_part.py`).
`ode_second_block(h, input, len)` compresses the second 64 bytes of a message into the chaining value `h`.
It adds 64 to the message's address and calls the SSE4.1 kernel. Its contract is
`ensures h = compress(h, words(input[64 .. 128]), counter(0), 64, 0)`, with `requires len >= 128`. Three
things were refused before:

- **A part of a read-only buffer whose length is an argument, passed as a callee's fixed-size buffer.** The
  verifier accepts it where the address is the buffer's address plus a known number, and where one known
  inequality shows that the part ends inside the buffer (here `len >= 128`). The soundness proof shows
  what the callee's contract requires of that part: it lies in memory, apart from the callee's frame, the
  return address and every buffer the callee may write; every memory cell in it holds a byte value; and
  the callee reads nothing the caller may not read.
- **The caller's own read-and-written buffer, passed on before anything was written to it.** Its words
  are then the words it held at entry.
- **`words(input[64 .. 128])` in the specification**, for a buffer whose length is an argument. The words
  of such a buffer are leaves of the term table, like the words of a fixed-size buffer.

The proof is 57 bytes: one arithmetic proof, that adding 64 to the address does not pass 2^64. The tests
change the contract in eight ways and the code in ten, each making the statement false, and each is
refused. Among them: `requires len >= 127` (the block could end one byte past the message); the contract
names another block; the code passes `input + 65`.

**A called function reads and writes a part of a buffer: `examples/record/`** (`test_record.py`).
`ode_absorb(r, m, m2)` keeps a chaining value in the second half of a 64-byte record `r`. The first half
is a tag that the function leaves alone. It calls the SSE4.1 kernel twice with the address `r + 32`: once
with the block `m`, once with the block `m2`. The contract names the record's fields by a layout:

    layout tagged 64 { tag: cv at 0, h: cv at 32 }
    ensures r = {tag: r.tag, h: compress(compress(r.h, m, counter(0), 64, 0), m2, counter(0), 64, 0)}

What is new:

- **A part of a buffer that the caller may read and write, passed to a callee that reads and writes it.**
  The verifier accepts it where the address is the buffer's address plus a known multiple of four, the
  part ends inside the buffer, and every 32-bit word of the part is known. After the call those words are
  the callee's output words. What was known of the buffer's other words stays known: the soundness proof
  shows that the callee can change memory only in its own frame and in the part it was given.
- **A buffer that has not been written to yet is first recorded as holding its entry words.** Before, the
  verifier kept one fact for such a buffer: "nothing has been written to it". After a call that writes a
  part, that fact is gone, and the words outside the part would be lost. So before the call the verifier
  records each word of the buffer as the word it held at entry (`Sym.touch` in Core.lean; `touch_carried`
  in SoundCallW.lean).
- **`ensures` of a whole record.** `statement.py` writes the record that the contract names as the
  record's words, one field after another. It takes a layout whose fields are chaining values or runs of
  bytes that fill the record without a gap. (A field that is a number: see `b3l_chunk_node` below.)

No arithmetic proof is needed: the stored proof is the function's name. The tests change the contract in
seven ways and the code in thirteen, each making the statement false, and each is refused. Among them: the
contract says that the tag becomes the old chaining value; the code passes `r + 36`, so that the last
word would lie past the record; the code passes `r`, so that the kernel overwrites the tag; one byte of
the chaining value is written between the two calls; the contract allows one byte less of stack.

**A called function writes bytes into a part of a buffer: `examples/tail/`** (`test_tail.py`).
`ode_tail(r, src, len)` calls `b3l_pad`, the hash's own padding function, as it lies in
`../kcheck/b3hashr.o`. The record `r` is 96 bytes: a chaining value, then a 64-byte block. `b3l_pad` is
given `r + 32` to write, and `src + 16` with the length `len - 16` to read. The contract:

    layout tailrec 96 { h: cv at 0, block: 64 bytes at 32 }
    requires len >= 17
    requires len <= 80
    ensures r = {h: r.h, block: padded(src[16 .. len])}

What is new:

- **A call of a function that only writes its buffer**, with a contract of the form
  `ensures block = padded(src)`: the buffer then holds, byte by byte, the list that a definition gives
  (`symCallB` in Core.lean; `symCallB'_sound` in SoundCallW.lean). The buffer must be whole 32-bit words
  of a buffer that the caller may read and write, each of them known. After the call those words are
  fresh unknowns, and the verifier records that the definition, applied to the callee's arguments, gives
  the bytes of those words.
- **A read-only buffer whose length is an argument, passed as a part.** The callee's buffer starts at an
  offset in the caller's buffer and has its own length. Offset and length are linear expressions. The
  verifier accepts the call where one known inequality shows that the offset is not negative, and one that
  the part ends inside the caller's buffer. (Since `examples/split/`, below: where no one inequality shows
  it, the proof file names the inequality in a row and gives the arithmetic.)
- **In the specification:** `src[16 .. len]` (a slice whose end is an argument) and `len(...)` of such a
  buffer or slice.
- **A fact about the formal model that this rule needs: a memory cell holds a byte.** A contract says
  what a buffer holds as a list of numbers. The caller treats the buffer as 32-bit words, so it needs
  each number to be below 256. When this rule was built, that came from a theorem about runs of the
  machine (`runs_bytes`). Since then a memory cell has become a byte by its type (see "A memory cell is a
  byte by its type" below), and that theorem is gone.

The stored proof is 49 bytes. The tests change the contract in eight ways and the code in fourteen, each
making the statement false, and each is refused. Among them: the contract says the block holds bytes 16
to 80, which a shorter message does not have; the code gives `b3l_pad` one byte more to read, a byte past
the message; the code gives it `r + 28` to write, so that it would overwrite the last word of the
chaining value.

**Two true statements are refused, and a test records them as limits.** With `requires len >= 16` the
statement is still true: `b3l_pad` is then given zero bytes to read. The verifier refuses it, because
`src + 16` could then equal 2^64, and its rule for an addition requires the sum to stay below 2^64. With
`requires len <= 81` the statement is also still true: `b3l_pad` is then given 65 bytes, and as it is
written it copies the first 64 of them, which is what `padded` gives. The verifier refuses it, because
`b3l_pad`'s contract allows at most 64 bytes, and a call is verified against the callee's contract alone,
whatever the callee's instructions would do. The second limit is by design.

Not yet: an offset that is not a known number (a loop invariant about a walk through a message would
need that).

**`b3l_chunk_node` is verified, with the two one-block kernels and `b3l_pad` that it calls**
(`test_chunk.py`). It is the function as it lies in `../kcheck/b3hashr.o`, 81 instructions, with the
contract and the layout of `../kcheck/proofs/inner.spec` as they are written there:

    layout node120 120 { h: cv at 0, block: 64 bytes at 32, counter: number at 96, length: number at 104 below 65, flags: byte at 112 }
    contract b3l_chunk_node(nd: node120, input: len bytes, len: number, t: number, flags: byte, plat: any) {
        requires disjoint(nd, input, 1)
        requires len <= 1024
        ensures nd = chunk_node(nd.h, t, flags, input)
        stack 256
        needs sse41
        needs avx512 if plat == 5
    }

A chunk is at most sixteen blocks of 64 bytes. The function gives each block but the last to a one-block
kernel, which compresses it into the first 32 bytes of the record `nd`. It has `b3l_pad` write the last
block into the record at byte 32. Then it stores three numbers of eight bytes each: the chunk's number,
the last block's length and the flags. The contract says `trace depends on len, plat`, so the verifier also
shows that the instructions run and the addresses touched depend on the length and on `plat`, and on
nothing else: on no byte of the input or the record, and not on the chunk's number or the flags.

**The loop has no invariant.** The length is at most 1024, so the loop runs at most fifteen times, and the
verifier goes through every number of iterations, each with the inequalities then known about the
length. (An invariant would have to say "the chaining value after `k` blocks" for an unknown `k`, which
the verifier's evaluation of the specification cannot follow yet.) The stored proof is 663 lines, 5.4 kB:
the arithmetic for each number of iterations and each way the comparison of `plat` with 5 can go.

What the verifier takes here that it refused before, each with its soundness proof:

- **Eight bytes of a number stored into a buffer the function may read and write**, at an offset that is a
  known multiple of four. Two 32-bit words of the buffer then hold the number's low half and its high
  half (`symStore8` in Core.lean; `symStore8_sound` and `store8_words` in SoundCallW.lean). A buffer that
  has not been written to yet is first recorded as holding its entry words, as before a call.
- **A callee may write a part of such a buffer while cells of the stack frame are known not to depend on a
  secret.** Before, the rule for secrecy at a call accepted only the whole buffer. Likewise, a store into
  such a buffer at a known offset inside it leaves those cells as they were.
- **`x | 0` in the code is `x`.** After the first block the function ORs the flags with 0.
- **In the specification:** `the least number n in a..b with …`, each candidate decided by an inequality
  the verifier already holds; `<` and `>=` between such numbers; `|` of such a number and a constant,
  where the code has ORed the same two.
- **A written record with number fields.** `statement.py` writes each number as the two words of its eight
  bytes, low word first, under the condition that the number is below what the layout requires (`below`;
  256 for a `byte`; otherwise 2^64). Where the number is not below that, the expression has no value,
  the `ensures` is false, and nothing is accepted. The record that the contract names is bound once, by
  a `let`, and each field is taken from it.

`test_chunk.py` checks three things. First, the meaning of the lines `statement.py` writes: the formal
model in Lean evaluates the `ensures` line on random inputs of 0 to 1024 bytes and gives the 120 bytes
that `../kcheck/ode.py` gives for `chunk_node`; and the node of a one-chunk message, taken as the root,
gives the BLAKE3 hash of the message. Second, the verifier accepts the stored proof and the prover finds
it again; a proof with a line removed is rejected. Third, 38 false statements are refused, each with the
expected reason: 15 changes to the contract and 23 to the code. Among them: the contract allows 1025
bytes; the contract says the length field is below 64, which a last block of 64 bytes is not; the code
marks no block, or every block, as the chunk's first; the code counts 60 bytes for a block, so that a
kernel would read past the input; the code stores the flags four bytes past the record; the code calls
the AVX-512 kernel where `plat` is not 5; the contract hides the length, or `plat`; the code runs one
instruction more where the chunk's number, or the flags, are not 0 (accepted once the contract names that
number). Eight changed versions that are still correct are accepted.

**A key and its flags, read from a record: `examples/keyed/`** (`test_keyed.py`). No rule of the verifier
is new here. The example is the first steps of a parent node as the hash's `b3l_take` and `b3l_subtree`
take them, and the test keeps what those two functions will rely on. `ode_keyed(out, m, kf)` copies the
key into `out` by two 16-byte moves through a vector register, reads the flags, and calls the SSE4.1
kernel, which reads and writes `out`. The record is the hash's own:

    layout keyed 40 { key: cv at 0, flags: byte at 32 }
    ensures out = compress(kf.key, m, counter(0), 64, kf.flags)

The stored proof is one line. The tests change the contract in seven ways and the code in fourteen, each
making the statement false, and each is refused. Among them: the layout has the flags first; one half of
the key is not copied, or is stored four bytes late, past `out`; the flags are read from the key's last
eight bytes, or one byte past the record. Three changed versions that are still correct are accepted.

**The record is hidden: the key and the flags.** The contract has no `trace` line. The flags are read
from the record into a register and handed to the kernel, whose contract hides its flags. So the theorem
about the trace covers the key and the flags. (Until a number in a register could be hidden, the contract
had to say `trace depends on kf`, and the test kept the statement without that line as a limit.) A changed
version that runs one instruction more where the flags are 0 is refused, and is accepted against a
contract that names the record. Five of the six functions of the hash that are still to be verified read
the flags from such a record and hand them on in a register (`b3l_wide32`, `b3l_wide128`, `b3l_take`,
`b3l_part32`, `b3l_subtree`).

**The specification's "the greatest power of two": `examples/left/`** (`test_left.py`). BLAKE3 splits a
message of more than one chunk in two, and `../kcheck/blake3.spec` says where:

    def left_chunks(bytes) { the greatest power of two k with 1024 * k < len(bytes) }

The verifier's evaluation of the specification on words now follows this form (`weval` in Core.lean,
with its case in `weval_sound`). As the formal model defines it, the sixty-four powers of two are gone
through from the greatest down, and the value is the first for which the condition is true, the
condition being false for every power before it. In this example one known inequality decides each of
those comparisons: `ode_left_block(h, input,
len)` requires `2049 <= len <= 4096`, so the left part is two chunks, and the function compresses the 64
bytes that end at byte 2048. Its contract says where the block lies by the definition:

    ensures h = compress(h, words(input[1024 * left_chunks(input) - 64 .. 1024 * left_chunks(input)]), counter(0), 64, 0)

The stored proof is 55 bytes. The tests change the contract in seven ways, the definition in three and
the code in six, each making the statement false, and each is refused. Among them: the message may have
2048 bytes, or 4097; the definition says "the least power of two", or `1024 * k <= len(bytes)`. Two
changed contracts that are still true are accepted.

A `returns` or a loop invariant that uses this form is still rejected ("not here yet").

**A comparison that follows from several known inequalities: `examples/split/`** (`test_split.py`).
`ode_split_block(h, input, len)` takes a message of 1025 to 4096 bytes, two to four chunks. It finds the
size of the left part the way the hash's own functions do, from a quotient: it divides `len - 1` by 1024
and compares the quotient with 2. Below 2 the left part is one chunk, otherwise two. It then compresses
the last 64 bytes of the left part. The contract is the one of `examples/left/`, with `requires len >=
1025` in place of 2049.

To evaluate `left_chunks` the verifier must decide whether 2048 is below the length. No single known
inequality says so. It follows from three: the two that the division leaves (`len - 1 = 1024 * q + r`
with `0 <= r <= 1023`) and the one from the comparison of `q` with 2.

**The proof file names such an inequality, and the verifier only checks it.** A line `k` of the proof
file is a row of whole numbers: a constant, then a coefficient for each unknown. It states that the
constant, plus each coefficient times its unknown, is not below zero. For example `k -2049 0 0 1` states
`len >= 2049`, the length being the third unknown. Rows may stand at two kinds of points:

- **before an `ensures` of a buffer of words** (`symEnsureKnown` in Core.lean), where the inequality
  decides a comparison in the specification;
- **before a call** (`symCall`), where the inequalities say that the callee's read-only buffers lie
  inside the caller's.

At such a point the verifier reads the next items of the proof file (`symKnow`). For each row it checks
that the row speaks only of unknowns in use, and shows the row from the known inequalities, by the
arithmetic that follows the row in the file (the existing rule `entail`). A row that is shown is added
to the known inequalities. When the next item is not a row, the verifier evaluates the specification,
or applies the call's rule, once, with what is then known. Rows are optional, so a row is read at the
first such point the verifier comes to. The item `t next` ends the rows of a point: a row after it is
read at a later point.

The verifier does not search for the inequality. An earlier version did: when the evaluation failed, it
looked for the comparison that had stopped it, read from the proof file which way that comparison went,
and evaluated again, up to 200 times. That search was 118 of the verifier's lines of code. It is now
outside the verifier, in Advice.lean (134 lines), which is part of `odeprove` alone, the helper program
that the prover runs. Where a proof under construction runs out at a point where rows may stand,
`odeprove` prints the rows that the search proposes (`need know`), and the prover tries them in turn.
`odeverify` does not contain Advice.lean. Given a proof that lacks a row, it rejects the function;
`test_split.py` cuts the stored proof after each of its lines and compares the two programs.

The soundness theorem covers the rule (`symKnow_sound` in SoundCallW.lean, `symEnsureKnown_sound` in
SoundTop.lean). The proposals reach the shared code through one field of the verifier's context
(`Ctx.advice`), which nothing reads but the `need know` message; the theorem holds for every context,
so for every value of that field. The stored proofs of the eight functions of the hash are unchanged,
byte for byte.

The stored proof is 351 bytes. It names three inequalities. On the path of one chunk: the length is at
most 2048. On the path of two chunks: the length is at least 2048, before the call (bytes 1984 to 2048
lie inside the message), and at least 2049, before the `ensures`. The tests change the contract in seven
ways, the definition in three and the code in ten, each making the statement false, and each is
refused. So is the stored proof with any of its three rows replaced by the row that states the
opposite, and with a row that speaks of an unknown not in use. Four changed contracts that are still
true are accepted, two of them with a path that no message takes.

One effect on messages: where a statement is false because a part does not lie inside its buffer, or
because the specification turns on a comparison that can go either way, the prover's last word is
`need know` (it could show none of the rows proposed there), and `odeverify` rejects the function.

**The loop by which the hash finds the split: `examples/doubling/`** (`test_doubling.py`).
`ode_left_last(h, input, len)` takes a message of 1025 bytes or more. It finds the size of the left part
with the loop that `b3l_take` and `b3l_subtree` use: `c = ((len - 1) >> 10) + 1` is the number of chunks,
`k` starts at 1 and takes the value of its double while the double is below `c`. It then compresses the
last 64 bytes of the first `k` chunks. The contract says where that block lies by `left_chunks`, as in
the two examples above.

The loop has no invariant. The verifier walks it, which gives 54 paths, one for each size the left part
can have (1, 2, 4, ..., 2^53 chunks). On each path it must decide, for the sixty-four powers of two,
which are too great for the message. The proof file names the inequalities that decide it, in rows, as
described above. Which powers the rows are about matters for the size of the proof. Going from the
greatest power down took about 27 inequalities a path (a proof of 95 kB, measured with messages up to
2^63 bytes), because an inequality about one power says nothing at once about the next. For the "power
of two" form the prover's search therefore proposes the middle one of the powers that are still open
(`askAt` in Advice.lean): one row then settles all the greater powers, or all the lesser. The stored
proof has 293 rows, two to seven a path: on each of the 53 paths with two chunks or more, one row before
the call and one that says `1024 * k` is below the length, and 187 rows in all that say a power is too
great. It is 30.6 kB; the prover finds it in 1 to 2 seconds and the verifier checks it in 0.02 seconds
(0.10 seconds when the search was the verifier's: each comparison it settled meant evaluating the
specification again). The search has a limit: if a condition does not turn from false to true once along the
powers, the middle row may be one that cannot be shown, although a search from the first power would
have ended before reaching it. The prover then finds no proof. The conditions in
`../kcheck/blake3.spec` turn once.

The tests change the contract in five ways, the definition in three and the code in nine, each making
the statement false, and each is refused. The stored proof with a line left out (every fiftieth line
is tried), with a row replaced by the row that states the opposite (every tenth row), or with a row
that speaks of an unknown not in use is refused. Two changed contracts that are still true are accepted.

**Which constants are read as negative: `examples/far/`** (`test_far.py`). A register holds a number
from 0 to 2^64 - 1, and the processor adds modulo 2^64, so adding 2^64 - 8 subtracts 8. The verifier
follows an addition or subtraction as one of whole numbers and shows that the result lies from 0 to
2^64 - 1. For that it reads each constant one way: as it stands, or as the negative number that is the
same modulo 2^64 (`signed` in Core.lean). Either reading is sound, because the result that is shown to
be in range is the machine's result.

The verifier used to read a constant of 2^63 or more as negative. That stopped `ode_left_last` for
messages of more than 2^63 bytes: their left part has 2^53 chunks, and the function then adds 2^63 to
the message's address. The verifier now reads a constant as negative only if it is nearer 2^64 than
2^63 (3 * 2^62 or more), and reads 2^63 as it stands. No proof of soundness changed, and the stored
proofs of all other functions are the same bytes. The three functions of the example add 2^63 to a
number below 2^63, subtract 2^63 from a number of 2^63 or more, and subtract 8 by adding 2^64 - 8. Each
is changed in two places of its code and two of its contract, twelve false statements in all, and each
is refused.

One limit, kept as a test: a true statement that is refused. The instructions of `ode_far` also
subtract 2^63 from a number of 2^63 or more, since the sum passes 2^64 and comes round. The verifier
reads 2^63 as it stands and does not accept that contract. Before this change it accepted that one
and refused the other. A rule that follows both would let the proof say which reading to take; it is
not built.

A second limit, kept as a test since numbers can be hidden: each of the three contracts says
`trace depends on x`, though the function runs the same instructions whatever `x` is. Without that line
the statement is still true, and the verifier refuses it at the return, because the number returned is
made of `x`.

**A memory cell is a byte by its type.** In the formal model, memory used to be a function from
addresses to natural numbers. Each precondition then had to say, for each kind of buffer, that the
buffer's cells hold numbers below 256: four clauses. Nothing said it of the stack frame, so a function
could not hand a buffer in its own frame to a function it calls. Memory is now a function from addresses
to bytes (`State.mem : Nat → Byte` in Machine.lean, where `Byte` is the type of the numbers below 256).
`load` reads bytes and `store` writes them. The four clauses are gone from `Contract.pre`. Gone too is
the theorem that a run of the machine stores only bytes, with 198 lines of proof, because there is
nothing left to prove. One line of the verifier changed: where it loads a constant from the file's
read-only data, it takes the data's numbers as bytes, which gives the same value. Every stored proof is
the same bytes. The formal model is 1,018 lines (was 1,021) and the proofs are 16,772 (were 16,962).

**A buffer in the stack frame, read by a called function: `examples/empty/`** (`test_empty.py`). All six
functions of the hash that are still to be verified keep buffers in their stack frames and hand them to
the functions they call. This is the first step: a called function may READ a part of its caller's
frame. `ode_empty(out)` computes the root node of the empty message. It stores the number 0 into eight
8-byte cells of its frame, which makes a block of 64 zero bytes, and gives the SSE4.1 kernel the block's
address. With BLAKE3's constants in `out`, the result is BLAKE3's hash of the empty message; a test
checks that against the published value.

No new state was needed in the verifier. It already tracks what the frame's 8-byte cells hold. A 32-bit
word of the frame is half of a cell: the cell's number modulo 2^32, or its quotient by 2^32 (`frameWord`
in Core.lean). The verifier accepts the call if the part lies at or above the stack pointer and below
the return address, consists of whole cells, and every cell is known (`frameRun`). The theorem for it
is in SoundFrame.lean (`frameWord_sound`, `frameRun_sound`) and in the call rule's theorem
(`symCallW'_sound` in SoundCallW.lean). That a frame cell holds bytes needs no argument, since a memory
cell is a byte by its type.

The stored proof is one line. The tests change the contract in five ways and the code in five, each
making the statement false, and each is refused: among them, one cell of the block is not set to zero,
and the kernel is given the block from eight bytes further on, where its end would be the return
address. One changed contract that is still true is accepted.

**A buffer in the stack frame, written by a called function: `examples/parent/`** (`test_parent.py`).
`ode_parent(out, a, b)` makes a parent node of two blocks. Its 64-byte block is in its stack frame. It
sets the block to zeros and calls the SSE4.1 kernel three times: twice with the address of a half of
the block as the chaining value, which the kernel reads and writes, and once with the whole block as
the message. The rule is `symCallF'` in Core.lean, with the theorem `symCallF'_sound`. The part must be
whole known cells at or above the stack pointer and below the return address. After the call each word
of the part is a new unknown, and two words make a cell's number. Writing the proof showed a check that
the first trial of the rules lacked: a part of the frame that the called function reads must not
overlap the part it writes. The tests change the contract in three ways and the code in five, each
making the statement false, and each is refused.

One limit: a frame buffer cannot yet hold words which are not numbers, such as a key copied in by a
vector store.

**A number kept in the stack frame across such a call: `examples/turns/`** (`test_turns.py`).
`ode_turns(out, a, b)` makes the same parent node with a loop of two iterations. The loop's counter is in
the stack frame, beside the 64-byte block. In each iteration the kernel is given a half of the block to
read and write. After that call the function reads the counter from the frame, adds one, and takes the
loop's jump on it. The hash's upper functions keep their counters and flags in the frame in this way
across the calls of the wide kernels.

The blocks `a` and `b` are secret, so a jump may be taken only on a value that is known not to depend on
them. A callee that is given a part of the frame to write may leave secret-dependent bytes there. The
verifier used to react by forgetting, for every cell of the frame, that the cell does not depend on a
secret. That refused this function: a true statement, rejected at the jump on the counter. Now the
verifier forgets it only for the cells that overlap a part given to the callee to write (`quietAtCall`
and `callQuiet` in Core.lean, with the theorem `callQuiet_sound`). A cell apart from every such part
cannot be written by the callee, which the proof shows from the callee's permissions.

The stored proof is the function's name alone: the verifier walks the two iterations, and every jump is
on a number it knows. The tests change the contract in three ways and the code in twelve, each making
the statement false, and each is refused. Two of the twelve add a jump on a cell that the kernel wrote,
which is refused as a jump on a secret; the same jump on the counter's cell is accepted. The function
with its block moved 16 bytes up and the counter in the cell right below the block is accepted too.

**Flags packed into a larger number: `examples/high/`** (`test_high.py`). `ode_high(out, m, kf)`
compresses one block from a key, as `ode_keyed` does, but hands the kernel its flags packed into a larger
number: the record's flags, PARENT (4) and the bit 2^34, combined with `or`. The kernel's contract reads
the low 32 bits of that register. The hash's upper functions pack the flags of their wide kernels in the
same way (`flags | 0x40020100`), and the wide kernels' contracts take the four bytes apart with `%` and `/`.

In general `x | y` is no linear expression of `x` and `y`, so the verifier keeps one unknown for the
pair and knows little about it. Here more is known: the flags are a number below 256 (the layout says
so), and the other number is a constant. Three rules use that, each with its proof.

- The instruction `or` (`symOrSmall` in Core.lean, with the theorem `symOrSmall_sound`). Where one
  operand is known to be below 2^j (j is 8, 16 or 32) and the other is a constant of 2^j or more, the
  constant's bits from bit j up are added, and only its lower bits are combined with the first operand.
  So `flags | (2^34 | 4)` is `2^34 + (flags | 4)`, and `flags | 0x40020100` is `flags + 0x40020100`.
- A remainder or a quotient in a specification (`lowOf` and `quotOf`, with `lowOf_sound` and
  `quotOf_sound`). Take a number that is a multiple of the divisor `m` plus a number known to lie from 0
  to `m - 1`. Its remainder is that smaller number, and its quotient is the multiple's quotient. So the
  low 32 bits of `2^34 + (flags | 4)` are `flags | 4`.
- `x | K` in a specification (`orSmall`, with `orSmall_sound`): the same split as for the instruction.

`statement.py` now reads a constant of the specification that a contract names (`PARENT` here), as it
does inside a definition.

The stored proof is the function's name alone. The verifier before this change refuses the function at
the call. The tests change the contract in nine ways and the code in eight, each making the statement
false, and each is refused. Five changed contracts and five changed functions that are still true are
accepted; one of them sets the bit 2^32, the first that the kernel does not read, in place of 2^34. One
true statement is refused and kept as a limit: a contract that says the flags with the bit 2^34 as well.
`compress` uses only the low 32 bits of its flags, so the value is the same, but the verifier compares
the two flags as numbers.

**Calling a function that takes a table of addresses: `examples/quad/`** (`test_quad.py`).
`ode_quad(out, a, b, kf)` makes the parent of two parent nodes with the hash's 16-way kernel, which it
calls twice. The kernel takes a table of sixteen addresses, each the address of one lane's blocks. It
writes sixteen 32-byte values into one buffer, and its contract has one `ensures` for each lane. In
`ode_quad` the table and both output buffers are in the function's own stack frame. In the first call lane
0 reads the block `a` and lane 1 reads `b`. In the second call every lane reads the first 64 bytes of
what the first call wrote. The hash's upper functions build a tree's parent nodes this way, a level at a
time.

The rule is `symCallL` in Core.lean, with the theorem `symCallL_sound` in SoundCallL.lean. It applies
where all of these hold:

- The table and the buffer that the callee writes are parts of the caller's stack frame, at or above the
  stack pointer, and do not overlap.
- Every cell of the table is known. Each lane's blocks lie in a read-only buffer of the caller, or in the
  caller's stack frame apart from the buffer being written, with every word of them known.
- The number of blocks in a lane is a constant.
- The argument that the callee's contract names as the table is in the register the table has, and has
  eight bytes for each address.

After the call the verifier holds a fresh unknown for each word written. For each lane it evaluates the
lane's `ensures` expression on the caller's values (`nameval`). Where the expression comes down to a call
of a definition that the verifier does not expand (here `compress`), that call gets a label of its own,
and the verifier records that the call's result is the lane's words. A later lane with the same call
finds the same label. At the return, `out` is compared with the contract through those labels: `parent`
of two calls of `compress`.

Two smaller changes come with it. An eight-byte store into a buffer of words takes the two words
directly where the number is written as a low word plus 2^32 times a high part, so a stack-frame cell made
of two known words gives those two words back (`symStore8`). And the kernel's memory accesses depend on
the addresses in the table, so the verifier checks at the call that no cell of the table depends on a
secret (`callQuiet`).

The stored proof is the function's name alone. The tests change the contract in six ways and the code in
twelve, each making the statement false, and each is refused. Four changed functions that still meet
the contract are accepted; one of them returns with bytes of the value in `rax`. One true statement is refused and kept as a limit. Every lane of the second
call reads the same block, so the second value it writes is the same bytes as the first, and a function
that takes `out` from the second value still meets the contract. The verifier records what a call of a
definition gives for the first lane that has it. For a later lane with the same call it records nothing
about the words written.

The rule does not yet cover a callee with more than one table or more than one buffer to write, or a
number of blocks that is not a constant. (It did not cover a callee that reads its object file's constants,
as the 32-way kernel does. That limit is gone: `examples/sum/` and `examples/quad/quad32.ode`, below.)

**A count in the lowest byte of a register that holds a secret: `examples/lowbyte/`** (`test_lowbyte.py`).
`ode_rounds(m, n)` loads a byte of the hidden buffer `m` into `rax` and shifts it into the second byte.
Then it counts three iterations of a loop in `al`, the lowest byte of `rax` (`mov al, 3` ... `dec al`,
`jne`). Its contract has no `trace` line, so the jump must not depend on `m`. It does not: the
count decides it. The hash's two one-block kernels count their seven rounds in the same way.

With one mark for a whole register, the verifier refused this function at the jump, because `rax` is
marked. That was a true statement refused. The formal model now has a second mark for a register's lowest
byte (`Marks.low` in Machine.lean):

- Writing the lowest byte alone (`mov al, 3`, `dec al`) marks that byte as what is written is marked. The
  register's own mark stays as it was.
- Reading the lowest byte alone (`dec al`, `movzx ecx, al`) gives something marked only if the register is
  marked and its lowest byte is.
- Any other write to the register marks both alike.

In the theorem about two runs, two states are alike only if they also agree on the lowest byte of each
register whose lowest byte is not marked (`Alike.low` in Trace.lean). The verifier keeps a list of the
registers whose lowest byte it knows not to be marked (`lowq` in Core.lean; `MarksOk.low` in
SoundMarks.lean). It forgets that list at a loop invariant and at a call.

The stored proof is the function's name alone. The tests change the function in three ways that make the
jump depend on the hidden byte: the count is taken from the hidden byte; the hidden byte is shifted back
into `al`; a jump is made on the whole register. Each is refused, and the third is accepted once the
contract says `trace depends on m`. Two more changes belong to the rules of the next paragraph: the
function reads the buffer's last byte, at an address made of `n` (refused; accepted once the contract says
`trace depends on n`), and the function jumps on `r10`, a register that holds no argument (refused). Two
changed contracts that are false are refused. Two changed
functions that are still true are accepted; one of them copies `al` to another register and jumps on
that. One true statement is refused and kept as a limit: after `add rax, rax` the lowest byte is 6
whatever the other bytes are, but the verifier takes the whole register as written from something marked.

This is the first of three rules about what a function's trace may depend on. The other two need it:
with them the other bytes of `rax` in the two one-block kernels count as possibly secret, and the kernels'
round counters are in `al`.

**A number is hidden unless the contract names it, and a function relies only on what a contract says
about a register.** These are the other two rules. They change two definitions of what a contract means
(`Contract.quietAt` and `Contract.quietAfter` in Contract.lean) and four places in the verifier.

- *At a function's entry* the registers known to be free of secrets are the stack pointer and the
  register of each argument, except a number that `trace depends on` does not name
  (`Contract.cleanAtEntry`). Before, they were all the registers that are not callee-saved. So a
  function can no longer let the trace depend on a number its contract hides, or on what its caller left
  in a register that holds no argument.
- *At a call* the caller must show the same of the called function's registers, by the called function's
  contract (`callQuiet`). A register that the called function is not given may hold a secret.
- *After a call* the caller knows only this to be free of secrets: the stack pointer, `rax` where the
  called function's contract returns a number, and each callee-saved register that was free of secrets
  before (`afterCallQ`).
- *At a return* the stack pointer must be free of secrets, and so must `rax` where the contract returns a
  number. Before, every register that is not callee-saved had to be.

What this gives for the hash: the theorem about each one-block kernel now says that the trace does not
depend on the block length, the counter or the flags; about each wide kernel, that it depends on the
number of blocks and not on the counter or the four packed bytes; about `b3l_node_out`, that it depends
on `plat` and not on the node record (the contract no longer names the record); about `b3l_chunk_node`,
that it depends on the length and on `plat` and not on the chunk's number or the flags. The stored proofs
are the same bytes, except the 16-way kernel's, which has one line more: at its loop invariant `rdx` may
now hold a secret (the last block's length is one of the four packed bytes). `ode_keyed`, `ode_high` and
`ode_quad` no longer name the record of the key and the flags, so their theorems cover the key.

The tests have false statements for each rule. A jump on a hidden number: the number of blocks of the
16-way and 32-way kernels, the length and `plat` of `b3l_chunk_node`, `plat` of `b3l_node_out`, the three
numbers of each one-block kernel, the length of `ode_split_block` and `ode_left_last`. A hidden number
passed to a called function that does not hide it (`ode_tail`, `ode_equal`). An address made of a hidden
number (`ode_rounds`). A jump on a register that holds no argument (`ode_rounds`, `ode_tail`), and on a
register after a call that the called function's contract says nothing about (`ode_equal`, `ode_tail`).
In the other direction, a kernel that leaves a word of the message block in a register is now accepted
(`test_kernel.py`), and so is `ode_quad` without the instruction that sets `rax` to zero before it
returns.

One thing is asked that the contract language does not say: the number a function returns must be free
of secrets. `ode_far` adds 2^63 to a number and branches on nothing, yet its contract must name the
number (`test_far.py` keeps the contract without that line, a true statement refused, as a limit).

**A call of a function that reads constants: `examples/sum/`** (`test_sum.py`). Two object files, each
with a table of its own. `ode_third` (above) returns the third prime from the table in its file.
`ode_sum`, in the other file, takes the address of its own file's table of squares, keeps it in `rbx`
across a call of `ode_third`, and returns the third prime plus the third square. `ode_twice` takes no
address in its own file's data and returns twice what `ode_third` returns. The verifier accepts both;
`ode_sum`'s stored proof is the function's name alone, and `ode_twice`'s is 13 lines.

This is what the formal model's account of constants is for. Until now a contract carried the constants
of the function's own object file, and their being in memory was an obligation on each caller. A caller's
contract said nothing about the constants of another function's file, so the verifier refused every call
of a function that read constants. Now the constants are said once, for the loaded program (`Loaded`,
above), no contract carries any, and the three refusals are gone from the verifier. At a call, whichever
of the five rules for calls applies, the soundness proof uses two lemmas: the program is loaded as it was
at the caller's entry (`loaded_call`), and what the called function may write lies apart from the
program's constants and code because the caller may write it (`clear_call`). Every stored proof is the
same bytes as before.

The tests change the code in eight ways and the contracts in five, each making the statement false, and
each is refused: another number of the caller's table is read, a read ends past it, the table is stored to,
the callee's contract or the caller's says another prime. They change the input file in twelve ways: a
byte of either file's data; `ode_sum` said to be in the file with the primes (it then returns 10, not 14);
its `data` line missing, naming a file that is not there, or standing after its instructions; either
file's data missing; the two files' data exchanged; bytes that are not bytes, and an alignment that is not
a number. Two changed statements that
are still true are accepted: the two files' tables holding the same bytes (two copies, each where its own
file is loaded), and the table's address taken after the call. One more false statement comes from
`examples/parent/`: there the caller hands the SSE4.1 kernel a part of its stack frame to write. Changed to
hand it a table of constants instead, the caller is refused, because a called function may be given to
write only what its caller may write.

**A call of the 32-way kernel: `examples/quad/quad32.ode`** (`test_quad32.py`). The hash's 32-way kernel
finds the order of the message words in a table of constants in its object file, so until now no function
that calls it could be verified. `ode_quad32` is `ode_quad` (above) with the 32-way kernel in place of the
16-way one: a table of thirty-two addresses and two buffers of 1,024 bytes, all in its stack frame. Its
calls go by the rule for a table of addresses, which needed no change but the refusal taken out. The
verifier accepts it; the stored proof is the function's name alone, and verifying it with the kernel takes
0.61 s. The tests change the contract in three ways and the code in six, each making the statement false,
and each is refused; two changed statements that are still true are accepted. Without the kernel's `data`
line in the input file, or without its file's data, nothing is accepted.

**`b3l_node_out`, the function that calls both kernels, is verified.** It reads a 120-byte node record
from memory, combines its flags with `or`, checks the processor platform argument, and calls either the
AVX-512 kernel or the SSE4.1 kernel.

- An argument can be a record in memory, described by a `layout` in the specification. `statement.py`
  writes the record out field by field. A field of eight bytes that holds a number is written with
  `number.le`, "the number that these bytes are, lowest byte first". No specification can define that name.
- What a layout requires of such a number (`length: number at 104 below 65`) becomes a line `mbelow`. The
  caller has to guarantee it, and the formal model's precondition says so.
- `needs avx512 if plat == 5` becomes a line `needsif`. At a call the verifier checks that the caller's
  contract allows every processor feature the callee needs on the current path.
- Calling a function that only writes a buffer, whose contract says that the buffer then holds the list
  a definition gives (`symCallB` in Core.lean, proved sound in SoundCallW.lean): see `examples/tail/`
  above.
- Calling a function that writes a buffer of 32-bit words for its caller (`symCallW` in Core.lean, proved
  sound in SoundCallW.lean): the verifier checks that the callee's stack frame fits, that its read-only
  buffer arguments lie inside the caller's read-only buffers, that its read-and-written buffer
  is whole words of a read-and-written buffer of the caller, each of them known,
  and that any numeric bounds on its arguments follow from the known inequalities. After the call, the buffer holds fresh unknowns for the
  callee's output words and the verifier records the callee's `ensures` equation as a held definition call.
- **One limit of the contract proved here:** in `examples/kernel/node_out.contract`, `out` is declared as a
  buffer the function may both read and write (`inout 32`), because the kernel it calls reads `out` after
  `b3l_node_out` copies the initial words into it. In `kcheck/proofs/inner.spec`, `out` is write-only
  (the function reads no byte of `out` before writing it); `kcheck/` proves that stronger contract, while
  the Lean verifier does not yet track which bytes of a write-only buffer have been initialized before a
  call.
- **Other limits of this call rule:** the callee must have one read-and-written buffer of words, no
  variable-length buffers, no `mbelow` requirements on its own arguments, and an `ensures` clause of the
  form `bytes_of(DEF(...))`. Mixing byte stores and word stores to the same buffer is rejected. Vector
  registers are forgotten across a call.

`test_node.py` checks both the meaning of the layout lines (evaluated in Lean on random bytes, and against
BLAKE3 on one-block messages) and the verifier itself: the stored 38-byte proof is accepted and reproduced
by the prover, changed proofs are rejected, 28 modified wrong versions of `b3l_node_out` and 10 wrong
contracts are rejected with the expected reasons, and valid variations are accepted.

## The two input files

**What is to be proved** is a text file written by `statement.py` from the object file's bytes and the
specification. (The code and file names call this file the "statement".)

    piece 64 0200000003000000…    the read-only data of an object file: its alignment, and its bytes in
                                  hexadecimal (only for a file in which a function takes the address of a
                                  constant; the files are numbered in this order, from 0)
    fn ode_common                 a function; its instructions and contract follow
    data 0                        the function is in the object file whose read-only data has that number
                                  (only where it takes the address of a constant; before its instructions)
    i 0 1 .push .rbx              an instruction: start offset, end offset, instruction form and operands
    arg a bytes n                 an input buffer of n bytes (`arg out out 10`: an output buffer of 10 bytes)
    returns (call common (name a) (name b))
    below length 4294967296       the caller keeps this number argument below the bound
    mbelow nd 104 65              the caller keeps the 8-byte number at offset 104 of the buffer `nd` below the bound
    needsif avx512 plat 5         the function needs AVX-512 if the argument `plat` is 5
    stack 40
    fn ode_equal                  the next function; it may call the ones before it
    …
    def common a b = (call alike (name a) (name b) (num 0))        definitions from the specification

**The proof** is also a text file. Each line is a record. The verifier consumes the proof items
in order; one arithmetic item can span several records. Here are examples:

    for ode_common                the following lines are for this function
    place 52                      a loop invariant, at the instruction at offset 52
    name i r13                    names for the values that registers hold there
    fact (bin <= (name i) (name n))
    keep rcx rdx rbx rsp …        registers that still hold the value they had on first arrival
    decreases (bin - (name n) (name i))                the termination measure
    lane i zmm0 zmm1 = (call f …) in each lane `i` (0 to 15) the words of these vector registers are the
                                  list of words that the definition `f` gives of these things
    cell 2048 i (call lo …)       word `i` (0 to 15) of the sixty-four bytes that lie 2048 bytes above the
                                  stack pointer is the word that this expression gives
    wrote block (index (call f …) (name i))            from position `i` on, the output buffer `block` holds
                                  the list that the definition `f` gives, position by position
    marked rax                    registers that may later depend on data kept out of the trace
    t open 1                      unfold this occurrence of a definition
    t held 0 / t carry 0          reuse a value already computed for an equal call of a definition
    t live / t dead               follow a branch / prove by arithmetic that no input takes it
    t split                       prove the return obligations in two cases
    k 0 -1                        here the cases are -x ≥ 0 and x - 1 ≥ 0
    t lt / t eq / t gt            how two values compare (followed by an arithmetic proof)
    t exact / t wrap              at a shift to the left: the number is small enough (an arithmetic
                                  proof follows) / only its low part is kept
    r 0 1                         premise 0: x ≥ 0
    r -1 -1                       premise 1: -1 - x ≥ 0
    s 0 1 1 1 1                  add premises 0 and 1, giving -1 ≥ 0
    q                             end of the refutation

An arithmetic proof names the inequalities themselves so that two verifiers can keep
facts in different orders. Write one or more `r` rows, zero or more `s` steps, then `q`.
A row gives the constant followed by coefficients in symbolic column order. Omit trailing
zero coefficients; a constant has no coefficients. Each premise must occur among the
facts for this obligation, including the negated goal or the branch assumptions. Steps
number rows locally from zero, in the order written. The last row must be a negative
constant. Auditing checks the supplied evidence; it never repairs it.

To find the premises of a particular deduction, run `ode advise FILE.o --proof FILE.proof`
and choose a group with `--line N`. The [case view](../paper/EXPERIMENTS/results-proof-cases.md)
shows why two occurrences of the same question can supply facts to different parts of a proof.
Following a case is not evidence that some input takes it.

## The prover

`prove.py` finds proofs. A verdict does not rely on it: whatever it produces is checked by the verifier, so
a wrong or hostile prover can only produce something the verifier rejects, or nothing.

It works by trial. It runs the verifier on the proof so far. Where that proof runs out, the run ends by
saying which kind of item the proof lacks next (for example, a proof that certain inequalities imply
another one). The prover finds such an item, appends it, and runs the verifier again. None of this
takes place when a finished proof is verified: `odeverify` then reads the input file and the proof
file, and nothing else. The prover finds arithmetic proofs by eliminating variables. When two rows can serve the same role,
it considers them in the order it received or derived them. That order does not depend on Python's hash
seed. The tests compare the stored proofs with what the prover finds. You can run them with either
CPython or PyPy: `ODE_TESTS=proof-core PYTHON=pypy3 sh tests.sh` from the repository root.

The verifier executable `odeverify` re-checks the whole proof from the first line every time it is run.
For `ode_adler32_blocks4`, whose proof has 2,023 lines, that meant re-reading 1.2 million proof lines in
total and took 47 of the prover's 62 seconds. So the prover now talks to a helper, `odeprove`
(ProveMain.lean, driven by `session.py`). The helper runs the same verifier code but keeps its position:
when the verifier's code comes to a proof line that has not been supplied yet, the process forks. The child
continues as if the proof ended there and reports what the verifier says. The parent waits for the next
line. Backtracking to an earlier point is just terminating the later processes.

Time to find each proof, on a 64-thread Zen 4 machine, as measured on November 18. Since then the rules
for shifts to the left, for low parts and for quotients have changed, and the proofs are found with fewer
runs: 47, 202, 737, 2,075 and 76. The times have not been measured again:

| function | runs of the verifier | with `odeprove` | with `odeverify` each time |
|---|---|---|---|
| `ode_common` | 47 | 0.16 s | 0.28 s |
| `ode_adler32` | 204 | 0.58 s | 1.26 s |
| `ode_adler32_blocks` | 763 | 5.3 s | 14.0 s |
| `ode_adler32_blocks4` | 2,101 | 15.2 s | 53.1 s |
| `ode_varint` | 186 | 2.2 s | 6.2 s |

Both ways find byte-for-byte the same proofs (`ODE_PROVE_FROM_START=1` selects the old way). The remaining
time is the prover's own search for arithmetic proofs. A verdict does not rely on `odeprove` either: `prove.py`
returns a proof only after `odeverify` has accepted it, and `test_session.py` checks that the two give
identical answers at every prefix of three stored proofs. (The two differ in one thing, by design: only
`odeprove` proposes rows, as described under `examples/split/` above.)

## Measurements (November 19 and 20, 2026)

**Speed of the verifier.** 3.5 ms for `ode_common`, 4 ms for `ode_adler32`, 14 ms for `ode_adler32_blocks`,
22 ms for `ode_adler32_blocks4`, 5 ms for `ode_varint`, 5 ms for each of the two BLAKE3 kernels. Each
figure is a whole run, including process start and reading three files, on an Apple M6 (the median of
eleven runs). The Python verifier in `kcheck/` takes 4, 4, 14 and 27 ms for the first four, 17 ms for
`ode_varint` and 7 and 8 ms for the kernels, not counting its start-up. So the Lean verifier is about as
fast as the Python one on the first four, three times faster on `ode_varint`, and somewhat faster on the
two kernels.

The 16-way kernel was where this verifier was slow: one block a lane, a path of 1,070 instructions, took
4.1 s, and one or two blocks took 17 s. Three things took nearly all of that time, and each grew with the
square of the path's length. They are mended, and the same two runs then took 0.20 s and 0.66 s:

- **Finding a term in the table of terms.** The table was a list scanned from its start, and a new term
  was put at its end by copying it. It is now an array, with a hash map that says where a term may be
  found. The hash map is advice: the verifier takes a number from it only where it finds that term at
  that number in the array, and otherwise puts the term at the end. So no proof says anything about the
  hash map, and a wrong entry could cost a term a second number and nothing else.
- **Seeing at once that a fact gives a goal.** After every instruction the verifier looks, for each of the
  stack pointer's bounds, whether a fact gives it at once. It built the difference of the goal and every fact
  to see whether a number alone was left. It now compares the two lists of multiples where they stand.
- **Finding a quotient the state already knows.** The specification's `hi(t)` and the flag bytes are
  quotients. To find the unknown that is one, the verifier built a difference with every fact. Each
  division made is now noted, and only the unknowns noted for that number and divisor are looked at.
  The note is advice as well: the four facts that make an unknown a quotient are required as before.

The stored proofs did not change by a byte through any of the three.

A fourth was in how the specification is written out for the verifier. `compress` ends with
`[s[7][i] ^ s[7][i + 8] for i in 0..8]`, and `s[7]`, the state after seven rounds, was worked out again
at each of its sixteen uses. `statement.py` now writes a `let` around the definition's value, so that
such a value is worked out once. With the loop invariant the 16-way kernel for every `n` took 1.08 s,
which was 5.4 times the Python verifier's 0.20 s and over the limit described below. It now takes 0.38 s,
1.9 times. (The secrecy marks, added later, had made it 0.42 s: the state before each statement was kept
while the statement was worked on, so the table of words was copied. The marks are now worked out from
the registers and the list of clean registers alone.) The two one-block kernels went from 12 and 13 ms to 5 ms each, and the two runs above to
0.06 s and 0.19 s. The Lean evaluation of the specification still gives the 105 official test vectors.

On November 20 three more things were mended. A sampling profiler found them on the 32-way kernel:

- **The table of terms was still copied** at every 512-bit operation that combines two registers. The
  state was held in two places while the new terms were added, so the first new term copied the whole
  table. The table is now taken out of the state for that moment, and the registers are looked up before
  the state is handed on.
- **Finding a quotient the state already knows** compared rows by the equality that Lean derives for the
  type, which is slow, and went through every unknown of the state. Rows are now compared number by
  number, and only the unknowns noted for that division are looked at.
- **Seeing at once that two numbers are equal** built two new rows for every fact. It now compares the
  lists of multiples where they stand.

The 16-way kernel for every `n` went from 0.38 s to 0.17 s, which is less than the Python verifier's
0.20 s. One block a lane went from 0.06 s to 35 ms, and one or two blocks from 0.19 s to 95 ms. The 32-way
kernel went from 0.40 s to 0.15 s for one block a lane, and from 1.25 s to 0.44 s for one or two. The
stored proofs did not change by a byte, and the proofs that the tests find for the 32-way kernel are the
same bytes as before.

For every number of blocks the 32-way kernel then took 1.2 s, and 1.4 s by the entry the hash calls: three
and three and a half times the Python verifier's 0.40 s. Later on November 20 four more things were
mended, again found with the sampling profiler:

- **An index of the table of terms was built again at every use.** Where the verifier evaluates the
  specification, it looks terms up by what they are. It built a hash index of the whole table for that at
  every line of a loop invariant that says what a vector register or a slot of the frame holds, at every
  `ensures` about words and at every call that writes words. The table carries such an index already, and
  the verifier now reads that one, in the way it does when it adds a term: a number from the index is
  taken only where that term stands at that number in the array. The soundness proofs of the
  specification's evaluation ask one thing of a lookup, that a number it gives holds that term, and no
  longer speak of a scan of the table.
- **Seeing at once that so many times a fact gives a goal** looked for the goal's last multiple once for
  every fact. It now looks for it once.
- **Finding a quotient the state already knows** asked, of each unknown noted for that division, whether
  the four facts that make it a quotient were among the facts. That built four rows and went through
  every fact four times. A division the state has made is now a thing it knows, in the way it knows a use
  of a definition or a block that was read: the soundness proof carries that the unknown is the quotient
  and the next unknown the remainder. Finding it again goes through no fact. (This section
  says above that the note of a division is advice. That was so until this change; now the proof speaks
  of it.)
- **The bounds of the stack frame were shown again after every instruction** in a function that aligns
  its stack pointer, though few instructions move the stack pointer or store into the frame. The state now
  notes the stack pointer, the frame's saved words and the spilled vectors as they were when the bounds
  were last shown. While they are the same, nothing is shown again. This note is advice: the step only
  adds facts it has shown, so a wrong note could leave a fact out and could add none that is false.

The 32-way kernel went from 1.2 s to 0.60 s, and by the entry the hash calls from 1.4 s to 0.59 s: one and
a half times the Python verifier's 0.40 s. The 16-way kernel went from 0.17 s to 0.12 s. The stored proofs
did not change by a byte through any of the four.

**Slower again by November 22, and mended.** Measured on November 22, with the verifier of November 20
and the verifier of that day side by side on one machine: the 16-way kernel took 0.15 s (0.125 s with the
verifier of November 20), and the 32-way kernel 0.68 s and 0.66 s by its two entries (0.61 s and 0.60 s).
So the rules added in between had cost a fifth on the 16-way kernel and a tenth on the 32-way one. The
account of constants of November 22 was not the cause: it cost less than one percent.

The cause was found by counting the instructions that the verifier itself runs (`perf stat`, user space),
at fifteen of the commits in between. The count comes out the same to a few parts in a million from run
to run, whatever else the machine is doing. Two commits each added a step of the same size, and the count
does not move anywhere else: the rule for a called function that writes a run of bytes, and the rule
that gives a use of a definition a number of its own. Each of the two made the verifier look, at every
use of a definition in the specification, whether the state knows that use, and each look worked out
anew what the use is given. A kernel's state knows no such use, and a kernel's specification uses
definitions in every round of every lane's compression.

- **The three looks are made only where the state knows anything of that definition** (`knowsOf`, a pass
  over what the state knows, by name). Where it knows nothing, the definition's text is followed at once,
  which is what the three looks came to.
- **Seeing at once that a fact gives a goal** compares the two constants before the two lists of
  multiples. The first is one step; the second is one for every unknown.

| a whole run of the verifier | instructions, November 20 | before the mend | after | time after (before) |
|---|---|---|---|---|
| the 16-way kernel | 2,415 million | 3,085 million | 2,083 million | 0.11 s (0.15 s) |
| the 32-way kernel | 10,677 million | 12,157 million | 9,760 million | 0.58 s (0.68 s) |
| the 32-way kernel by the entry the hash calls | 10,504 million | 11,978 million | 9,600 million | 0.56 s (0.66 s) |
| `ode_quad` with the 16-way kernel | | 3,384 million | 2,320 million | 0.13 s (0.16 s) |

The instructions were counted on an x86-64 machine and the times taken on the Apple M6. `ode_quad32` with
the 32-way kernel takes 0.61 s (0.72 s before). The stored proofs did not change by a byte, and
`b3l_chunk_node` with the three functions it calls takes 0.16 s as before.

What takes the time now is evaluating the specification at the loop invariant (for each lane the
verifier works out one block's compression, on each arrival there), and the size of the rows: an
inequality is a list with one entry for every unknown, the 32-way kernel has more than 1,300 unknowns by
its end, and a term of the table that is such a row is hashed and compared entry by entry.

**Two limits that are enforced by a test** (`test_limits.py`): every stored proof must be under 100 kB,
and a whole run of this verifier must take at most five times as long as the Python verifier takes for the
same function.

**Proof sizes.** A proof is mostly arithmetic. `ode_adler32`: 37 arithmetic proofs. `ode_adler32_blocks`:
two loop invariants and 154 arithmetic proofs. `ode_adler32_blocks4`: three loop invariants, 238 arithmetic
proofs, and 23 places where a definition is unfolded. `ode_varint`: no loop invariant (the loop is unrolled,
at most ten iterations) and one arithmetic proof; it had 111, in 8.7 kB, before the verifier recorded a
bound for each quotient. The two BLAKE3 kernels: two arithmetic proofs each, 131 and 137 bytes.
The `ode_adler32_blocks` proof was 135 kB when each arithmetic proof wrote out the inequalities it starts
from; it now names them by index.

**Wrong inputs are rejected.** For each function, the tests make single changes to the code, the
specification, the contract or the loop invariants, and check two things: the verifier does not accept
with the stored proof, and the prover finds no proof within a budget comparable to what the correct
version needs.

| function | changes tried | examples |
|---|---|---|
| `ode_common` | 18 | |
| `ode_adler32` | 19 | a different modulus; a sum not reduced; a shift by 15 |
| `ode_adler32_blocks` | 14 | a mask of 17 bits; an invariant that does not keep the block's end; a measure that does not decrease |
| `ode_adler32_blocks4` | 4 | reading four bytes where three remain; using the third byte as the second |
| `ode_varint` | 15 | a byte not written; a byte written one position late; adding 127 instead of 128; reading back what was written |
| `ode_low`, `ode_eighth` | 14 | the whole register instead of its low half; a shift by two instead of three |
| the four functions of `examples/table/` | 14 | another number of the table read; a read that ends past the table's end; a store to the table; another number in the table |
| `ode_equal` (the caller) | 16 | keeping a value in a register that a call may change; passing part of a buffer; moving the stack pointer |
| the AVX-512 kernel | 38 | in the specification: a rotation by 15 bits instead of 16, one constant, six rounds, two entries of the message permutation exchanged; in the code: the same kinds of change, a store past the end of the buffer, a store into the read-only block, reading back what was stored |
| the SSE4.1 kernel | 38 | the same changes to the specification; in the contract: no bound on the length; in the code: a left shift by 19 bits instead of 20, an OR with another register, one byte of a shuffle constant, a blend that takes half a word, the flags not shifted |
| the 16-way kernel, for every `n` | 30 | in the contract: the first and the last block's flags exchanged, one block fewer, another lane's blocks; in the code: the first block's flags kept for every block, the next block read two blocks on; in the loop invariant: the chaining value after one block more, two registers exchanged, nothing said of the vector registers |
| `b3l_chunk_node` | 33 | in the contract: a chunk of 1025 bytes, the chunk's number and the flags exchanged, the length field's bound one lower, the flags any number, AVX-512 not said to be needed; in the code: no block or every block marked as the first, 60 bytes counted for a block, `b3l_pad` given the whole length, a number stored four bytes on or past the record, the flag for the chunk's end left out, a kernel told that a block is 63 bytes |
| `b3l_pad` | 19 | in the contract: less stack than the function uses; in the specification: padding with ones, one byte more or fewer of the input, a list of 63; in the invariant: one position more or fewer; in the code: a byte read past the end of the input, a jump on a byte of the input |
| the 32-way kernel, for every `n` | 34 | in the contract: the first and the last block's flags exchanged, one block fewer, the two halves of the lanes exchanged; in the code: the counter's low words read from the slot of its high words, a message word stored over a slot of the counter; in the loop invariant: a slot said to hold the low words where it holds the high ones, a slot four bytes further on, nothing said of a slot or of half the lanes |
| the 32-way kernel, one or two blocks | 25 | in the contract: the two halves of the lanes exchanged, lane `i` given the counter `t + i`; in the code: another message word added from the frame, sixty-four bytes read across two slots, the address of the table of constants moved; in the data: one number of that table changed |
| the 32-way kernel by the entry the hash calls | 29 | in the contract: every lane given the counter `t`, the counters of the two halves exchanged; in the code: entered with the other entry's setting, two of the sixteen numbers added to the low word exchanged, the compare the other way round, no carry into the high word, an addition under a mask register that no instruction has set; in the loop invariant: a slot said to hold the other half's counters, the low words where the high ones are |
| the 16-way kernel, one or two blocks | 14 | the last block's flags and its length exchanged; the next counter; a shift that takes the first block's flags from the wrong bits |

Also rejected: a caller listed before its callee, a function that calls itself, a missing callee, and two
functions with the same name.

**Wrong proofs are rejected.** The tests delete or alter single lines of the stored proofs: every line
for `ode_common`, `ode_adler32` and the two BLAKE3 kernels; every third line for `ode_varint`; every
seventh for `ode_adler32_blocks`; and every eleventh for `ode_adler32_blocks4`. The verifier rejects
every alteration that these tests try.

**The arithmetic rule.** All 7,649 arithmetic proofs in the shipped files (17,505 steps) check, in 0.3 s.
On 3,000 deliberately altered proofs, Lean and the Python implementation `varith.py` agree on every one.

**The machine model.** On 5,400 instances of 90 instruction forms, Machine.lean and `conc.py` agree on
registers, flags, memory and the next instruction address. The comparison checks all 16 lanes of each
vector register wherever the table specifies their values, and all 16 bits of each mask register.
Separate tests check that aligned 512-bit loads and stores fault on a misaligned address. The
single-instruction comparison does not cover `lea_data` and `call`, which Machine.lean states directly
(`lea_data` gives the address of the data of the instruction's object file plus an offset).

**The BLAKE3 specification.** Evaluating `../kcheck/blake3.spec` (29 definitions) in Lean gives the 105
official test vectors (35 input lengths up to 102,400 bytes, in three modes) in 43 s. With one constant in
the specification changed (a rotation by 11 bits instead of 12), it does not.

**Code size.** The formal model: 1,058 lines (Table.lean 152, Machine.lean 511, Contract.lean 395). The
verifier: 3,106 lines (Core.lean 2,947, Arithmetic.lean 159 including its proofs). The file parser: 202
lines. The proofs of the theorems: 20,315 lines, of which Trace.lean (two runs of the machine with marks) is 1,061 and Plain.lean (the machine without marks, and two runs of it) is 632.

## The files

| | |
|---|---|
| the formal model | `Table.lean`, `Machine.lean`, `Contract.lean` |
| the verifier | `Core.lean`; `Arithmetic.lean` (the arithmetic rule and its soundness lemma `refutes_sound`); `Reader.lean` and `Main.lean` (the program `odeverify TABLE STATEMENT PROOF`) |
| the soundness proofs | `SoundLin.lean` (arithmetic on inequalities), `SoundWord.lean` (terms for 32-bit words and their table), `SoundCode.lean` (each value of the specification language as one number, and back), `SoundState.lean` (how the verifier's symbolic state relates to a machine state), `SoundStep.lean` (one instruction effect on general-purpose registers), `SoundVec.lean` (one instruction effect on vector registers; 16-byte loads and stores), `SoundWide.lean` (512-bit registers; the stack frame rounded down to a 64-byte boundary and the vectors stored in it), `SoundMarks.lean` (the marks: what the verifier takes not to depend on a secret), `SoundSpec.lean` (symbolic evaluation of the specification), `SoundList.lean` (lists and `ensures`), `SoundPlace.lean` (the facts of a loop invariant), `SoundCall.lean` (calls of functions that return a number), `SoundCallW.lean` (calls of functions that write a buffer of words), `SoundCallL.lean` (calls of a function that takes a table of addresses), `SoundSpecW.lean` (evaluation of the specification on terms; `ensures` of a buffer of words), `SoundLoop.lean` (what a loop invariant says of a machine state, vector registers included; first arrival at an invariant and return to it), `SoundTop.lean` (paths and loops: `explore_sound`, by induction on the termination measure; `verify_sound`; `verify_all_sound`; `verify_all_trace`), `Trace.lean` (two runs of the machine with marks, `ends_trace`), `Plain.lean` (the machine without marks: `runs_plain`, `runs_free`, `runs_endsP`, `runs_trace`) |
| writes the input file (a verdict relies on it for that file saying what the object file and the specification say) | `statement.py` |
| for someone verifying | `lean_verify.py`; the stored proofs in `proofs/`; `examples/equal/`, `examples/low/`, `examples/table/`, `examples/part/`, `examples/record/`, `examples/tail/`, `examples/keyed/`, `examples/left/`, `examples/split/`, `examples/doubling/`, `examples/far/`, `examples/empty/`, `examples/parent/`, `examples/turns/`, `examples/high/`, `examples/quad/` and `examples/lowbyte/` (source, specification and object file); `examples/kernel/kernel.contract`, `kernel_sse41.contract` and `node_out.contract` (the two BLAKE3 kernels and `b3l_node_out` as they are proved here); `examples/kernel/p16.contract` (the 16-way kernel); `examples/kernel/p32.contract` (the 32-way kernel); `examples/kernel/k32.contract` (the same kernel by the entry the hash calls). The loop invariants of these functions are written at their loops in the sources (`../kcheck/hash.ode`, `../kcheck/programs/adler32/*.ode`, `../wide/p16.ode`, `../wide/k32.ode`), as `place { ... }`; `../lang/odec.py SOURCE NAME --places` prints them as the prover is given them |
| the prover (a verdict does not rely on it) | `prove.py`, `session.py`, `ProveMain.lean` (`odeprove`), `Advice.lean` (which rows to propose; part of `odeprove` alone) |
| tests | `test_sound.py`, `test_verify.py`, `test_call.py`, `test_adler.py`, `test_blocks.py`, `test_blocks4.py`, `test_varint.py`, `test_low.py`, `test_table.py`, `test_limits.py`, `test_machine.py`, `test_spec.py`, `test_arith.py`, `test_session.py`, `test_kernel.py`, `test_node.py`, `test_p16_one.py`, `test_p16_table.py`, `test_p16.py`, `test_p32.py`, `test_k32.py`, `test_pad.py`, `test_part.py`, `test_record.py`, `test_tail.py`, `test_chunk.py`, `test_meaning.py`, `test_keyed.py`, `test_left.py`, `test_split.py`, `test_doubling.py`, `test_far.py`, `test_empty.py`, `test_parent.py`, `test_turns.py`, `test_high.py`, `test_quad.py`, `test_lowbyte.py`, `test_sum.py`, `test_quad32.py`. `MachineMain.lean`, `SpecMain.lean` and `ArithMain.lean` are small programs that three of the tests run. `built.py` runs Lean's build tool once per process. `ensures_meaning.py` has the formal model in Lean evaluate an `ensures` line of the verifier's input file; `test_meaning.py` (the kernels and `b3l_pad`), `test_part.py`, `test_record.py`, `test_tail.py`, `test_keyed.py`, `test_left.py`, `test_split.py`, `test_doubling.py`, `test_empty.py`, `test_parent.py`, `test_turns.py`, `test_high.py` and `test_quad.py` compare the result with a reading of the contract that does not go through `statement.py` (`test_node.py` and `test_chunk.py` do the same with their own copies). |

The tests are skipped where Lean's build tool `lake` is not installed.

*Ode stands for Object Derivation & Evidence.*
