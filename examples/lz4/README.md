# LZ4 block decompressor

`lz4_block.ode` implements the official LZ4 Block Format decompressor
`lz4_decompress(out dst: [256]vartime u8, src: []vartime u8) -> vartime u64`
with its functional specification (`lz4_len`, `lz4_buf`) in the same file.
It handles variable-length sequence chains, extended `0xFF` literal and match
lengths, overlapping LZ77 / RLE back-reference copies (`offset == 1` and
`offset < match_len`), and exact error return (`257`) on every truncated,
overflowing, zero-offset, or out-of-range-offset input using constant stack
(`stack(512)`, zero recursion).

Both x86-64 and AArch64 targets satisfy the same canonical contract:

- Contract ID: `5j52aqmmgzpe7tiigq2jp2gewhq4wzkbgyk4rb7ifmnb2hwd3xiq`
- Exported C-ABI symbol: `accord_5j52aqmmgzpe7tiigq2jp2gewhq4wzkbgyk4rb7ifmnb2hwd3xiq`
- Trace policy: `a1, a1.len` (compressed input bytes and length may show in the trace)
- Stack bound: `512` bytes; processor extensions needed: none

Each row below gives the compiled code size, embedded proof size, and verdict
from both standalone verifiers (`accord-verify-lean` in Lean 4 and `accord-verify-rust` in
Rust) for one target.

| Target | Functions (private) | Machine code | Proof | Verdict |
|---|---|---|---|---|
| x86-64 (SysV AMD64) | 12 (11) | 1,547 B | 17,822 B | `shown` (both) |
| AArch64 (AAPCS64) | 12 (11) | 1,692 B | 18,124 B | `shown` (both) |

## Running

```sh
python3 examples/lz4/test_lz4.py
```

The test compiles and verifies both targets with both verifiers, checks that
single-byte code tampering and dropped bounds/zero-offset guards are refused,
and on Linux or an Apple M series links the verified object and runs it against structured LZ4
blocks, 100 randomized compressor roundtrips, and 200 fuzzed byte streams
compared with a reference Python LZ4 block decoder.
