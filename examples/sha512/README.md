# SHA-512 / SHA-384 block compression (FIPS 180-4)

`sha512.ode` implements the FIPS 180-4 SHA-512 / SHA-384 64-bit compression
function `sha512_compress(out out_h, h, block)` with its functional
specification (`sha512_block`) in the same file. All 80 rounds run through a
single 16-round loop (`run_16`) alternating with an in-place 16-word rolling
message schedule (`advance16`). Both x86-64 and AArch64 targets satisfy the
same canonical contract:

- Contract ID: `pvhc5sj6jwdwgbsil5v3vpdizn25kbdfmsulgcid3vz55qjliopa`
- Exported C-ABI symbol: `accord_pvhc5sj6jwdwgbsil5v3vpdizn25kbdfmsulgcid3vz55qjliopa`
- Trace policy: `nothing` (no branch or memory index depends on any input)
- Stack bound: `448` bytes; processor extensions needed: none

Each row below gives the compiled code size, embedded proof size, and verdict
from both standalone verifiers (`accord-verify-lean` in Lean 4 and `accord-verify-rust` in
Rust) for one target.

| Target | Functions (private) | Machine code | Proof | Verdict |
|---|---|---|---|---|
| x86-64 (SysV AMD64) | 13 (12) | 3,588 B | 13,680 B | `shown` (both) |
| AArch64 (AAPCS64) | 13 (12) | 4,156 B | 14,161 B | `shown` (both) |

## Running

```sh
python3 examples/sha512/test_sha512.py
```

The test compiles and verifies both targets with both verifiers, checks that
single-byte code tampering and wrong-algorithm source changes are refused, and
on Linux or an Apple M series links the verified object and checks full multi-block SHA-512 and
SHA-384 hashing against FIPS 180-4 test vectors and randomized inputs compared
with Python's `hashlib.sha512` and `hashlib.sha384`.
