# BLAKE2b block compression (RFC 7693)

`blake2b.ode` implements the RFC 7693 Section 3.2 BLAKE2b 64-bit compression
function `blake2b_compress(out out_h, h, block, t_lo, t_hi, f0)` with its
functional specification (`blake2b_spec`) in the same file. Both x86-64 and
AArch64 targets satisfy the same canonical contract:

- Contract ID: `y4xs7kmjcxlj5adwue5hw7nbjztzuc476xchwjrp2ptwatjcva2a`
- Exported C-ABI symbol: `accord_y4xs7kmjcxlj5adwue5hw7nbjztzuc476xchwjrp2ptwatjcva2a`
- Trace policy: `nothing` (no branch or memory index depends on any input)
- Stack bound: `512` bytes; processor extensions needed: none

Each row below gives the compiled code size, embedded proof size, and verdict
from both standalone verifiers (`accord-verify-lean` in Lean 4 and `accord-verify-rust` in
Rust) for one target.

| Target | Functions (private) | Machine code | Proof | Verdict |
|---|---|---|---|---|
| x86-64 (SysV AMD64) | 27 (26) | 3,289 B | 8,388 B | `shown` (both) |
| AArch64 (AAPCS64) | 27 (26) | 3,388 B | 9,401 B | `shown` (both) |

## Running

```sh
python3 examples/blake2b/test_blake2b.py
```

The test compiles and verifies both targets with both verifiers, checks that
single-byte code tampering and wrong-algorithm source changes are refused, and
on Linux or an Apple M series links the verified object and checks full multi-block BLAKE2b-512,
BLAKE2b-256, and keyed BLAKE2b hashing against RFC 7693 test vectors and
randomized inputs compared with Python's `hashlib.blake2b`.
