# Keccak-f[1600] / SHA-3 permutation (FIPS 202)

`keccak_f1600.ode` implements the FIPS 202 Keccak-f[1600] 24-round permutation
`keccak_f1600(mut a: [25]u64)` with its functional specification
(`keccak_f1600_spec`) in the same file. Each round applies `theta`, `rho` +
`pi`, and `chi` + `iota` over the 25-lane (200-byte) 64-bit sponge state,
running 12 two-round iterations (`run_24`) across all 24 round constants. Both
x86-64 and AArch64 targets satisfy the same canonical contract:

- Contract ID: `nrhn2y7x4wsvwkjspolehoetb2ugssmjt7q5zaqfvpavi7ropvhq`
- Exported C-ABI symbol: `accord_nrhn2y7x4wsvwkjspolehoetb2ugssmjt7q5zaqfvpavi7ropvhq`
- Trace policy: `nothing` (no branch or memory index depends on any input)
- Stack bound: `1024` bytes; processor extensions needed: none

Each row below gives the compiled code size, embedded proof size, and verdict
from both standalone verifiers (`accord-verify-lean` in Lean 4 and `accord-verify-rust` in
Rust) for one target.

| Target | Functions (private) | Machine code | Proof | Verdict |
|---|---|---|---|---|
| x86-64 (SysV AMD64) | 9 (8) | 2,279 B | 5,004 B | `shown` (both) |
| AArch64 (AAPCS64) | 9 (8) | 2,360 B | 5,120 B | `shown` (both) |

## Running

```sh
python3 examples/sha3/test_sha3.py
```

The test compiles and verifies both targets with both verifiers, checks that
single-byte code tampering and wrong-algorithm source changes are refused, and
on Linux or an Apple M series links the verified object and runs all six FIPS 202 sponge
instantiations (SHA3-224, SHA3-256, SHA3-384, SHA3-512, SHAKE128, and
SHAKE256) against official vectors and randomized multi-block / multi-squeeze
inputs compared with Python's `hashlib`.
