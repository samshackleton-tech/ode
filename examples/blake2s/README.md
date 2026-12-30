# BLAKE2s block compression (RFC 7693)

`blake2s.ode` implements the RFC 7693 Section 3.2 BLAKE2s compression
function `blake2s_compress(out out_h, h, block, t_lo, t_hi, f0)` with its
functional specification (`blake2s_spec`) in the same file. Both x86-64
and AArch64 targets satisfy the same canonical contract:

- Contract ID: `c4joxd7uvif5ucgjgm43bbc2jal7n5lit6uzrzhcbrx225dikbyq`
- Exported C-ABI symbol: `accord_c4joxd7uvif5ucgjgm43bbc2jal7n5lit6uzrzhcbrx225dikbyq`
- Trace policy: `nothing` (no branch or memory index depends on any input)
- Stack bound: `256` bytes; processor extensions needed: none

Each row below gives the compiled code size, embedded proof size, and
verdict from both standalone verifiers (`accord-verify-lean` in Lean 4 and
`accord-verify-rust` in Rust) for one target.

| Target | Functions (private) | Machine code | Proof | Verdict |
|---|---|---|---|---|
| x86-64 (SysV AMD64) | 3 (2) | 3,158 B | 587 B | `shown` (both) |
| AArch64 (AAPCS64) | 3 (2) | 4,148 B | 667 B | `shown` (both) |

## Running

```sh
python3 examples/blake2s/test_blake2s.py
```

The test compiles and verifies both targets with both verifiers, checks
that single-byte code tampering and wrong-algorithm source changes are
refused, and on Linux or an Apple M series links the verified object and checks full
multi-block BLAKE2s hashing against RFC 7693 test vectors and randomized
inputs compared with Python's `hashlib.blake2s`.
