# RFC 7748 X25519

`x25519.ode` implements constant-time elliptic-curve Diffie-Hellman scalar
multiplication `x25519(out shared: [32]u8, scalar: [32]u8, u_in: [32]u8)` over
Curve25519 (`GF(2^255 - 19)`) with its functional specification (`x25519_spec`)
in the same file. Field arithmetic uses ten unsigned radix-`2^25.5` limbs
(`[10]u64`, zero `u128` or signed arithmetic), a stateless-swap constant-time
Montgomery ladder (`cswap40`), a Fermat addition chain (`z^(2^255 - 21)`), and
branchless canonical reduction modulo `2^255 - 19`. No branch or memory index
depends on any input (`trace depends on nothing`).

Both x86-64 and AArch64 targets satisfy the same canonical contract:

- Contract ID: `2z6xtvfer4rdt2zfwupuiwvmoyrb4privjf6totz7jkg2zk4w3pq`
- Exported C-ABI symbol: `accord_2z6xtvfer4rdt2zfwupuiwvmoyrb4privjf6totz7jkg2zk4w3pq`
- Trace policy: `nothing` (neither scalar nor point may show in the trace)
- Stack bound: `4096` bytes; processor extensions needed: none

Each row below gives the compiled code size, embedded proof size, Rust audit
time, and verdict from both standalone verifiers (`accord-verify-lean` in Lean 4 and
`accord-verify-rust` in Rust) for one target.

| Target | Functions (private) | Machine code | Proof | `accord-verify-rust` audit | Verdict |
|---|---|---|---|---|---|
| x86-64 (SysV AMD64) | 47 (46) | 9,126 B | 68,082 B | 251 ms | `shown` (both) |
| AArch64 (AAPCS64) | 47 (46) | 9,192 B | 68,491 B | 266 ms | `shown` (both) |

## Running

```sh
python3 examples/x25519/test_x25519.py
```

The test compiles and verifies both targets with both verifiers, checks that
single-byte machine-code tampering and mutated `a24`/clamping/swap variants are
refused, and on Linux or an Apple M series links the verified object and runs all RFC 7748 §5.2 test
vectors (including 1,000 iterated multiplications), §6.1 Alice-Bob key
exchange, 12 low-order / non-canonical curve points, and 20 randomized
Diffie-Hellman exchanges.
