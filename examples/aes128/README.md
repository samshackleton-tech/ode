# FIPS 197 AES-128 (Bitsliced, Table-Free)

`aes128.ode` implements constant-time FIPS 197 AES-128 block encryption
`aes128_encrypt(out ct: [16]u8, key: [16]u8, pt: [16]u8)` together with its
functional specification (`aes128_encrypt_spec`) in the same file. Both
`SubBytes` and the on-the-fly key schedule evaluate the Boyar-Peralta (2010)
115-gate algebraic AES S-box circuit over eight 16-bit bit-planes (`[8]u64`,
one bit per state byte in column-major order). The binary contains zero S-box
lookup tables, zero branches, and zero input-dependent memory accesses
(`trace depends on nothing`).

Both x86-64 and AArch64 targets satisfy the same canonical contract:

- Contract ID: `ydccbxtnmzooaixndrr7f4jvvxu3wxb4lmjzf6lxdpdon2vnc2sq`
- Exported C-ABI symbol: `accord_ydccbxtnmzooaixndrr7f4jvvxu3wxb4lmjzf6lxdpdon2vnc2sq`
- Trace policy: `nothing` (neither key nor plaintext may show in the trace)
- Stack bound: `2048` bytes; processor extensions needed: none

Each row below gives the compiled code size, embedded proof size, Rust audit
time, and verdict from both standalone verifiers (`accord-verify-lean` in Lean 4 and
`accord-verify-rust` in Rust) for one target.

| Target | Functions (private) | Machine code | Proof | `accord-verify-rust` audit | Verdict |
|---|---|---|---|---|---|
| x86-64 (SysV AMD64) | 51 (50) | 11,618 B | 149,642 B | 388 ms | `shown` (both) |
| AArch64 (AAPCS64) | 51 (50) | 13,264 B | 152,226 B | 421 ms | `shown` (both) |

## Running

```sh
python3 examples/aes128/test_aes128.py
```

The test compiles and verifies both targets with both verifiers, checks that
single-byte machine-code tampering and mutated round-constant, S-box, and
`MixColumns` variants are refused, and on Linux or an Apple M series links the verified object and
runs FIPS 197 Appendix B, Appendix C.1, NIST SP 800-38A Section F.1.1
(ECB-AES128), and 50 randomized `(key, plaintext)` pairs checked against an
independent pure-Python FIPS 197 reference.
