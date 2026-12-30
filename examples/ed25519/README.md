# RFC 8032 Ed25519 Digital Signatures

This example implements constant-time RFC 8032 Ed25519 key derivation, signing, and verification in `ed25519.ode`, composed purely by Accord contract hash with `examples/sha512/sha512.ode`.

All three operations avoid lookup tables, signed arithmetic, `u128` intrinsics, and branches on key, nonce, signature, or message bytes:

- **Field arithmetic (`GF(2^255 - 19)`):** 10 radix-`2^(25.5)` limbs (`[10]u64`) with canonical reduction (`fe_to_bytes`), fixed addition-chain inversion (`fe_invert`), and `z^((p - 5) / 8)` for RFC 8032 Section 5.1.3 square-root decompression.
- **Curve arithmetic (twisted Edwards `-x^2 + y^2 = 1 + d*x^2*y^2`):** complete extended coordinates (`[40]u64` for `(X, Y, Z, T)`) and a constant-time 256-bit double-and-add scalar ladder (`select` / `cmov` / `csel`).
- **Scalar arithmetic modulo `L = 2^252 + 27742317777372353535851937790883648493`:** eight 32-bit limbs (`[8]u64`) with branchless bit-serial reduction (`sc_reduce64`, `sc_reduce32`), multiply-add (`sc_muladd`), and strict canonical check `S < L` (`sc_is_canonical`) to reject malleable signatures.
- **SHA-512 composition:** `ed25519.ode` imports only the specification file `sha512_spec.ode` (`use s512 = "lyckysqv..."`) and declares `extern "C" fn sha512_compress = "pvhc5sj6..."`. Bob proves all three operations without Alice's SHA-512 code; `accord link` joins each object with `sha512.o` with no re-proving.

## Operations and Contracts

The table below lists each exported function, its 52-character BLAKE3-256 contract ID, what may show in its execution trace, its stack bound, and its linked library size on AArch64 (`shown` on both `accord-verify-lean` and `accord-verify-rust`).

| Function | Contract ID | Trace policy | Stack | Linked AArch64 size |
| --- | --- | --- | --- | --- |
| `ed25519_pubkey(out pk, seed)` | `e64iyqvxao5kvd44ux7sdrzn47j7mlwsvq3ucwgqjjfbp3n46lqq` | `nothing` | 5,120 B | 73 fns, 16,080 B code, 77,820 B proof |
| `ed25519_sign(out sig, seed, msg)` | `q7perw6ss4eiwoal4mpozjxg5ubnuj56hmb2tyc3qlkxdz4q6wyq` | `a2.len` | 5,120 B | 97 fns, 20,972 B code, 103,570 B proof |
| `ed25519_verify(pk, msg, sig) -> bool` | `36lwzgpf6zvmubzr3ydmrosti7hu4u3vom7o2vdta6gby7cazgha` | `a1.len` | 6,144 B | 108 fns, 23,508 B code, 131,863 B proof |

## Running the Suite

```sh
python3 examples/ed25519/test_ed25519.py
```

The test builds Alice's `sha512_compress`, proves all three Ed25519 operations in an isolated directory containing no SHA-512 implementation (`conditional`), links and audits each library on x86-64 and AArch64 with both verifiers (`shown`), checks single-byte `.text` and source tampering refusal, and on Linux or an Apple M series runs the linked machine code against official RFC 8032 Section 7.1 vectors (TEST 1–3, SHA(abc), and a 1,023-byte 9-block message on the TEST 1024 keypair), `S + L` malleability rejection, non-canonical encoding checks (`y = p`, `x = 0` with sign bit 1, off-curve points), and randomized multi-block roundtrips.
