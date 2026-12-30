# Constant-time public-key hybrid encryption (`sealed_box`)

`sealed_box.ode` composes four cryptographic families across four layers purely
by Accord contract hashes (`extern "C" fn ... = "<52-char BLAKE3>"`) and a
content-addressed specification module (`use c = "<52-char BLAKE3>"`):

```text
seal_box / open_box   (Bob — proved before any supplier builds code)
  ├── x25519          (RFC 7748 Curve25519 ECDH)
  ├── hkdf_sha256     (RFC 5869 HKDF)
  │    └── hmac_sha256     (RFC 2104 HMAC)
  │         └── sha256_compress (FIPS 180-4 SHA-256)
  └── aead_seal / aead_open (RFC 8439 ChaCha20-Poly1305 AEAD)
       ├── chacha20_block  (RFC 8439 ChaCha20)
       └── poly1305_mac    (RFC 8439 Poly1305)
```

Bob proves `seal_box` (`jmq6eimf...`, 797 B x86-64 / 1,004 B AArch64, 840 B
proof) and `open_box` (`h3zgewwd...`, 797 B / 1,004 B, 889 B proof) in ~4–5 s
holding only `sealed_box.ode`, `crypto_specs.ode`, and the four `.acc` contract
files. `accord link` then joins all eight independently proved object files with no
re-proving, and Carol audits each complete 98-function / 101-function ELF object
in one `accord verify --contract <ID>` pass against both standalone verifiers
(`accord-verify-lean` in Lean 4 and `accord-verify-rust` in Rust). Neither private keys, shared
keys, derived keys, nonces, nor plaintext bytes may show in the execution trace
(`trace depends on nothing`, `stack(5120)`).

Both x86-64 and AArch64 targets satisfy the same canonical contracts:

- `seal_box` contract ID: `wuaim7a4fq4mxdax72kt5daiz5f57gbazu7ji6bjrp7prtfu3tza`
- `open_box` contract ID: `h2dezoh4udicsq2hwxufcsn3bxpip24etxm73bqqneg6oingj36a`
- Trace policy: `nothing`; stack bound: `5120` bytes; extensions needed: none

Each row below gives the total linked function count, linked machine-code size,
combined proof size, Rust audit time (`accord-verify-rust`), and verdict from both
verifiers for the complete 8-object linked ELF binary.

| Operation | Target | Functions | Linked code | Combined proof | `accord-verify-rust` audit | Verdict |
|---|---|---|---|---|---|---|
| `seal_box` | x86-64 (SysV AMD64) | 98 | 19,213 B | 113,503 B | 416 ms | `shown` (both) |
| `open_box` | x86-64 (SysV AMD64) | 101 | 19,617 B | 114,786 B | 420 ms | `shown` (both) |
| `seal_box` | AArch64 (AAPCS64) | 98 | 20,044 B | 115,332 B | 433 ms | `shown` (both) |
| `open_box` | AArch64 (AAPCS64) | 101 | 20,432 B | 116,780 B | 443 ms | `shown` (both) |

## Running

```sh
python3 examples/sealed_box/test_sealed_box.py
```

The test runs Bob's isolated proof before compiling any supplier, compiles all
seven suppliers independently, links all eight objects with no re-proving,
audits both final binaries on both verifiers (and checks single-byte `.text`
tamper refusal), and on Linux or an Apple M series executes end-to-end sealing, opening, RFC
reference verification, five single-bit forgery rejections (confirming `False`
and all-zero output), and five randomized sender/receiver roundtrips.
