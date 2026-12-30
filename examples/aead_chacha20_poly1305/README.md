# ChaCha20-Poly1305 AEAD composed from two suppliers by contract hash (RFC 8439)

`aead_chacha20_poly1305.ode` implements RFC 8439 Section 2.8
`AEAD_CHACHA20_POLY1305` (`aead_seal` and constant-time `aead_open`) by
hash-addressed composition from two independent cryptographic suppliers:

1. Bob proves `aead_seal` and `aead_open` against only two contract hashes:
   - ChaCha20 block function: `jh6uhkz7eu4v2fc35c2t6g4mfskwtafksss4sswtdr7smlfisqwa` (`examples/chacha20/chacha20.ode`)
   - Poly1305 one-time authenticator: `bbmkkmukifszdak65dl743ydsg3a33cja7fa34frtx2uqhmzrmwa` (`examples/poly1305/poly1305.ode`)
   Neither supplier's compiled code need exist when Bob proves the AEAD layer.
2. Each supplier independently compiles and proves its own object.
3. `accord link` joins all three proof-carrying objects with no re-proving into
   one self-contained object, audited `shown` with zero remaining
   requirements by both standalone verifiers (`accord-verify-lean` in Lean 4 and
   `accord-verify-rust` in Rust).

Both x86-64 and AArch64 satisfy the same canonical contracts, with zero
`reveal` clauses (no branch or memory index depends on key, nonce,
associated data, ciphertext, plaintext, or tag comparison outcome):

- `aead_seal(out pkt: [130]u8, key: [8]u32, nonce: [3]u32, aad: [12]u8, pt: [114]u8)`:
  `3kra455ba6snzx5yafkhpv5evocgsugu2qukpgn5y7eueoa7fuia`
- `aead_open(out pt: [114]u8, key: [8]u32, nonce: [3]u32, aad: [12]u8, pkt: [130]u8) -> bool`:
  `enfiwciikgirancnoaalnic2ysnvkwh2qnknigcv6zftgvxe6b7a`
  (returns `true` iff the Poly1305 tag matches, and branchlessly zeroes all
  114 output bytes otherwise)
- Stack bound: `1024` bytes; processor extensions needed: none

Each row below lists Bob's pre-delivery object (conditional on both the
ChaCha20 and Poly1305 contracts) and the linked object combining Bob's
functions with ChaCha20 (2 functions) and Poly1305 (8 functions), checked
by both `accord-verify-lean` and `accord-verify-rust`.

| Function | Target | Bob fns / code / proof | Linked fns | Linked code / proof | Verdict |
|---|---|---|---|---|---|
| `aead_seal` | x86-64 (SysV AMD64) | 8 / 860 B / 6,572 B | 18 | 3,511 B / 29,130 B | `shown` (both) |
| `aead_seal` | AArch64 (AAPCS64) | 8 / 884 B / 6,666 B | 18 | 3,832 B / 29,612 B | `shown` (both) |
| `aead_open` | x86-64 (SysV AMD64) | 11 / 1,264 B / 7,723 B | 21 | 3,915 B / 30,287 B | `shown` (both) |
| `aead_open` | AArch64 (AAPCS64) | 11 / 1,272 B / 7,982 B | 21 | 4,220 B / 30,934 B | `shown` (both) |

## Running

```sh
python3 examples/aead_chacha20_poly1305/test_aead_chacha20_poly1305.py
```

The test proves Bob's objects before either supplier compiles code, links
all three objects on x86-64 and AArch64, verifies both composed objects
with both verifiers, checks single-byte `.text` tampering and wrong-algorithm
source mutations, and on Linux or an Apple M series links the composed objects and checks the
official RFC 8439 Section 2.8.2 test vector, forgery rejection (zeroed
plaintext on any AAD, ciphertext, or tag bit flip), and 32 randomized
seal/open roundtrips against an independent Python RFC 8439 reference.
