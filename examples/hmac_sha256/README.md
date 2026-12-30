# HMAC-SHA256 composed by contract hash (RFC 2104 / RFC 4231)

`hmac_sha256.ode` implements RFC 2104 HMAC-SHA256 (`hmac_sha256(out mac, key, msg)`)
by hash-addressed composition with FIPS 180-4 SHA-256 block compression
(`examples/sha256/sha256.ode`). Bob proves `hmac_sha256` against only the
SHA-256 compression contract hash (`y2r6bhp2j4n7swgbrtqpaqavbsfntwc3utheq33derraifim6b6q`)
before Alice compiles or delivers any SHA-256 code. Once Alice delivers
her object, `accord link` joins the two proof-carrying objects with no
re-proving, and both verifiers audit the composed object against the
HMAC-SHA256 contract.

Both x86-64 and AArch64 targets satisfy the same canonical contract:

- Contract ID: `5tsznpj7vtlyynchlwkvloo2qq6k56mmak74dicyoiygkv7eavbq`
- Required external contract: `y2r6bhp2j4n7swgbrtqpaqavbsfntwc3utheq33derraifim6b6q` (`sha256_compress`)
- Trace policy: `reveal key.len, msg.len` (no branch or memory index depends on key or message bytes)
- Stack bound: `768` bytes; processor extensions needed: none

Each row below reports Bob's pre-delivery object (conditional on the
SHA-256 contract) and the linked object combining Bob's 17 functions with
Alice's 9 SHA-256 functions, checked by both standalone verifiers
(`accord-verify-lean` in Lean 4 and `accord-verify-rust` in Rust).

| Target | Bob code / proof | Linked functions | Linked code / proof | Verdict |
|---|---|---|---|---|
| x86-64 (SysV AMD64) | 2,755 B / 11,192 B | 26 | 5,283 B / 13,674 B | `shown` (both) |
| AArch64 (AAPCS64) | 2,884 B / 11,654 B | 26 | 5,572 B / 14,452 B | `shown` (both) |

## Running

```sh
python3 examples/hmac_sha256/test_hmac_sha256.py
```

The test proves Bob's object before Alice compiles SHA-256, links both
objects on x86-64 and AArch64, verifies the composed object with both
verifiers, checks single-byte `.text` and source tampering refusals, and
on Linux or an Apple M series links the composed object and checks all 7 RFC 4231 test vectors
plus an 81-case key/message length grid against Python's `hmac` and
`hashlib.sha256`.
