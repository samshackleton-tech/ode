# HKDF-SHA256 composed across three layers by contract hash (RFC 5869)

`hkdf_sha256.ode` implements RFC 5869 HKDF-SHA256 (`hkdf_extract`,
`hkdf_sha256`, and `hkdf_expand_label32`) by hash-addressed composition
with RFC 2104 HMAC-SHA256 (`examples/hmac_sha256/hmac_sha256.ode`), which
itself composes by contract hash with FIPS 180-4 SHA-256 block compression
(`examples/sha256/sha256.ode`).

Three independent parties need share only contract hashes:

1. Bob proves HKDF-SHA256 against only the HMAC-SHA256 contract hash
   (`5tsznpj7vtlyynchlwkvloo2qq6k56mmak74dicyoiygkv7eavbq`) before either
   the HMAC-SHA256 or SHA-256 object exists.
2. Middle Alice independently proves HMAC-SHA256 against only the SHA-256
   compression contract hash
   (`y2r6bhp2j4n7swgbrtqpaqavbsfntwc3utheq33derraifim6b6q`).
3. Leaf Alice independently proves SHA-256 block compression.
4. `accord link` joins all three proof-carrying objects with no re-proving
   into one self-contained object, audited `shown` with zero remaining
   requirements by both standalone verifiers (`accord-verify-lean` in Lean 4 and
   `accord-verify-rust` in Rust).

Both x86-64 and AArch64 satisfy the same canonical contracts:

- `hkdf_extract(out prk: [32]u8, salt: []u8, ikm: []u8)`:
  `wbp6shsdvbqt7v5wmysaytajbtduaakkghywwwki67d5qnhbicja`
  (`reveal salt.len, ikm.len`; RFC 5869 Section 2.2)
- `hkdf_sha256(out okm: [64]u8, salt: []u8, ikm: []u8)`:
  `4n7akyaiwonzop2flnlcapz3nwqvrzq6l66bqxmph56dxfwn2eeq`
  (`reveal salt.len, ikm.len`; Extract plus two-block Expand with empty info)
- `hkdf_expand_label32(out okm: [96]u8, prk: [32]u8, info: [32]u8)`:
  `4yjodphumhkdv7ytdkv2fng4h72vbthqg4i373nd7itrhpuac4vq`
  (no `reveal` clauses; three-block Expand with a 32-byte label)
- Required external contract:
  `5tsznpj7vtlyynchlwkvloo2qq6k56mmak74dicyoiygkv7eavbq` (`hmac_sha256`)
- Stack bound: `1024` bytes; processor extensions needed: none

Each row below lists Bob's pre-delivery object (conditional on the
HMAC-SHA256 contract) and the three-layer linked object combining Bob's
functions with HMAC-SHA256 (17 functions) and SHA-256 (9 functions),
verified `shown` by both `accord-verify-lean` and `accord-verify-rust`.

| Function | Target | Bob fns / code / proof | Linked fns | Linked code / proof | Verdict |
|---|---|---|---|---|---|
| `hkdf_extract` | x86-64 (SysV AMD64) | 3 / 424 B / 876 B | 29 | 5,519 B / 14,470 B | `shown` (both) |
| `hkdf_extract` | AArch64 (AAPCS64) | 3 / 352 B / 931 B | 29 | 5,772 B / 15,303 B | `shown` (both) |
| `hkdf_sha256` | x86-64 (SysV AMD64) | 6 / 684 B / 3,098 B | 32 | 5,779 B / 16,700 B | `shown` (both) |
| `hkdf_sha256` | AArch64 (AAPCS64) | 6 / 596 B / 3,258 B | 32 | 6,016 B / 17,638 B | `shown` (both) |
| `hkdf_expand_label32` | x86-64 (SysV AMD64) | 4 / 474 B / 4,626 B | 30 | 5,569 B / 18,224 B | `shown` (both) |
| `hkdf_expand_label32` | AArch64 (AAPCS64) | 4 / 464 B / 4,683 B | 30 | 5,884 B / 19,059 B | `shown` (both) |

## Running

```sh
python3 examples/hkdf_sha256/test_hkdf_sha256.py
```

The test proves Bob's objects before HMAC-SHA256 or SHA-256 are compiled,
links all three layers on x86-64 and AArch64, verifies every composed
object with both verifiers, checks `ode check`, single-byte `.text`
tampering, and source-mutation refusals, and on Linux or an Apple M series links the composed
objects and checks all three RFC 5869 Appendix A test vectors plus
randomized length grids against Python's `hmac` and `hashlib.sha256`.
