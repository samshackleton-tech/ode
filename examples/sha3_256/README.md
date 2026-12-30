# SHA3-256 composed by contract hash (FIPS 202)

`sha3_256.ode` implements the full variable-length FIPS 202 SHA3-256 sponge
(`sha3_256(out digest: [32]u8, msg: []u8)` with 136-byte rate, `0x06`/`0x80`
domain padding, multi-block absorbing loop, and 32-byte squeeze) calling
Keccak-f[1600] solely by its 52-char Accord contract ID:

- SHA3-256 contract ID: `5mx3yduytc6wyqdefoo2pertum3rklogqjr5y3htr5f4pu4qo3jq`
- Exported C-ABI symbol: `accord_5mx3yduytc6wyqdefoo2pertum3rklogqjr5y3htr5f4pu4qo3jq`
- Required supplier contract ID (`keccak_f1600`): `nrhn2y7x4wsvwkjspolehoetb2ugssmjt7q5zaqfvpavi7ropvhq`
- Trace policy: `a1.len` (message length only; message bytes never show in the trace)
- Stack bound: `1792` bytes; processor extensions needed: none

Bob proves `sha3_256` against only
`nrhn2y7x4wsvwkjspolehoetb2ugssmjt7q5zaqfvpavi7ropvhq.acc` before Alice
compiles `examples/sha3/keccak_f1600.ode`. Carol then links both
proof-carrying objects via `accord link` with no re-proving and audits the
finished object with both standalone verifiers (`accord-verify-lean` in Lean 4 and
`accord-verify-rust` in Rust).

Each row below gives Bob's compiled caller size, Bob's embedded proof size,
the linked object size, and the verdict from both verifiers for one target.

| Target | Caller functions (private) | Caller code | Caller proof | Linked object | Verdict |
|---|---|---|---|---|---|
| x86-64 (SysV AMD64) | 8 (7) | 1,059 B | 5,473 B | 20,104 B | `shown` (both) |
| AArch64 (AAPCS64) | 8 (7) | 1,012 B | 5,759 B | 20,520 B | `shown` (both) |

## Running

```sh
python3 examples/sha3_256/test_sha3_256.py
```

The test proves Bob's caller before Alice's supplier, compiles Alice's
Keccak-f[1600], joins both objects with `accord link`, verifies the linked
binary with both verifiers on x86-64 and AArch64, checks single-byte code and
source tamper refusals, and on Linux or an Apple M series links and runs the C-ABI library against
official FIPS 202 SHA3-256 vectors and randomized lengths 0..1000 bytes
compared with `hashlib.sha3_256`.
