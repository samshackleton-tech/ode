# FIPS 180-4 SHA-256 block compression

`sha256.ode` implements the FIPS 180-4 SHA-256 block compression function (`sha256_compress`) on an 8-word chaining state (`mut h: [8]u32`) and one 64-byte big-endian block (`block: [64]u8`). The 16-word rolling message schedule advances in place in a 16-iteration loop (`advance16`) between four 16-round quarters:

```ode
for i in 0..16 invariant w == window_at(old(w), i) {
    do_shift(w)
}
```

Both verifiers (`accord-verify-lean` and `accord-verify-rust`) check the compiled x86-64 and AArch64 object bytes against the canonical contract `y2r6bhp2j4n7swgbrtqpaqavbsfntwc3utheq33derraifim6b6q` — including that the execution trace does not depend on the chaining state or message block bytes.

## Check and run

From the repository root (after building both verifiers):

```sh
./ode check examples/sha256/sha256.ode --fn sha256_compress --target x86_64
./ode check examples/sha256/sha256.ode --fn sha256_compress --target arm64
python3 examples/sha256/test_sha256.py
```

`test_sha256.py` verifies both targets against that single contract ID with both verifiers, checks that flipping a byte in `.text` or tampering with the source (a round constant off by one, a rotation off by one, or fifteen schedule shifts instead of sixteen) is refused, and on Linux or an Apple M series links the verified object into a shared library and executes it against `hashlib.sha256` on FIPS 180-4 single-block and multi-block test vectors plus 20 randomized inputs.
