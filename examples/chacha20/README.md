# RFC 8439 ChaCha20 block function

`chacha20.ode` implements the RFC 8439 ChaCha20 block function (`chacha20_block`) as an ordinary 10-iteration loop over double-rounds on a `[16]u32` state array:

```ode
for i in 0..10 invariant x == rounds(setup(key, count, nonce), i) {
    double(x)
}
```

Both verifiers (`accord-verify-lean` and `accord-verify-rust`) check the compiled x86-64 and AArch64 object bytes against the canonical contract `cz3g7ut5erqzkfdccljirggx7olo64u5odguv5jhtl6qygjsbmiq` — including that the execution trace does not depend on the key, nonce, or state words.

## Check and run

From the repository root (after building both verifiers):

```sh
./ode check examples/chacha20/chacha20.ode --fn chacha20_block --target x86_64
./ode check examples/chacha20/chacha20.ode --fn chacha20_block --target arm64
python3 examples/chacha20/test_chacha20.py
```

`test_chacha20.py` verifies both targets against that single contract ID with both verifiers, checks that flipping a byte in `.text` or tampering with the source (nine double-rounds instead of ten, or a rotation changed by one bit) is refused, and on Linux or an Apple M series links the verified object into a shared library and executes it against the RFC 8439 Section 2.3.2 and 2.4.2 test vectors plus 20 randomized inputs.
