# ML-KEM-512, post-quantum key encapsulation (FIPS 203)

`mlkem512.ode` has key generation, encapsulation and decapsulation, with a contract that says of every output
byte what FIPS 203 says of it. The contract and the code stand in one file, the contract first, in the order of
the sections of the standard. The three functions are the standard's internal algorithms, 16, 17 and 18, which
take their randomness as arguments.

Three definitions show how near the contract is to the text of the standard:

```ode
spec fn mod_q(x: nat) -> u16 { u16(x % 3329) }

// n / d, rounded to the nearest whole number, a half upwards.
spec fn round_div(n: nat, d: nat) -> nat { (2 * n + d) / (2 * d) }

// Compress_d and Decompress_d of section 4.2.1, with m = 2^d.
spec fn compress(x: u16, m: nat) -> nat { round_div(m * x, 3329) % m }
```

The code divides nowhere: it multiplies and shifts, and both verifiers show that this gives the same numbers.

## What may show in the trace

The trace is the sequence of addresses of the instructions and of the memory that a run touches. Each contract
names all that it may depend on. FIPS 203 calls the seed of the matrix ρ, and publishes it in the public key; the
code that samples the matrix branches on it, as other implementations do.

| Function | Contract ID | What the trace may depend on |
| --- | --- | --- |
| `mlkem512_keygen(out ek_dk, d_seed, z_seed)` | `ff4nzhbokm4sqvcq6334j3a6zg3rgesgub7s2vqb6gqvjomwlr6q` | ρ, by `reveal rho_spec(d_seed)` |
| `mlkem512_encaps(out ct_ss, ek, m)` | `zwtlxh3ybvdfuw6357dwe6ieq2lmq2s3436uiivzqhgiz6kchkta` | `ek`, the public key |
| `mlkem512_decaps(out ss, dk, ct)` | `vz4xukarokol6llb3wriyh7frsxv7govwao22japcqm6mk4szr3q` | ρ, by `reveal dk[1536..1568]` |

## Size and speed

The code calls Keccak-f[1600] by its contract, `nrhn2y7x4wsvwkjspolehoetb2ugssmjt7q5zaqfvpavi7ropvhq`, so its
maker needs no implementation of it, and `accord link` adds one, such as [`examples/sha3`](../sha3/), without a new
proof. Each row gives the bytes of code without Keccak, the stack that the contract allows, and the least time of
200 calls on one x86-64 machine with `examples/sha3` linked in.

| Function | x86-64 | AArch64 | Stack | Time | OpenSSL 3.5.5 there |
| --- | --- | --- | --- | --- | --- |
| `mlkem512_keygen` | 11,853 B | 10,112 B | 12,288 B | 84 µs | 19 µs |
| `mlkem512_encaps` | 17,445 B | 15,096 B | 12,288 B | 116 µs | 16 µs |
| `mlkem512_decaps` | 19,696 B | 17,284 B | 14,336 B | 158 µs | 23 µs |

On an Apple M6 they take 54, 73 and 98 µs.

The code handles one coefficient at a time; vector instructions are where most of the difference lies.

## What is left to the caller

- The seeds: `d_seed`, `z_seed` and `m` have to be 32 fresh random bytes each.
- The checks of input of sections 7.2 and 7.3 (a public key whose coefficients are below 3329, a private key
  whose hash is right).
- SampleNTT ends after 280 rounds, the least that appendix B allows. Should they give fewer than 256 coefficients,
  which happens with a probability below 2⁻²⁶¹, the contract says that the others are 0.

## Running

```sh
python3 examples/mlkem512/test_mlkem512.py
```

The test proves all three functions for both machines, in a folder with no implementation of Keccak, links each
with one, and has both verifiers check the result. It changes one bit of the code, and four lines of the source,
and all of these are refused. On Linux or an Apple M series it runs the code and compares keys, ciphertexts and shared keys with those
of OpenSSL 4.1.1, also for a ciphertext that was changed.
