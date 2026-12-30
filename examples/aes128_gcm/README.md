# NIST SP 800-38D AES-128-GCM (Constant-Time, Table-Free)

`aes128_gcm.ode` implements variable-length NIST SP 800-38D AES-128-GCM
authenticated encryption (`aes128_gcm_seal`) and constant-time authenticated
decryption (`aes128_gcm_open`) composed purely by Accord contract hash with
[`examples/aes128/aes128.ode`](../aes128/).

- **Independent composition.** Bob imports the AES-128 mathematical
  specification by file hash (`use a = "axkoo2os..."`, `aes128_spec.ode`) and
  declares `extern "C" fn aes128_encrypt = "ydccbxtn..."` against only the
  canonical `.acc` contract (`ydccbxtn...acc`). Bob proves both `aes128_gcm_seal`
  and `aes128_gcm_open` in isolation (`verdict == "conditional"`) before Alice
  compiles any AES-128 code. `accord link` joins Bob's object and Alice's object
  with no re-proving into one self-contained 70-function library audited by
  Carol (`verdict == "shown"` on both verifiers).
- **Table-free, branchless cryptography.** GHASH evaluates `GF(2^128)`
  multiplication with a constant-time shift-register circuit (`select` /
  `cmov`/`csel`, zero lookup tables, zero input-dependent branches). On tag
  mismatch, `aes128_gcm_open` returns `false` and zeroes every plaintext byte
  branchlessly. Only input lengths (`aad_pt.len` and `aad_len`) may show in
  the trace; keys, IVs, AAD bytes, plaintext bytes, ciphertext bytes, and tags
  never show in the trace.

Both x86-64 and AArch64 targets satisfy identical canonical contracts:

- `aes128_gcm_seal` Contract ID: `frm45wielamwy6yy4d6rytwsyq3muvroqjou37hveai66fqsqmra`
- `aes128_gcm_open` Contract ID: `vwnqawimbnuehwgy4itrvxwbficdl7ied3hxqcmq7mqaxnjhbgjq`
- Supplier `aes128_encrypt` Contract ID: `ydccbxtnmzooaixndrr7f4jvvxu3wxb4lmjzf6lxdpdon2vnc2sq`
- Trace policy: `a3.len, a4` (only `aad_pt.len` / `aad_pkt.len` and `aad_len`)
- Stack bound: `3072` bytes; processor extensions needed: none

Each row below gives the function count, machine-code size, embedded proof
size, `accord-verify-rust` Rust audit time, and verdict from both standalone verifiers
(`accord-verify-lean` in Lean 4 and `accord-verify-rust` in Rust) for Bob's standalone object
and for the final linked library.

| Artifact | Target | Functions | Machine code | Proof | `accord-verify-rust` audit | Verdict |
|---|---|---|---|---|---|---|
| Bob `aes128_gcm_seal` | x86-64 | 19 | 3,815 B | 38,411 B | — | `conditional` (both) |
| Bob `aes128_gcm_seal` | AArch64 | 19 | 3,772 B | 31,263 B | — | `conditional` (both) |
| Bob `aes128_gcm_open` | x86-64 | 19 | 4,319 B | 48,427 B | — | `conditional` (both) |
| Bob `aes128_gcm_open` | AArch64 | 19 | 4,164 B | 38,499 B | — | `conditional` (both) |
| Linked `aes128_gcm_seal` | x86-64 | 70 | 15,433 B | 187,870 B | 427 ms | `shown` (both) |
| Linked `aes128_gcm_seal` | AArch64 | 70 | 17,036 B | 183,306 B | 446 ms | `shown` (both) |
| Linked `aes128_gcm_open` | x86-64 | 70 | 15,937 B | 197,886 B | 445 ms | `shown` (both) |
| Linked `aes128_gcm_open` | AArch64 | 70 | 17,428 B | 190,542 B | 473 ms | `shown` (both) |

## Running

```sh
python3 examples/aes128_gcm/test_aes128_gcm.py
```

The test proves Bob's objects in isolation without Alice's AES-128 source,
compiles Alice's `aes128_encrypt`, links both objects with no re-proving,
audits the linked libraries on both targets with both verifiers, checks that
single-byte `.text` edits and mutated GHASH / `J0` / forgery-zeroing variants
are refused, and on Linux or an Apple M series executes official NIST SP 800-38D Test Cases 1–4,
single-bit forgery rejection (all-zero plaintext), and 30 randomized
variable-length roundtrips against an independent pure-Python reference.
