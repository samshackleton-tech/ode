# Poly1305 one-time authenticator (RFC 8439)

`poly1305.ode` implements the RFC 8439 Section 2.5 Poly1305 MAC
`poly1305_mac(out tag, key, msg)` using the radix-2²⁶ five-limb
representation (Poly1305-donna) with its functional specification
(`poly1305_spec`) in the same file. Every block step and the final
conditional reduction modulo 2¹³⁰ − 5 execute branchlessly (`select`) on
message and key bytes; only the message length may show in the trace
(`reveal msg.len`).

Both x86-64 and AArch64 targets satisfy the same canonical contract:

- Contract ID: `ebiqfuj3hcjoelqj46v66vvs4yuagdhllqjx5hudayd7vlnplgia`
- Exported C-ABI symbol: `accord_ebiqfuj3hcjoelqj46v66vvs4yuagdhllqjx5hudayd7vlnplgia`
- Trace policy: `reveal msg.len` (no branch or memory index depends on key or message bytes)
- Stack bound: `384` bytes; processor extensions needed: none

Each row below gives the compiled machine-code size, embedded proof size,
and verdict from both standalone verifiers (`accord-verify-lean` in Lean 4 and
`accord-verify-rust` in Rust) for one target.

| Target | Functions (private) | Machine code | Proof | Verdict |
|---|---|---|---|---|
| x86-64 (SysV AMD64) | 8 (7) | 1,761 B | 44,092 B | `shown` (both) |
| AArch64 (AAPCS64) | 8 (7) | 1,772 B | 44,590 B | `shown` (both) |

## Running

```sh
python3 examples/poly1305/test_poly1305.py
```

The test compiles and verifies both targets with both verifiers, checks
that single-byte `.text` tampering and wrong-algorithm source changes
(clamp mask, high bit, final reduction constant) are refused, and on
Linux links the verified object and executes it against the RFC 8439
Section 2.5.2 test vector plus edge and randomized inputs across empty,
partial, exact-block, and multi-block lengths.
