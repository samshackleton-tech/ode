# Reference material from BLAKE3-Servil

Official BLAKE3 test vectors used to compare verified BLAKE3 examples against the standard specification. Nothing here is Ode's own, and no verification loads any of it.

| file | from | used by |
|---|---|---|
| `test_vectors/test_vectors.json` | the official BLAKE3 test vectors | `examples/b3stdin/fast/test_b3stdin_fast.py`, `lang/test_b3stdin.py`, `lang/test_b3stdin_exec.py`, `lang/test_delivered.py` |

Taken unchanged from `samshackleton-tech/BLAKE3` at commit `dca7275f6c4817b7ebe0a985fd7024b6f7aea17f`.
BLAKE3-Servil's licence applies to them: CC0-1.0, or Apache-2.0, or Apache-2.0 with LLVM exception, at the
user's choice (`LICENSE_CC0`, `LICENSE_A2`, `LICENSE_A2LLVM` here).
