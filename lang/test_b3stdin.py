#!/usr/bin/env python3
"""Tests for the proof-carrying BLAKE3 stdin-to-stdout libraries and executables."""
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
for d in ("lang", "proof-core", "core", "arm64", "kcheck"):
    p = str(ROOT / d)
    if p not in sys.path:
        sys.path.insert(0, p)

import ode
import ode_audit
import ode_canon

ALICE_B3 = str(ROOT / "examples" / "b3stdin" / "alice_blake3.ode")
BOB_HEX = str(ROOT / "examples" / "b3stdin" / "bob_hex.ode")
VECTORS = ROOT / "reference" / "blake3-servil" / "test_vectors" / "test_vectors.json"
STD_STORES = [str(ROOT / "std")]


class TestB3StdinLibraries(unittest.TestCase):
    def test_01_specs_match_official_blake3_vectors_up_to_1024(self):
        """Canonical specs of `blake3_one_chunk` and `hex64_nl` match all 17 official BLAKE3
        test vectors of length <= 1024 bytes, producing exact 64-char lowercase hex + newline."""
        c_b3 = ode_canon.canonicalize_file(ALICE_B3, contract_name="blake3_one_chunk", target="arm64", stores=STD_STORES)
        c_hex = ode_canon.canonicalize_file(BOB_HEX, contract_name="hex64_nl", target="arm64", stores=STD_STORES)
        sp_b3 = ode.Spec(ode_canon.bind_symbol(c_b3["canonical"], "blake3_one_chunk"))
        sp_hex = ode.Spec(ode_canon.bind_symbol(c_hex["canonical"], "hex64_nl"))
        A = ode.Numbers()
        with open(VECTORS, encoding="utf-8") as f:
            cases = [c for c in json.load(f)["cases"] if c["input_len"] <= 1024]
        self.assertEqual(len(cases), 17)
        b3_fn = c_b3["alias_map"]["b3_one_chunk"]
        hex_fn = next(v for k, v in c_hex["alias_map"].items() if k.startswith("__ode2_seq_hex64_nl"))
        for case in cases:
            n = case["input_len"]
            msg = [i % 251 for i in range(n)]
            digest_bytes = A.bytes_of(sp_b3.call(A, b3_fn, msg))
            hex_out = bytes(sp_hex.call(A, hex_fn, digest_bytes))
            want = (case["hash"][:64] + "\n").encode("ascii")
            self.assertEqual(hex_out, want, f"BLAKE3 vector mismatch at len={n}")

    def test_02_alice_blake3_and_bob_hex_dual_isa_dual_verified(self):
        """Alice's `blake3_one_chunk` and Bob's `hex64_nl` pack and verify as `shown` under
        both Lean and Rust verifiers on both x86-64 and AArch64."""
        vmode = "both"
        hex_cids = {}
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch), tempfile.TemporaryDirectory(prefix="ode_b3lib_") as td:
                b3_o = os.path.join(td, f"alice_b3_{arch}.o")
                hex_o = os.path.join(td, f"bob_hex_{arch}.o")
                r_b3 = ode_audit.pack_verified(
                    ALICE_B3, b3_o, fn_name="blake3_one_chunk",
                    target=arch, stores=STD_STORES, verifier=vmode,
                )
                self.assertEqual(r_b3["verdict"], "shown", r_b3)
                r_hex = ode_audit.pack_verified(
                    BOB_HEX, hex_o, fn_name="hex64_nl",
                    target=arch, stores=STD_STORES, verifier=vmode,
                )
                self.assertEqual(r_hex["verdict"], "shown", r_hex)
                hex_cids[arch] = r_hex["contract_b32"]
        self.assertEqual(hex_cids["x86_64"], hex_cids["arm64"])


if __name__ == "__main__":
    unittest.main()
