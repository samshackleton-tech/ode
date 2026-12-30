"""The specification of BLAKE3 in Lean, and the proofs that two others give the same hash: `Blake3Words.digest`, which the proofs about our programs use, and the
one with which `accord-verify-lean` finds the ID of a contract.

    python3 examples/blake3/test_blake3.py

Build `accord-verify-lean`'s Lean modules first. (`receipt.compiled` has the kernel of Lean check each file twice.)
"""
import json
from pathlib import Path
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / "lang"), str(ROOT / "examples")]
import ode_canon
import receipt

SPECIFICATION = "bulwe3db2425wecilbkf4xp4sydxattswctlqjhbefjfjr25wgbq"       # of `c2sp/BLAKE3/Blake3.lean` in BLAKE3-Servil
VECTORS = ROOT / "reference" / "blake3-servil" / "test_vectors" / "test_vectors.json"


class TestBlake3(unittest.TestCase):
    def test_the_specification_is_taken_unchanged(self):
        self.assertEqual(ode_canon.blake3_b32((HERE / "Blake3Spec.lean").read_bytes()), SPECIFICATION)

    def test_the_theorems_and_the_published_vectors(self):
        cases = [c for c in json.loads(VECTORS.read_text(encoding="utf-8"))["cases"] if c["input_len"] <= 8192]
        self.assertGreater(len(cases), 20)
        with tempfile.TemporaryDirectory(prefix="blake3_") as tmp:
            ask = Path(tmp) / "Ask.lean"
            ask.write_text("import VerifierBlake3\n#print axioms Specified.blake3_eq\n#print axioms VerifierBlake3.hash_eq\n" +
                           "".join(f"#eval Specified.blake3 ((List.range {c['input_len']}).map (· % 251))\n" for c in cases), encoding="utf-8")
            r = receipt._lean(ask, path=receipt.compiled(ask))
        words, verifier, *hashes = r.stdout.replace("\n ", "").splitlines()
        rests = "' depends on axioms: [propext, Classical.choice, Quot.sound]"
        self.assertEqual((r.returncode, words, verifier), (0, "'Specified.blake3_eq" + rests, "'VerifierBlake3.hash_eq" + rests), r.stdout[-2000:])
        self.assertEqual([bytes(json.loads(h)).hex() for h in hashes], [c["hash"][:64] for c in cases])


if __name__ == "__main__":
    unittest.main()
