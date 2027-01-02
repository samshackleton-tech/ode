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
import accord1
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

    def test_accord_blake3_theorems_and_bundles(self):
        """AccordBlake3.lean connects Accord 1 BLAKE3 definitions and verified object files directly to Blake3Spec.lean."""
        acc_dir = HERE / "accord"
        with tempfile.TemporaryDirectory(prefix="accord_b3_") as tmp:
            for name in ("compress_in_place_avx512", "compress_xof_avx512", "compress_blocks_avx512"):
                (Path(tmp) / f"{name}.bundle").write_text(
                    accord1.bundle((acc_dir / f"{name}.acc").read_text(encoding="utf-8")), encoding="utf-8"
                )
            ask = Path(tmp) / "Ask.lean"
            theorems = [
                "AccordBlake3.compress_xof_has",
                "AccordBlake3.compress_cv_has",
                "AccordBlake3.chain_chunk_has",
                "AccordBlake3.compress_in_place_verified",
                "AccordBlake3.compress_xof_verified",
                "AccordBlake3.compress_blocks_verified",
            ]
            ask.write_text(
                "import AccordBlake3\nopen Accord AccordBlake3\n"
                + "".join(f"#print axioms {t}\n" for t in theorems)
                + """
def defEq (a b : Definition) : Bool :=
  a.params == b.params && a.body == b.body && a.names == b.names && a.requires == b.requires
def procEq (a b : Procedure) : Bool :=
  a.takes == b.takes && a.returns == b.returns && a.requires == b.requires &&
  a.mayChange == b.mayChange && a.shared == b.shared && a.mayReveal == b.mayReveal &&
  a.stack == b.stack && a.needs == b.needs && a.leavesOpen == b.leavesOpen &&
  a.ensures == b.ensures && a.names == b.names
def checkBundle (txt : String) (wantId : String) (wantP : Procedure) (wantDs : List Definition) : Bool :=
  match Accord.readBundle txt.toUTF8 with
  | .ok (id, p, ds) => id == wantId && procEq p wantP && ds.length == wantDs.length && (ds.zip wantDs).all (fun (a, b) => defEq a b)
  | .error _ => false
#eval checkBundle (include_str "compress_in_place_avx512.bundle") "ospsqqk7qbb425rmc4rmywczjn3fr3gx5ekjewi426bxncb2w4mq" (compressInPlaceProc ["avx", "avx512"] 5) [roundDef 3, rotr32Def, le32Def, gDef 1, permuteDef, compressCvDef 2 0 4]
#eval checkBundle (include_str "compress_xof_avx512.bundle") "ysxcqv7kb6fj3thvmzi3t6udxfsg3m3j7akurlxjbzy72cntzu2q" (compressXofProc ["avx", "avx512"] 3) [roundDef 4, rotr32Def, le32Def, compressXofDef 2 0 5, gDef 1, permuteDef]
#eval checkBundle (include_str "compress_blocks_avx512.bundle") "rnkgvdmyq7naaxfjxonpjeoduhd6sdf7ywfhery47x543zm2dxxq" (compressBlocksProc ["avx", "avx512"] 6) [roundDef 3, rotr32Def, le32Def, gDef 1, permuteDef, compressCvDef 2 0 4, chainChunkDef 5 6]
""",
                encoding="utf-8",
            )
            r = receipt._lean(ask, path=receipt.compiled(ask))
        self.assertEqual(r.returncode, 0, r.stdout[-2000:] + r.stderr[-2000:])
        lines = r.stdout.replace("\n ", "").splitlines()
        rests = "' depends on axioms: [propext, Classical.choice, Quot.sound]"
        self.assertEqual(lines, [f"'{t}{rests}" for t in theorems] + ["true", "true", "true"])


if __name__ == "__main__":
    unittest.main()
