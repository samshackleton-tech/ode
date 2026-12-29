"""`definitions_of` (`InLean.lean`), on every contract of the examples: it makes definitions of Lean from those in the text, and proves that they say what the
text says to `accord-verify-lean`.

    python3 proof-core/test_in_lean.py
"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "examples"))
import receipt


TEXT = (ROOT / "examples/gate/orders/y27gqqkpv6fqvh5eribnmr6jhbqysflglecfuvzb7pzgvcysbjfa.acc").read_text()
NAMES = "f0 index f1 char f2 same f3 piece f4 pieces f5 letter f6 first"


class InLean(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run(["lake", "build", "InLean"], cwd=receipt.CORE, check=True, capture_output=True)
        cls.tmp = Path(cls.enterClassContext(tempfile.TemporaryDirectory(prefix="in_lean_")))

    def lean(self, name, text, names="", before="", after="#print axioms f0.said\n"):
        """What Lean says of a file with the definitions of this text, in the namespace Here."""
        (self.tmp / f"{name}.acc").write_text(text)
        (self.tmp / f"{name}.lean").write_text(f'import InLean\nnamespace Here\n{before}definitions_of (include_str "{name}.acc")' + (f' "{names}"' if names else "") + "\n" + after)
        return receipt._lean(self.tmp / f"{name}.lean").stdout

    def rests_on_lean(self, said):
        m = re.fullmatch(r"'Here\.f\d+\.said' depends on axioms: \[(.*)\]\n", said)
        return bool(m) and set(m[1].split(", ")) <= receipt.AXIOMS

    def test_every_contract(self):
        texts = {t for f in (ROOT / "examples").rglob("*.acc") if "spec fn " in (t := f.read_text())}
        self.assertGreaterEqual(len(texts), 46)
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            said = list(pool.map(lambda k, text: self.lean(f"c{k}", text), range(len(texts)), sorted(texts)))
        self.assertEqual([x for x in said if not self.rests_on_lean(x)], [])

    def test_names(self):
        said = self.lean("named", TEXT, NAMES, after="#print axioms f6.said\n#check (f1.said : ∀ {n env args} (a0 : List Nat) (a1 : Nat), InLean.Are text n env args [InLean.vals InLean.nat a0, InLean.nat a1] → "
                                                     "InLean.Is text n env (.call \"f1\" args) (InLean.nat (char a0 a1)))\n#print f1\n")
        self.assertTrue(self.rests_on_lean(said.split("\n")[0] + "\n"), said)
        self.assertEqual(said.count(": error"), 1, said)
        self.assertIn("Unknown constant `f1`", said)

    def test_what_is_there_already(self):
        """A definition written by hand has to say what the text says. Two contracts share what they both say."""
        by_hand = "def index (p i : Nat) : Nat := if i = 0 then p / 2048 % 32 else if i = 1 then p / 1024 % 32 else if i = 2 then p / 512 % 32 else if i = 3 then p / 256 % 32 else if i = 4 then p / 128 % 32 else if i = 5 then p / 64 % 32 else if i = 6 then p / 32 % 32 else p / 16 % 32\n"
        self.assertTrue(self.rests_on_lean(self.lean("by_hand", TEXT, NAMES, before=by_hand, after="#print axioms f6.said\n")))
        self.assertRegex(self.lean("wrong", TEXT, NAMES, before=by_hand.replace("p / 16 % 32", "p / 16 % 33"), after="#print axioms f6.said\n"), r"(?s)f0, here Here.index: it says\n.* % 33\nand not\n.* % 32\n")
        (self.tmp / "other.acc").write_text(TEXT.replace("a0[0] == 1", "a0[0] == 2"))      # of f5, which f6 uses; the others say the same
        said = self.lean("two", TEXT, NAMES, after='end Here\nnamespace There\ndefinitions_of (include_str "other.acc")\n#print axioms f6.said\n' + "".join(f"#check @f{k}\n" for k in range(7)) +
                         "#check (f4.said : ∀ {n env args} (a0 a1 : List Nat) (a2 : Nat), InLean.Are text n env args [InLean.vals InLean.nat a0, InLean.vals InLean.nat a1, InLean.nat a2] → InLean.Is text n env (.call \"f4\" args) (InLean.nat (Here.pieces a0 a1 a2)))\n")
        self.assertIn("'There.f6.said' depends on axioms", said)
        self.assertEqual({k for k in range(7) if re.search(rf"(?m)^@?(There\.)?f{k} : ", said)}, {5, 6}, said)
        self.assertEqual(said.count(": error"), 5, said)                                    # f0 to f4 are not here; and what is said of f4 is about `pieces`

    def test_what_else_a_contract_asks(self):
        said = self.lean("order", TEXT, NAMES, after="example : ∀ arm, (order arm).arm64 = arm := by decide\nexample : ∀ arm, (order arm).stack = 128 := by decide\nexample : (order false).stack = 129 := by decide\n#eval text.map Ode.Def.name\n")
        self.assertEqual(said.count(": error"), 1, said)
        self.assertRegex(said, r"order.lean:6:\d+: error")
        self.assertIn('["f0", "f1", "f2", "f3", "f4", "f5", "f6"]', said)

    def test_what_it_refuses(self):
        self.assertIn("it uses itself, and the text does not say what falls", self.lean("endless", TEXT.replace("    decreases a2\n", ""), NAMES))
        self.assertIn("error", self.lean("broken", TEXT.replace("spec fn f0", "spec fn f7", 1), NAMES))


if __name__ == "__main__":
    unittest.main()
