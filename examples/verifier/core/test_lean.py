#!/usr/bin/env python3
"""The proof in `lean/`: what `1 00` means, in the words of `odeverify`. Lean verifies it here.

It is about the definitions in the contract of `ode_verify` as it is now, which `make_lean.py` writes for it, about the tables of instructions
as they are now, and about the bytes that `./ode-verify` reads.

    python3 examples/verifier/core/test_lean.py
"""
import re
import subprocess
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE / "lean"
sys.path[:0] = [str(HERE), str(HERE.parents[1])]
import make_lean  # noqa: E402
import receipt  # noqa: E402


class Proof(unittest.TestCase):
    def test_what_is_proved(self):
        """`Says.lean` has the theorems. They rest on no axioms but those of Lean itself."""
        subprocess.run(["lake", "build", "SoundTop", "SoundTrace", "SoundObject", "Receipt"], cwd=receipt.CORE, check=True, capture_output=True)
        make_lean.write()
        said = receipt._lean(LEAN / "Says.lean", path=receipt.compiled(LEAN / "Says.lean")).stdout
        uses = dict(re.findall(r"'OdeVerify\.(\S+)' depends on axioms: \[(.*)\]", said))
        self.assertEqual(set(uses), {"one_object", "by_odeverify", "add_up", "receive"}, said)
        for axioms in uses.values(): self.assertLessEqual(set(axioms.split(", ")), receipt.AXIOMS)

    def test_nothing_is_left_out(self):
        """Every file has a part in it, and none has anything that Lean accepts without a proof."""
        files, used, left = {p.stem: p.read_text() for p in LEAN.glob("*.lean") if p.stem != "Definitions"}, set(), {"Says"}
        while left:
            used |= left
            left = {m for name in left for m in re.findall(r"(?m)^import (\w+)", files[name]) if m in files} - used
        self.assertEqual(used, set(files))
        for name, text in files.items():
            self.assertEqual(re.findall(r"\b(?:sorry|axiom|native_decide|maxHeartbeats|skipKernelTC|unsafe|implemented_by|extern|admit)\b", text), [], name)


if __name__ == "__main__":
    unittest.main(verbosity=2)
