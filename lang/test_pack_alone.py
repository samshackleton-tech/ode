"""The packer, used by itself, gives the verdict it gives under the command line tool.

Before a proof is looked for, `ode_audit.pack_verified` runs the compiled code on a few inputs; where a run
disagrees with the contract the verdict is `refused with a proof`, with the input. That step needs
`advice/estimate.py`, which only `ode_tool` put on the path: a program that used `ode_audit` alone lost
the step without a word (the import failed inside a `try`), and got the verifier's last `need` after a
search instead. What is tested, each time in an interpreter of its own that imports `ode_audit` only:

- test_01: code that returns another number than its contract says is `refused with a proof`, on x86-64
  and AArch64, with the reason and the input; the same words as with `ode_tool` imported first;
- test_02: the same function with the right code is `shown` by both verifiers (the step refuses nothing
  that is right).
"""
import json
import os
import subprocess
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))

SOURCE = """\
fn f(x: u64) -> u64
    requires x <= 100
    returns x + 1
    trace depends on x
{
    return x + STEP
}
"""

# Run in an interpreter of its own: argv = [first module to import or "-", STEP, target]. Prints one JSON line.
SCRIPT = r'''
import json, os, sys, tempfile
sys.path.insert(0, sys.argv[1])
if sys.argv[2] != "-":
    __import__(sys.argv[2])
import ode_audit
td = tempfile.mkdtemp(prefix="ode_pack_alone_")
src = os.path.join(td, "t.ode")
with open(src, "w") as f:
    f.write(sys.argv[5].replace("STEP", sys.argv[3]))
out = {"tool": "ode_tool" in sys.modules}
try:
    res = ode_audit.pack_verified(src, None, os.path.join(td, "o.o"), os.path.join(td, "o.proof"), fn_name="f", target=sys.argv[4], c_abi=True, verifier="both")
    out.update(verdict=res["verdict"], verifiers=sorted(v for v, r in res["verifiers"].items() if r["ok"]))
except ode_audit.PackProofError as e:
    out.update(reason=str(e.reason), note=str(e.extra_note or ""))
print(json.dumps(out))
'''


def run(first, step, target):
    r = subprocess.run([sys.executable, "-c", SCRIPT, HERE, first, step, target, SOURCE], capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    return json.loads(r.stdout.strip().splitlines()[-1])


class PackAloneTests(unittest.TestCase):
    def test_01_code_that_disagrees_with_its_contract_is_refused_with_a_proof(self):
        for target, reg in (("x86_64", "rax"), ("arm64", "x0")):
            with self.subTest(target):
                alone = run("-", "2", target)
                self.assertIs(alone["tool"], False)                         # `ode_tool` was not imported
                self.assertEqual(alone.get("reason"), f"refused with a proof: concrete execution disagrees with contract (return value in {reg} disagrees with contract)")
                self.assertIn("counterexample (", alone["note"])
                self.assertIn("input:", alone["note"])
                with_tool = run("ode_tool", "2", target)
                self.assertIs(with_tool["tool"], True)
                self.assertEqual((alone["reason"], alone["note"]), (with_tool["reason"], with_tool["note"]))

    def test_02_the_right_code_is_shown(self):
        for target in ("x86_64", "arm64"):
            with self.subTest(target):
                got = run("-", "1", target)
                self.assertEqual((got["tool"], got.get("verdict"), got.get("verifiers")), (False, "shown", ["odeverify", "verify2"]))


if __name__ == "__main__":
    unittest.main()
