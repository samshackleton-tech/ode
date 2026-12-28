#!/usr/bin/env python3
"""Where a value becomes held, a proof may open its definition.

The result of a call that its contract gives as a use of a definition, and an element read of a list that a definition makes,
are held as the proof says: as they are (`t hold`), or with the definition opened (`t open`). Each right function here
needs the definition, and is shown by both verifiers on both machines; each wrong twin is refused with a proof. (A whole
element read, and two returns after two calls, are tested in `test_crucible31_fixes.py` and `test_crucible30_fixes.py`.)"""
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
for d in ("lang", "proof-core", "core", "arm64", "kcheck"):
    if str(ROOT / d) not in sys.path:
        sys.path.insert(0, str(ROOT / d))

import ode_tool

FIFTH = '''spec fn nth(j: nat, k: nat) -> nat { 3 * j + k }
fn fifth(k: vartime u64 in 0..100) -> vartime u64 ensures result == nth(5, k) { return k + 15 }
'''

# (what it tries, the right function, the text that makes its wrong twin, that text in the right one)
CASES = [
    ("a call's result", FIFTH + '''extern "C" fn f(k: vartime u64 in 0..100) -> vartime u64 ensures result == k + 16 stack(64)
{
 let t = fifth(k)
 return t + 1
}
''', "k + 17", "k + 16"),
    ("a split whose first leaf needs nothing", FIFTH + '''extern "C" fn f(a: vartime u64, k: vartime u64 in 0..100) -> vartime u64
    ensures result == if a == 0 { 1 } else { k + 16 } stack(64)
{
 if a == 0 { return 1 }
 let t = fifth(k)
 return t + 1
}
''', "{ k + 17 }", "{ k + 16 }"),
    ("a tail call", FIFTH + '''extern "C" fn f(k: vartime u64 in 0..100) -> vartime u64 ensures result == k + 15 stack(64)
{
 return fifth(k)
}
''', "result == k + 14", "result == k + 15"),
    ("a byte of a list a call has made", '''spec fn nth(k: nat, i: nat) -> u8 { u8((k + i) % 256) }
spec fn count(k: nat) -> [16]u8 { [u8((k + i) % 256) for i in 0..16] }
fn fill(out b: [16]u8, k: vartime u64) ensures b == count(k)
{ for i in 0..16 invariant b[0..i] == count(k)[0..i] { b[i] := (k +% i) & 255 } }
extern "C" fn f(k: vartime u64) -> vartime u64 ensures result == nth(k, 5) + 1 stack(64)
{
 var t: [16]vartime u8
 fill(out t, k)
 return t[5] + 1
}
''', "nth(k, 5) + 2", "nth(k, 5) + 1"),
]


class HeldValues(unittest.TestCase):
    def test_the_definition_is_opened_where_the_value_becomes_held(self):
        with tempfile.TemporaryDirectory() as td:
            src = Path(td) / "f.ode"
            for what, right, wrong, said in CASES:
                self.assertEqual(right.count(said), 1, what)
                for code, verdict in ((right, "shown"), (right.replace(said, wrong), "refused with a proof")):
                    src.write_text(code)
                    for arch in ("x86_64", "arm64"):
                        with self.subTest(what=what, verdict=verdict, arch=arch):
                            r = ode_tool.run_check(str(src), ["f"], target=arch, verifier="both")
                            self.assertEqual(r["verdict"], verdict, r.get("diagnostic"))


if __name__ == "__main__":
    unittest.main()
