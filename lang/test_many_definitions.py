#!/usr/bin/env python3
"""Contracts with many definitions, each of which uses the one before it twice, and one with a definition that uses itself twice.

There are 2^40 ways through the texts of each, and as many definitions as one can count: the prover and both verifiers look at each
once. Where one of them goes each way, this test does not come to its end. The code is right, and shown by both on both machines."""
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
for d in ("lang", "proof-core", "core", "arm64", "kcheck"):
    if str(ROOT / d) not in sys.path:
        sys.path.insert(0, str(ROOT / d))

import ode_tool

MANY = 40


def each_way(element, first):
    """Definitions of a list, each of which is the one before it, whichever way its `if` goes."""
    lines = [f"spec fn d0(x: u64) -> {element} {{ {first} }}"]
    return lines + [f"spec fn d{k}(x: u64) -> {element} {{ if x < {k} {{ d{k - 1}(x) }} else {{ d{k - 1}(x) }} }}" for k in range(1, MANY + 1)]


def writes(definitions, array, promise, *elements):
    """A function that writes these elements, and promises that."""
    body = "\n".join(f"    a[{i}] := {e}" for i, e in enumerate(elements))
    return "\n".join(definitions) + f'\n\nextern "C" fn f(out a: {array}, x: u64 in 0..1)\n    ensures a == {promise}\n    stack(0)\n{{\n{body}\n}}\n'


CASES = {
    "a number in a list written out": writes(
        ["spec fn d0(x: u64) -> u64 { x % 256 }"] + [f"spec fn d{k}(x: u64) -> u64 {{ (d{k - 1}(x) + d{k - 1}(x)) % 256 }}" for k in range(1, MANY + 1)],
        "[4]u8", f"[d{MANY}(x), 0, 0, 7]", 0, 0, 0, 7),
    "a list written out": writes(each_way("[4]u8", "[0, 0, 0, 7]"), "[4]u8", f"d{MANY}(x)", 0, 0, 0, 7),
    "a list made thing by thing": writes(each_way("[4]u8", "[u8(i) for i in 0..4]"), "[4]u8", f"d{MANY}(x)", 0, 1, 2, 3),
    "a list of words": writes(each_way("[2]u32", "[0, 7]"), "[2]u32", f"d{MANY}(x)", 0, 7),
    "a definition that uses itself twice": '''spec fn one(a: [4]u8) -> [4]u8 { [a[0], a[1], a[2], 1] }

spec fn walk(a: [4]u8, n: u64) -> [4]u8
    decreases n
{
    if n == 0 { a } else { if n % 2 == 0 { walk(one(a), n / 2) } else { walk(a, n / 2) } }
}

fn set(mut a: [4]u8)
    ensures a == one(old(a))
    stack(0)
{
    a[3] := 1
}

extern "C" fn f(mut a: [4]u8, n: u64 in 0..1)
    ensures a == walk(one(old(a)), n)
    stack(16)
{
    set(a)
}
''',
}


class ManyDefinitions(unittest.TestCase):
    def test_each_is_looked_at_once(self):
        with tempfile.TemporaryDirectory() as td:
            src = Path(td) / "f.ode"
            for what, code in CASES.items():
                src.write_text(code)
                for arch in ("x86_64", "arm64"):
                    with self.subTest(what=what, arch=arch):
                        r = ode_tool.run_check(str(src), ["f"], target=arch, verifier="both")
                        self.assertEqual(r["verdict"], "shown", r.get("diagnostic"))


if __name__ == "__main__":
    unittest.main()
