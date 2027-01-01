#!/usr/bin/env python3
"""Contracts that say much in a few lines: with many definitions, each of which uses the one before it twice; with a definition that uses itself
twice; and about an array of a megabyte.

There are 2^40 ways through the texts of each of the first, and as many definitions as one can count: the prover and both verifiers look at each
once. And they work out no word for each four bytes of a large array. Where one of them goes each way, or through each word, this test does not
come to its end. The code is right, and shown by both on both machines."""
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
    "a large array": '''spec fn all(b: u64) -> [1048576]u8 { [u8(b) for i in 0..1048576] }
spec fn first(x: [1048576]u8) -> [16]u8 { le_bytes(4, [x.u32(4 * i) for i in 0..4]) }

fn fill(out x: [1048576]u8, b: u64)
    ensures x == all(b)
    stack(0)
{
    for i in 0..1048576
        invariant x[0..i] == [u8(b) for j in 0..i]
    {
        x[i] := b
    }
}

fn head(out a: [16]u8, x: [1048576]u8)
    ensures a == first(x)
    stack(0)
{
    a.u32(0) := x.u32(0)
    a.u32(4) := x.u32(4)
    a.u32(8) := x.u32(8)
    a.u32(12) := x.u32(12)
}

extern "C" fn f(out a: [16]u8, b: u64)
    ensures a == first(all(b))
    stack(1048640)
{
    var x: [1048576]u8
    fill(x, b)
    head(a, x)
}
''',
}


class MuchInAFewLines(unittest.TestCase):
    def test_it_comes_to_its_end(self):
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
