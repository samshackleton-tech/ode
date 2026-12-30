#!/usr/bin/env python3
"""What is known of a product of two unknowns: it is no greater than the product of the greatest values of the two.

So a contract may say `a * b`, the product as numbers, of what the code multiplies as words (`a *% b`), where it is seen to be below
2^64; and a product may be given to a function that asks for a number below a bound. Each case has its bound at the last value that is
so and its twin one beyond, which no verifier may show."""
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
for d in ("lang", "proof-core", "core", "arm64", "kcheck"):
    if str(ROOT / d) not in sys.path:
        sys.path.insert(0, str(ROOT / d))

import ode_tool

EXACT = '''extern "C" fn f(a: {a}, b: {b}) -> u64
    ensures result == a * b
    stack(0)
{{
    return u64(a) *% u64(b)
}}
'''
BELOW = '''fn below(x: u64 in 0..{limit}) -> u64 ensures result == x {{ return x }}
extern "C" fn f(a: u64 in 0..65536, b: u64 in 0..65536) -> u64
    ensures result == a * b
    stack(64)
{{
    return below(u64(a) *% u64(b))
}}
'''
REST = '''spec fn rest(x: nat) -> u64 {{ x % 3329 }}
fn once(r: u64 in 0..6658) -> u64 ensures result == rest(r) {{ return select(r >= 3329, r -% 3329, r) }}
fn reduce(x: u64 in 0..{limit}) -> u64 ensures result == rest(x) {{
    let q = (x * 1290167) >> 32
    return once(x - 3329 * q)
}}
extern "C" fn f(a: u64 in 0..65536, b: u64 in 0..65536, c: u64 in 0..65536, d: u64 in 0..65536) -> u64
    ensures result == rest(a * b + c * d)
    stack(64)
{{
    return reduce((u64(a) *% u64(b)) + (u64(c) *% u64(d)))
}}
'''
WORD = "u64 in 0..4294967296"
# (what it tries, the text, where it is so, where it is not)
CASES = [
    ("two words of 32 bits", EXACT, dict(a=WORD, b=WORD), dict(a=WORD, b="u64")),
    # (2^33 - 1) (2^31 - 1) is below 2^64, and (2^33 - 1) (2^31 + 1) is not.
    ("the last product below 2^64", EXACT, dict(a="u64 in 0..8589934592", b="u64 in 0..2147483648"), dict(a="u64 in 0..8589934592", b="u64 in 0..2147483650")),
    ("an argument with a bound", BELOW, dict(limit=65535 ** 2 + 1), dict(limit=65535 ** 2)),
    ("a sum of two products, and a remainder", REST, dict(limit=2 * 65535 ** 2 + 1), dict(limit=2 * 65535 ** 2)),
]


class Products(unittest.TestCase):
    def test_a_product_is_no_greater_than_that_of_the_greatest_factors(self):
        with tempfile.TemporaryDirectory() as td:
            src = Path(td) / "f.ode"
            for what, text, so, not_so in CASES:
                for values, shown in ((so, True), (not_so, False)):
                    src.write_text(text.format(**values))
                    for arch in ("x86_64", "arm64"):
                        with self.subTest(what=what, values=values, arch=arch):
                            r = ode_tool.run_check(str(src), ["f"], target=arch, verifier="both")
                            self.assertEqual(r["verdict"] == "shown", shown, (r["verdict"], r.get("diagnostic")))


if __name__ == "__main__":
    unittest.main()
