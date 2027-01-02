"""Accord 1: its IDs, and code that implements its contracts, as far as the compiler goes."""
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path[:0] = [HERE, os.path.join(ROOT, "core"), os.path.join(ROOT, "kcheck")]

import accord1
import ode_audit

SAMPLES = os.path.join(ROOT, "examples", "accord")
HAVE_PROVER = os.path.isfile(os.path.join(ROOT, "proof-core", ".lake", "build", "bin", "odeprove"))
WRONG = {  # what a wrong implementation has in the place of what the right one has
    "find": [("return i }", "return i + 1 }"), ("return a.len\n", "return 0\n"), ("let c = b & 255", "let c = b")],
    "add_into": [("acc[i] +% x[i]", "x[i] +% x[i]"), ("0..8", "0..7")],
    "choose": [("u64(x[i]), u64(y[i])", "u64(y[i]), u64(x[i])"), ("let f = c & 255", "let f = c")],
    "quarter_round": [(">>> 25", ">>> 24"), ("s[3] := d", "s[3] := a")],
    "small/clamp": [("select(x < lo, lo, x)", "select(x < lo, hi, x)")],
    "small/count": [("== c, 1, 0", "== c, 2, 0"), ("0..a.len", "1..a.len"), ("let c = b & 255", "let c = b")],
    "small/digit": [("low <= 57", "low <= 58"), ("c & 255", "c")],
    "small/equal": [("select(a[i] != b[i], 1, differ)", "select(a[i] != b[i], 1, 0)")],
    "small/fill": [("a[i] := b", "a[i] := b + 1"), ("0..a.len\n", "1..a.len\n")],
    "small/hex": [("b <= 70", "b <= 71"), ("b -% 87", "b -% 86"), ("0xffffffff", "0xffffffffffff0000"), ("c & 255", "c")],
    "small/index": [("return 0xffffffffffffffff", "return a.len"), ("return i }", "return i + 1 }")],
    "small/load_be": [("<< 16", "<< 15")],
    "small/mask": [("a[i] ^ key[i]", "a[i] & key[i]"), ("0..a.len\n", "0..a.len - 1\n")],
    "small/memmove": [("dst.start <= src.start", "src.start <= dst.start"), ("dst[i] := src[i]", "dst[i] := src[dst.len - 1 - i]")],
    "small/move": [("if to <= from {", "if to <= from || from < to {"), ("a[from + i]\n", "a[to + i]\n")],
    "small/prefix_sum": [("a[i] := s", "a[i] := s + 1"), ("0..a.len\n", "1..a.len\n")],
    "small/reverse": [("a[a.len - 1 - i] := x", "a[a.len - 1 - i] := y"), ("let y = a[a.len - 1 - i]", "let y = a[a.len - 2 - i]")],
    "small/sorted": [("a[i - 1] > a[i]", "a[i - 1] >= a[i]")],
    "small/swap": [("a[j] := x", "a[j] := y"), ("a[i] := y", "a[i] := x")],
    "small/upper": [("122 < c", "121 < c"), ("0, 32)", "0, 31)")],
    "small/xor_to": [("        dst[i] := ", "        dst[i] := 0\n        dst[i] := "), ("key & 255", "key & 127")],
}


def sample(name):
    with open(os.path.join(SAMPLES, name), encoding="utf-8") as f: return f.read()


def check(text, target, store=SAMPLES):
    """The verdict of `ode check` about a source, and all that it says."""
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "x.ode")
        with open(path, "w", encoding="utf-8") as f: f.write(text)
        # (bounded by the prover's own count of questions, and by no clock)
        r = subprocess.run([sys.executable, os.path.join(HERE, "ode_tool.py"), "check", path, "--target", target, "--verifier", "both",
                            "--store", store], capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


class Names(unittest.TestCase):
    def test_ids_are_those_of_the_report(self):
        with open(os.path.join(ROOT, "paper", "accord-language.json"), encoding="utf-8") as f: facts = json.load(f)
        named = [n for n in facts if "source" in facts[n]]
        self.assertEqual(len(named), 16)
        for n in named:
            d, c = accord1.read(facts[n]["source"])
            self.assertEqual((accord1.canon(d, c), accord1.ident(facts[n]["source"])), (facts[n]["canonical"], facts[n]["id"]), n)

    def test_what_has_no_meaning_does_not_change_an_id(self):
        text = sample("find.acc"); lines = [l for l in text.splitlines(True) if l.startswith("    ensures")]
        self.assertEqual(accord1.ident(text.replace("".join(lines), "".join(reversed(lines)))), accord1.ident(text))
        self.assertEqual(accord1.ident(text.replace("index", "place")), accord1.ident(text))
        self.assertNotEqual(accord1.ident(text.replace("may reveal a, b", "may reveal a")), accord1.ident(text))

    def test_a_word_that_ends_an_expression_needs_no_parentheses(self):
        """Unless an operator follows that could also be read as outside of it: then they have to say which is meant."""
        text = "accord 1\n\nprocedure spec\n    takes a: []u8, b: u64\n    returns n: u64\n    ensures %s\n"
        for same in ("n = (sum x in a of x)", "n = (if b = 0 then 1 else -a[0])", "n = b and (every x in a has x < 3 * b)", "n + 1 = 2 * (sum x in a of (if x < 3 and b = 1 then x else 7))",
                     "n = (sum x in a of 2**x)", "n = b or not (some x in a has not x = b)", "n = (if b = 0 then b + 1 else (if b = 1 or b = 3 then b - 1 else b))"):
            self.assertEqual(accord1.ident(text % same.replace("(", "").replace(")", "")), accord1.ident(text % same), same)
        for two, join, word in (("n = sum x in a of x mod 7", "mod", "sum"), ("n = sum x in a of x + 1", r"\+", "sum"), ("n = if b = 0 then 1 else b - 1", "-", "if"),
                                ("n = b and every x in a has x < 3 and b = 1", "and", "every"), ("n = b or some x in a has x = b and n = 1", "and", "some"),
                                ("n = if b = 0 then 1 else 2 and b < 9", "and", "if"), ("n = if b = 0 then 1 else 2 = b", "=", "if")):
            with self.assertRaisesRegex(accord1.Bad, f"^parentheses have to say whether {join} belongs to the {word}: after "): accord1.ident(text % two)
        with self.assertRaisesRegex(accord1.Bad, "an if without else needs parentheses"): accord1.ident(text % "n = b and if b = 0 then n = 1")

    def test_which_arrays_may_have_bytes_in_common(self):
        text = "accord 1\n\nprocedure spec\n    takes a: []u8, b: []u8, c: []u8, w: []u16, f: [4]u8, x: u64\n    may change a\n    may change f\n%s    requires b[0] = 1\n    ensures every i in 0..<len(a) has a[i] = %s\n    leaves open f\n%s"
        says = lambda clause, b="old b[i]", more="": accord1.ident(text % ("    %s\n" % clause, b, more))
        plain = accord1.ident(text % ("", "old b[i]", ""))
        self.assertEqual(says("a, b may overlap"), says("b, a may overlap"))
        self.assertEqual(says("a, b may be the same\n    a, c may overlap"), says("c, a may overlap\n    b, a may be the same"))
        self.assertEqual(len({plain, says("a, b may be the same"), says("a, b may overlap"), says("a, c may overlap")}), 4)
        for clause in ("a, w may be the same", "f, a may overlap"): self.assertNotEqual(says(clause), plain)             # (of two sizes; and two that may both change)
        for clause, why in (("a, x may overlap", "a, x may overlap: these have to be two arrays, of which one may change"), ("a, d may overlap", "these have to be two arrays"),
                            ("b, c may overlap", "b, c may overlap: these have to be"), ("a, a may be the same", "a, a may be the same: these have to be"),
                            ("a, b may overlap\n    b, a may be the same", "two clauses about a and b"), ("a, b, c may overlap", "expected 'may', found ','"), ("a, b may alias", "expected 'be', found 'alias'")):
            with self.subTest(clause), self.assertRaisesRegex(accord1.Bad, why): says(clause)
        for b, more in (("b[i]", ""), ("y", "    where y = b[0]\n"), ("z", "    where y = b[0]\n          z = y + 1\n"), ("old b[i]", "    always b[0] = 1\n")):       # (`requires` speaks of when it is called)
            with self.subTest(b + more), self.assertRaisesRegex(accord1.Bad, "b may have been written by then: say old b"): says("a, b may overlap", b, more)
        says("a, b may overlap", "old b[i] + len(b) - len(b)")

    def test_a_text_is_found_by_its_hash(self):
        cid = accord1.ident(sample("find.acc"))
        self.assertEqual(accord1.find_contract(cid, [SAMPLES]), sample("find.acc"))
        with self.assertRaises(accord1.Bad): accord1.find_contract("a" * 52, [SAMPLES])


@unittest.skipUnless(HAVE_PROVER, "the prover (proof-core odeprove) is not built here")
class Implements(unittest.TestCase):
    def test_right_and_wrong(self):
        for name, wrong in WRONG.items():
            text, store = sample(name + ".ode"), os.path.dirname(os.path.join(SAMPLES, name))
            for target in ("x86_64", "arm64"):
                with self.subTest(name=name, target=target):
                    code, said = check(text, target, store)
                    self.assertEqual(code, 0, said)
                    self.assertTrue(said.startswith("shown: " + os.path.basename(name)), said)
                    for a, b in wrong:
                        self.assertEqual(text.count(a), 1, a)
                        code, said = check(text.replace(a, b), target, store)
                        self.assertEqual(code, 1, (a, b, said))
                        self.assertIn("refused", said)

    def test_a_sum_opens_its_definition_once_for_each_number(self):
        spec = "accord 1\n\nprocedure spec\n    takes a: [32]u32\n    returns t: u32\n    ensures t = (sum x in a of x) mod 2**32\n"
        code = 'extern "C" fn add(a) = "%s" {\n    var t: u64 := 0\n    unroll i in 0..32 { t := (t + a[i]) & 0xffffffff }\n    return t\n}\n' % accord1.ident(spec)
        with tempfile.TemporaryDirectory() as store:
            with open(os.path.join(store, "add.acc"), "w", encoding="utf-8") as f: f.write(spec)
            for target in ("x86_64", "arm64"):
                self.assertEqual(check(code, target, store)[0], 0)
                self.assertEqual(check(code.replace("0..32", "1..32"), target, store)[0], 1)

    def test_a_small_result_fills_32_bits(self):
        """C on a Mac uses all 32. So code that leaves something above a number of 8 or 16 bits, or above a truth value, is refused."""
        for takes, kind, is_, right, wrong in (("x: u64", "u8", "x mod 256", "x & 0xff", "x"), ("x: u64", "u16", "x mod 2**16", "x & 0xffff", "x & 0x1ffff"),
                                               ("x: u8, y: u8", "i16", "x - y", "(x & 0xff) -% (y & 0xff)", "((x & 0xff) -% (y & 0xff)) & 0xffff"),
                                               ("x: i32", "i8", "if x < 0 then -1 else 1", "select((x & 0xffffffff) < 0x80000000, 1, 0xffffffff)", "select((x & 0xffffffff) < 0x80000000, 1, 0xff)"),
                                               ("x: bool", "bool", "(not x)", "(x & 0xff) ^ 1", "(x & 0xff) ^ 0x101")):
            spec = "accord 1\n\nprocedure spec\n    takes %s\n    returns r: %s\n    ensures r = %s\n" % (takes, kind, is_)
            names = ", ".join(t.split(":")[0].strip() for t in takes.split(","))
            with tempfile.TemporaryDirectory() as store:
                with open(os.path.join(store, "r.acc"), "w", encoding="utf-8") as f: f.write(spec)
                for target in ("x86_64", "arm64"):
                    for code, e in ((0, right), (1, wrong)):
                        with self.subTest(kind=kind, target=target, code=e):
                            got, said = check('extern "C" fn f(%s) = "%s" {\n    return %s\n}\n' % (names, accord1.ident(spec), e), target, store)
                            self.assertEqual(got, code, said)

    def test_elements_of_each_width(self):
        spec = "accord 1\n\nprocedure spec\n    takes a: []u%d, k: u64\n    may change a\n    may reveal k\n    requires k <= len(a)\n" \
               "    ensures every i in 0..<len(a) - k has a[i] = old a[i + k]\n    ensures every i in len(a) - k..<len(a) has a[i] = 0\n"
        code = """extern "C" fn shift(a, k) = "%s" {
    for i in 0..a.len - k
        invariant every j in 0..<i has a[j] = old a[j + k]
        invariant every j in i..<len(a) has a[j] = old a[j]
    {
        a[i] := a[i + k]
    }
    for i in a.len - k..a.len
        invariant every j in 0..<len(a) - k has a[j] = old a[j + k]
        invariant every j in len(a) - k..<i has a[j] = 0
    {
        a[i] := 0
    }
}
"""
        for bits in (8, 16, 32, 64):
            with tempfile.TemporaryDirectory() as store:
                with open(os.path.join(store, "shift.acc"), "w", encoding="utf-8") as f: f.write(spec % bits)
                text = code % accord1.ident(spec % bits)
                for target in ("x86_64", "arm64"):
                    with self.subTest(bits=bits, target=target):
                        self.assertEqual(check(text, target, store)[0], 0)
                        self.assertEqual(check(text.replace("a[i] := a[i + k]", "a[i] := a[i]"), target, store)[0], 1)

    def test_an_if_chooses_an_element(self):
        """By what the element was, by its place, or by another array; and the code chooses it in one of two branches, in two loops, or does not write it at all."""
        head = "accord 1\n\nprocedure spec\n    takes %s\n    may change a\n%s    ensures every i in 0..<len(a) has a[i] = %s\n"
        loop = "    for i in 0..a.len\n        invariant every j in 0..<i has a[j] = %s\n        invariant every j in i..<len(a) has a[j] = old a[j]\n    {\n        %s\n    }\n"
        small = "if old a[i] > m then m else old a[i]"; pad = "if i < len(b) then b[i] else 0"; put = "if i = k then x else old a[i]"; digit = "(if old a[i] mod 16 < 10 then 48 else 87) + old a[i] mod 16"
        at_j = lambda e: re.sub(r"\bi\b", "j", e.replace("if", "IF")).replace("IF", "if")
        for takes, more, is_, code, wrong in (
                ("a: []u32, m: u32", "", small, loop % (at_j(small), "let x = a[i]\n        let y = m & 0xffffffff\n        a[i] := select(x > y, y, x)"), ("x > y", "x > y + 1")),
                ("a: []u32, m: u32", "    may reveal a, m\n", small, loop % (at_j(small), "let y = m & 0xffffffff\n        if a[i] > y { a[i] := y }"), ("a[i] := y", "a[i] := i")),
                ("a: []u8, b: []u8", "    requires len(b) <= len(a)\n", pad, "    for i in 0..b.len\n        invariant every j in 0..<i has a[j] = b[j]\n    {\n        a[i] := b[i]\n    }\n"
                 "    for i in b.len..a.len\n        invariant every j in 0..<i has a[j] = %s\n    {\n        a[i] := 0\n    }\n" % at_j(pad), ("a[i] := 0", "a[i] := 1")),
                ("a: []u16, k: u64, x: u16", "    may reveal k\n    requires k < len(a)\n", put, "    a[k] := x\n", ("a[k] := x", "a[0] := x")),
                ("a: []u8", "", digit, loop % (at_j(digit), "let x = a[i] & 15\n        a[i] := select(x < 10, 48, 87) + x"), ("x < 10", "x < 9"))):
            spec = head % (takes, more, is_)
            with tempfile.TemporaryDirectory() as store:
                with open(os.path.join(store, "f.acc"), "w", encoding="utf-8") as f: f.write(spec)
                text = 'extern "C" fn f(%s) = "%s" {\n%s}\n' % (", ".join(x.split(":")[0] for x in takes.split(", ")), accord1.ident(spec), code)
                self.assertEqual(text.count(wrong[0]), 1)
                for target in ("x86_64", "arm64"):
                    with self.subTest(is_=is_, target=target):
                        got, said = check(text, target, store); self.assertEqual(got, 0, said)
                        got, said = check(text.replace(*wrong), target, store); self.assertEqual(got, 1, said)

    def test_a_part_ends_where_an_array_of_the_same_length_does(self):
        spec = "accord 1\n\nprocedure spec\n    takes dst: []u8, src: []u8, key: u8\n    may change dst\n%s    ensures every i in 0..<len(src) has dst[i] = src[i] xor key\n"
        code = 'extern "C" fn mask_to(dst, src, key) = "%s" {\n    let k = key & 0xff\n    for i in 0..dst.len\n        invariant every j in 0..<i has dst[j] = src[j] xor key\n    {\n        dst[i] := src[i] ^ k\n    }\n}\n'
        for requires, want, says in (("    requires len(dst) = len(src)\n", 0, "shown"), ("    requires len(src) = len(dst)\n", 0, "shown"), ("    requires len(src) <= len(dst)\n", 2, "no clause speaks of the elements")):
            with tempfile.TemporaryDirectory() as store, self.subTest(requires=requires):
                with open(os.path.join(store, "mask_to.acc"), "w", encoding="utf-8") as f: f.write(spec % requires)
                got, said = check(code % accord1.ident(spec % requires), "x86_64", store)
                self.assertEqual(got, want, said); self.assertIn(says, said)

    def test_two_arrays_that_may_have_bytes_in_common(self):
        """A copy from the first element on is right if `dst` does not begin after `src`, and one from the last element on if it does not begin before."""
        spec = "accord 1\n\nprocedure spec\n    takes dst: []u%d, src: []u%d\n    may change dst\n%s    requires len(dst) = len(src)\n    ensures every i in 0..<len(dst) has dst[i] = old src[i]\n"
        loop = "for i in 0..dst.len\n        invariant every j in %s has dst[j] = old src[j]\n        invariant every j in %s has dst[j] = old dst[j]\n    {\n        dst[%s] := src[%s]\n    }"
        up, down = loop % ("0..<i", "i..<len(dst)", "i", "i"), loop % ("len(dst) - i..<len(dst)", "0..<len(dst) - i", "dst.len - 1 - i", "dst.len - 1 - i")
        twice, both = up.replace("        dst[i] :=", "        dst[i] := 0\n        dst[i] :="), "if dst.start <= src.start {\n    %s\n    } else {\n    %s\n    }"
        for bits, code, right, wrong in ((8, twice, "", "be the same"), (8, up, "be the same", "overlap"), (8, down, "be the same", "overlap"), (8, both % (up, down), "overlap", None), (32, both % (up, down), "overlap", None),
                                         (32, both % (down, up), "be the same", "overlap")):
            for how, want in ((right, 0), (wrong, 1)):
                if how is None: continue
                text = spec % (bits, bits, "    dst, src may %s\n" % how if how else "")
                with tempfile.TemporaryDirectory() as store:
                    with open(os.path.join(store, "move.acc"), "w", encoding="utf-8") as f: f.write(text)
                    for target in ("x86_64", "arm64"):
                        with self.subTest(code=code, bits=bits, may=how, target=target):
                            got, said = check('extern "C" fn move(dst, src) = "%s" {\n    %s\n}\n' % (accord1.ident(text), code), target, store)
                            self.assertEqual(got, want, said)
                            if want: self.assertRegex(said, r"(?s)refused with a proof: counterexample .* src=dst([-+]1)?=\[.*a read of an array that may have bytes in common with one that was changed there")

        text = spec % (8, 8, "    dst, src may be the same\n")
        with tempfile.TemporaryDirectory() as store:
            with open(os.path.join(store, "move.acc"), "w", encoding="utf-8") as f: f.write(text)
            got, said = check('extern "C" fn move(dst, src) = "%s" {\n    %s\n}\n' % (accord1.ident(text), up.replace("        invariant every j in i..<len(dst) has dst[j] = old dst[j]\n", "")), "x86_64", store)
            self.assertEqual(got, 1); self.assertIn("No mismatch", said); self.assertIn("hint: if nothing has written this element yet, the loop's `invariant` has to say so", said)

    def test_elements_with_a_sign(self):
        """In the proof such an element is so many more than it is. Code that takes its bytes for a number without a sign is refused."""
        spec = "accord 1\n\nprocedure spec\n    takes a: []i%d, k: u64\n    returns n: i64\n    may reveal a, k\n    requires k < len(a)\n" \
               "    ensures if n = 0 then every x in a has x <= a[k]\n    ensures if n = 1 then some x in a has x > a[k]\n    ensures 0 <= n <= 1\n"
        code = 'extern "C" fn largest(a, k) = "%s" {\n    let m = %s\n    for i in 0..a.len\n        invariant every j in 0..<i has a[j] <= a[k]\n    {\n        if %s > m { return 1 }\n    }\n    return 0\n}\n'
        for bits in (8, 16, 32, 64):
            x = lambda i: "(u64(a[%s]) +%% %d)%s" % (i, 1 << bits - 1, "" if bits == 64 else " & %d" % ((1 << bits) - 1))
            with tempfile.TemporaryDirectory() as store:
                with open(os.path.join(store, "largest.acc"), "w", encoding="utf-8") as f: f.write(spec % bits)
                cid = accord1.ident(spec % bits)
                for target in ("x86_64", "arm64"):
                    with self.subTest(bits=bits, target=target):
                        code_, said = check(code % (cid, x("k"), x("i")), target, store)
                        self.assertEqual(code_, 0, said)
                        self.assertEqual(check(code % (cid, "a[k]", "a[i]"), target, store)[0], 1)

    def test_swap_of_each_width_and_case(self):
        """Exchanging two elements works for any two indices (i < j, i = j, i > j), for every width, for fixed arrays, and when a branch handles i = j."""
        spec = "accord 1\n\nprocedure spec\n    takes a: %s, i: u64, j: u64\n    may change a\n    may reveal i, j\n    requires %s\n" \
               "    ensures every k in 0..<len(a) has a[k] = if k = i then old a[j] else if k = j then old a[i] else old a[k]\n"
        plain = 'extern "C" fn swap(a, i, j) = "%s" {\n    let x = a[i]\n    let y = a[j]\n    a[i] := y\n    a[j] := x\n}\n'
        branch = 'extern "C" fn swap(a, i, j) = "%s" {\n    let x = a[i]\n    let y = a[j]\n    if i == j { a[j] := x; return }\n    a[i] := y\n    a[j] := x\n}\n'
        empty = 'extern "C" fn swap(a, i, j) = "%s" {\n}\n'
        cases = [
            ("[]u8", "i < len(a) and j < len(a)", plain),
            ("[]u16", "i < len(a) and j < len(a)", plain),
            ("[]u64", "i < len(a) and j < len(a)", plain),
            ("[4]u64", "i < 4 and j < 4", plain),
            ("[]u64", "i < len(a) and j < len(a)", branch),
            ("[]u32", "i = j and j < len(a)", empty),
        ]
        for kind, req, body in cases:
            text = spec % (kind, req)
            cid = accord1.ident(text)
            with tempfile.TemporaryDirectory() as store:
                with open(os.path.join(store, "swap.acc"), "w", encoding="utf-8") as fp: fp.write(text)
                for target in ("x86_64", "arm64"):
                    with self.subTest(kind=kind, req=req, target=target):
                        got, said = check(body % cid, target, store)
                        self.assertEqual(got, 0, said)
        # a wrong swap gets a counterexample where i and j differ
        got, said = check(sample("small/swap.ode").replace("a[j] := x", "a[j] := y"), "x86_64", os.path.join(SAMPLES, "small"))
        self.assertEqual(got, 1, said)
        self.assertIn("refused with a proof: counterexample", said)

    def test_call_shared_self(self):
        """An Accord 1 procedure can delegate to a helper with `same_or_disjoint(dst, src)` by passing `a` for both arguments."""
        spec = ("accord 1\n\nprocedure spec\n    takes a: []u8, key: u8\n    may change a\n    may use 64 bytes of stack\n"
                "    ensures every i in 0..<len(a) has a[i] = old a[i] xor key\n")
        body = (
            'fn xor_to(mut dst: []u8, src: []u8, key: u64)\n'
            '    requires dst.len == src.len, same_or_disjoint(dst, src)\n'
            '    ensures dst == [u8(old(src)[i] ^ u8(key)) for i in 0..dst.len]\n'
            '    stack(0)\n{\n    let k = key & 255\n    for i in 0..dst.len\n'
            '        invariant dst[0..i] == [u8(old(src)[j] ^ u8(key)) for j in 0..i]\n'
            '        invariant dst[i..dst.len] == old(dst)[i..dst.len]\n'
            '    {\n        dst[i] := src[i] ^ k\n    }\n}\n\n'
            'extern "C" fn mask_self(a, key) = "%s" {\n    xor_to(a, a, key)\n}\n'
        )
        cid = accord1.ident(spec)
        with tempfile.TemporaryDirectory() as store:
            with open(os.path.join(store, "mask_self.acc"), "w", encoding="utf-8") as fp: fp.write(spec)
            for target in ("x86_64", "arm64"):
                with self.subTest(target=target):
                    got, said = check(body % cid, target, store)
                    self.assertEqual(got, 0, said)
            got, said = check((body % cid).replace("dst[i] := src[i] ^ k", "dst[i] := src[i] & k"), "x86_64", store)
            self.assertEqual(got, 1, said)

    def test_packed_and_verified(self):
        """From the source to a file, and from the file and the contract's ID to a verdict, by the commands that a reader has."""
        def run(tool, *args):
            r = subprocess.run([sys.executable, os.path.join(HERE, tool), *args], capture_output=True, text=True)
            return r.returncode, r.stdout + r.stderr
        with tempfile.TemporaryDirectory() as tmp:
            out, again, acc = os.path.join(tmp, "find.o"), os.path.join(tmp, "again.o"), os.path.join(SAMPLES, "find.acc")
            pack = ["pack", os.path.join(SAMPLES, "find.ode"), "--verifier", "both", "--store", SAMPLES, "--target", "x86-64", "--out"]
            code, said = run("ode_tool.py", *pack, out)
            self.assertEqual(code, 0, said)
            cid = run("accord_tool.py", "id", acc)[1].split()[0]
            self.assertEqual(cid, accord1.ident(sample("find.acc")))
            code, said = run("accord_tool.py", "verify", out, "--contract", cid, "--verifier", "both", "--show-contract")
            self.assertEqual(code, 0, said)
            self.assertIn("ensures ( r <= len ( p0 ) )", said)
            # a proof that is there is used again
            res = ode_audit.pack_verified(os.path.join(SAMPLES, "find.ode"), again, target="x86_64", stores=[SAMPLES], verifier="both", proof_from=out)
            self.assertEqual(res["verdict"], "shown", res["errors"])
            with open(out, "rb") as f, open(again, "rb") as g: self.assertEqual(f.read(), g.read())

    def test_blake3_compress_and_refusals(self):
        """BLAKE3 compress_in_place and compress_xof (with +32, le32 byte reads, and where-bound lists) verify on x86_64 and arm64 with both verifiers, and mutated contracts are refused by both."""
        defs = """accord 1

definition rotr32(x: u32, n: int) = (x * 2**(32 - n)) mod 2**32 + x div 2**n
    requires 0 < n < 32

definition g(s: [4]u32, mx: u32, my: u32) = [a2, b2, c2, d2]
    where a1 = (s[0] + s[1] + mx) mod 2**32
          d1 = rotr32(s[3] xor a1, 16)
          c1 = (s[2] + d1) mod 2**32
          b1 = rotr32(s[1] xor c1, 12)
          a2 = (a1 + b1 + my) mod 2**32
          d2 = rotr32(d1 xor a2, 8)
          c2 = (c1 + d2) mod 2**32
          b2 = rotr32(b1 xor c2, 7)

definition round(s: [16]u32, m: [16]u32) =
    [v4[0], v5[0], v6[0], v7[0], v7[1], v4[1], v5[1], v6[1],
     v6[2], v7[2], v4[2], v5[2], v5[3], v6[3], v7[3], v4[3]]
    where v0 = g([s[0], s[4], s[8], s[12]], m[0], m[1])
          v1 = g([s[1], s[5], s[9], s[13]], m[2], m[3])
          v2 = g([s[2], s[6], s[10], s[14]], m[4], m[5])
          v3 = g([s[3], s[7], s[11], s[15]], m[6], m[7])
          v4 = g([v0[0], v1[1], v2[2], v3[3]], m[8], m[9])
          v5 = g([v1[0], v2[1], v3[2], v0[3]], m[10], m[11])
          v6 = g([v2[0], v3[1], v0[2], v1[3]], m[12], m[13])
          v7 = g([v3[0], v0[1], v1[2], v2[3]], m[14], m[15])

definition permute(m: [16]u32) =
    [m[2], m[6], m[3], m[10], m[7], m[0], m[4], m[13],
     m[1], m[11], m[12], m[5], m[9], m[14], m[15], m[8]]

definition le32(b: [64]u8, i: int) =
    b[4 * i] + 256 * b[4 * i + 1] + 65536 * b[4 * i + 2] + 16777216 * b[4 * i + 3]
    requires 0 <= i < 16

definition compress_xof(cv: [8]u32, block: [64]u8, block_len: u8, counter: u64, flags: u8) =
    [r7[0] xor r7[8], r7[1] xor r7[9], r7[2] xor r7[10], r7[3] xor r7[11],
     r7[4] xor r7[12], r7[5] xor r7[13], r7[6] xor r7[14], r7[7] xor r7[15],
     r7[8] xor cv[0], r7[9] xor cv[1], r7[10] xor cv[2], r7[11] xor cv[3],
     r7[12] xor cv[4], r7[13] xor cv[5], r7[14] xor cv[6], r7[15] xor cv[7]]
    where m0 = [le32(block, 0), le32(block, 1), le32(block, 2), le32(block, 3),
                le32(block, 4), le32(block, 5), le32(block, 6), le32(block, 7),
                le32(block, 8), le32(block, 9), le32(block, 10), le32(block, 11),
                le32(block, 12), le32(block, 13), le32(block, 14), le32(block, 15)]
          s0 = [cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
                1779033703, 3144134277, 1013904242, 2773480762,
                counter mod 2**32, counter div 2**32, block_len, flags]
          r1 = round(s0, m0)
          m1 = permute(m0)
          r2 = round(r1, m1)
          m2 = permute(m1)
          r3 = round(r2, m2)
          m3 = permute(m2)
          r4 = round(r3, m3)
          m4 = permute(m3)
          r5 = round(r4, m4)
          m5 = permute(m4)
          r6 = round(r5, m5)
          m6 = permute(m5)
          r7 = round(r6, m6)

definition compress_cv(cv: [8]u32, block: [64]u8, block_len: u8, counter: u64, flags: u8) =
    [o[0], o[1], o[2], o[3], o[4], o[5], o[6], o[7]]
    where o = compress_xof(cv, block, block_len, counter, flags)
"""
        ip_arm = defs + "\nprocedure spec\n    takes cv: [8]u32, block: [64]u8, block_len: u8, counter: u64, flags: u8\n    may change cv\n    ensures cv = compress_cv(old cv, block, block_len, counter, flags)\n"
        xof_arm = defs + "\nprocedure spec\n    takes cv: [8]u32, block: [64]u8, block_len: u8, counter: u64, flags: u8, dst: [16]u32\n    may change dst\n    ensures dst = compress_xof(cv, block, block_len, counter, flags)\n"
        ip_x86 = ip_arm.replace("    ensures ", "    may use avx, avx512\n    ensures ")
        xof_x86 = xof_arm.replace("    ensures ", "    may use avx, avx512\n    ensures ")
        ode_arm = """
use vec = "josbuj3ycbq375ahvlrk2xriujgsphdy2bxicdk35dupip6wldla"
use b3b = "53qqwhovhnohrvrncu2vf2z73vbftwxqkadjdlfvlcppmrfaqrdq"

extern "C" fn compress_in_place(cv, block, block_len, counter, flags) = "{CID_IP}" {
    var v0: u32x4 := cv.u32x4(0)
    var v1: u32x4 := cv.u32x4(16)
    var v2: u32x4 := vec.const_u32x4(0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A)
    var v3: u32x4 := vec.pack_u64x2(counter, (block_len & 255) + ((flags & 255) << 32))
    let b0: u32x4 = block.u32x4(0)
    let b1: u32x4 = block.u32x4(16)
    let b2: u32x4 = block.u32x4(32)
    let b3_v: u32x4 = block.u32x4(48)
    b3b.rounds(v0, v1, v2, v3, b0, b1, b2, b3_v)
    cv.u32x4(0) := v0 ^ v2
    cv.u32x4(16) := v1 ^ v3
}

extern "C" fn compress_xof(cv, block, block_len, counter, flags, dst) = "{CID_XOF}" {
    let h0: u32x4 = cv.u32x4(0)
    let h1: u32x4 = cv.u32x4(16)
    var v0: u32x4 := h0
    var v1: u32x4 := h1
    var v2: u32x4 := vec.const_u32x4(0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A)
    var v3: u32x4 := vec.pack_u64x2(counter, (block_len & 255) + ((flags & 255) << 32))
    let b0: u32x4 = block.u32x4(0)
    let b1: u32x4 = block.u32x4(16)
    let b2: u32x4 = block.u32x4(32)
    let b3_v: u32x4 = block.u32x4(48)
    b3b.rounds(v0, v1, v2, v3, b0, b1, b2, b3_v)
    dst.u32x4(0) := v0 ^ v2
    dst.u32x4(16) := v1 ^ v3
    dst.u32x4(32) := v2 ^ h0
    dst.u32x4(48) := v3 ^ h1
}
"""
        ode_x86 = """
use vec = "josbuj3ycbq375ahvlrk2xriujgsphdy2bxicdk35dupip6wldla"
use b3b = "53qqwhovhnohrvrncu2vf2z73vbftwxqkadjdlfvlcppmrfaqrdq"

inline fn g512(mut a: u32x4, mut b: u32x4, mut c: u32x4, mut d: u32x4, mx: u32x4, my: u32x4) {
    a := a +% mx
    a := a +% b
    d := vprord(d ^ a, 16)
    c := c +% d
    b := vprord(b ^ c, 12)
    a := a +% my
    a := a +% b
    d := vprord(d ^ a, 8)
    c := c +% d
    b := vprord(b ^ c, 7)
}

inline fn rounds512(mut v0: u32x4, mut v1: u32x4, mut v2: u32x4, mut v3: u32x4, b0: u32x4, b1: u32x4, b2: u32x4, b3_v: u32x4) {
    var m0: u32x4 := uzp1_32(b0, b1)
    var m1: u32x4 := uzp2_32(b0, b1)
    let p2: u32x4 = uzp1_32(b2, b3_v)
    var m2: u32x4 := ext12(p2, p2)
    let p3: u32x4 = uzp2_32(b2, b3_v)
    var m3: u32x4 := ext12(p3, p3)
    unroll r in 0..7 {
        g512(v0, v1, v2, v3, m0, m1)
        v0 := vec.rot_lanes(v0, 3)
        v3 := vec.rot_lanes(v3, 2)
        v2 := vec.rot_lanes(v2, 1)
        g512(v0, v1, v2, v3, m2, m3)
        v0 := vec.rot_lanes(v0, 1)
        v3 := vec.rot_lanes(v3, 2)
        v2 := vec.rot_lanes(v2, 3)
        if r < 6 { b3b.permute_msg(m0, m1, m2, m3) }
    }
}

extern "C" fn compress_in_place(cv, block, block_len, counter, flags) = "{CID_IP}" {
    var v0: u32x4 := cv.u32x4(0)
    var v1: u32x4 := cv.u32x4(16)
    var v2: u32x4 := vec.const_u32x4(0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A)
    var v3: u32x4 := vec.pack_u64x2(counter, (block_len & 255) + ((flags & 255) << 32))
    let b0: u32x4 = block.u32x4(0)
    let b1: u32x4 = block.u32x4(16)
    let b2: u32x4 = block.u32x4(32)
    let b3_v: u32x4 = block.u32x4(48)
    rounds512(v0, v1, v2, v3, b0, b1, b2, b3_v)
    cv.u32x4(0) := v0 ^ v2
    cv.u32x4(16) := v1 ^ v3
}

extern "C" fn compress_xof(cv, block, block_len, counter, flags, dst) = "{CID_XOF}" {
    let h0: u32x4 = cv.u32x4(0)
    let h1: u32x4 = cv.u32x4(16)
    var v0: u32x4 := h0
    var v1: u32x4 := h1
    var v2: u32x4 := vec.const_u32x4(0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A)
    var v3: u32x4 := vec.pack_u64x2(counter, (block_len & 255) + ((flags & 255) << 32))
    let b0: u32x4 = block.u32x4(0)
    let b1: u32x4 = block.u32x4(16)
    let b2: u32x4 = block.u32x4(32)
    let b3_v: u32x4 = block.u32x4(48)
    rounds512(v0, v1, v2, v3, b0, b1, b2, b3_v)
    dst.u32x4(0) := v0 ^ v2
    dst.u32x4(16) := v1 ^ v3
    dst.u32x4(32) := v2 ^ h0
    dst.u32x4(48) := v3 ^ h1
}
"""
        root = os.path.dirname(HERE)
        extra_stores = [os.path.join(root, "examples", "b3stdin", "fast"), os.path.join(root, "examples", "lib")]
        with tempfile.TemporaryDirectory() as tmp:
            for nm, txt in [("ip_arm.acc", ip_arm), ("xof_arm.acc", xof_arm), ("ip_x86.acc", ip_x86), ("xof_x86.acc", xof_x86)]:
                with open(os.path.join(tmp, nm), "w") as f: f.write(txt)
            c_ipa, c_xofa = accord1.ident(ip_arm), accord1.ident(xof_arm)
            c_ipx, c_xofx = accord1.ident(ip_x86), accord1.ident(xof_x86)
            for tgt, src_t, cip, cxof in [("arm64", ode_arm, c_ipa, c_xofa), ("x86_64", ode_x86, c_ipx, c_xofx)]:
                p = os.path.join(tmp, f"b3_{tgt}.ode")
                with open(p, "w") as f: f.write(src_t.replace("{CID_IP}", cip).replace("{CID_XOF}", cxof))
                cmd = [sys.executable, os.path.join(HERE, "ode_tool.py"), "check", p, "--target", tgt, "--verifier", "both", "--store", tmp]
                for st in extra_stores: cmd += ["--store", st]
                r = subprocess.run(cmd, capture_output=True, text=True)
                self.assertEqual(r.returncode, 0, (tgt, r.stdout, r.stderr))
                self.assertIn("shown:", r.stdout + r.stderr)
            # Check that mutated contracts (+32, le32 coeff, le32 idx, where-list) are refused by BOTH verifiers' restates().
            sys.path.insert(0, os.path.join(root, "proof-core"))
            import accord1_random
            old_restated = accord1_random.restated(ip_arm)
            self.assertIsNotNone(old_restated)
            good_lean, good_rust = accord1_random.compared(accord1.bundle(ip_arm), old_restated)
            self.assertEqual(accord1_random.answer(good_lean), "the same contract", good_lean)
            self.assertEqual(accord1_random.answer(good_rust), "the same contract", good_rust)
            for label, old, new in [
                ("add32_swap", "(s[0] + s[1] + mx) mod 2**32", "(s[0] + s[1] + my) mod 2**32"),
                ("le32_coeff", "256 * b[4 * i + 1]", "255 * b[4 * i + 1]"),
                ("le32_offset", "b[4 * i + 1]", "b[4 * i + 2]"),
                ("where_list_xor", "r7[0] xor r7[8]", "r7[0] xor r7[9]"),
            ]:
                bad_txt = ip_arm.replace(old, new, 1)
                self.assertNotEqual(bad_txt, ip_arm, label)
                got_lean, got_rust = accord1_random.compared(accord1.bundle(bad_txt), old_restated)
                self.assertTrue(got_lean.startswith(accord1_random.OTHER), (label, "lean", got_lean))
                self.assertTrue(got_rust.startswith(accord1_random.OTHER), (label, "rust", got_rust))

    def test_blake3_simd_multi_lane(self):
        """Multi-lane SIMD BLAKE3 (4-way NEON on arm64 and 16-way AVX-512 on x86_64) using where-comprehensions, lane indexing, and metArg bounds verify with both verifiers and refuse mutations."""
        core_defs = """accord 1

definition rotr32(x: u32, n: int) = (x * 2**(32 - n)) mod 2**32 + x div 2**n
    requires 0 < n < 32

definition g(s: [4]u32, mx: u32, my: u32) = [a2, b2, c2, d2]
    where a1 = (s[0] + s[1] + mx) mod 2**32
          d1 = rotr32(s[3] xor a1, 16)
          c1 = (s[2] + d1) mod 2**32
          b1 = rotr32(s[1] xor c1, 12)
          a2 = (a1 + b1 + my) mod 2**32
          d2 = rotr32(d1 xor a2, 8)
          c2 = (c1 + d2) mod 2**32
          b2 = rotr32(b1 xor c2, 7)

definition round(s: [16]u32, m: [16]u32) =
    [v4[0], v5[0], v6[0], v7[0], v7[1], v4[1], v5[1], v6[1],
     v6[2], v7[2], v4[2], v5[2], v5[3], v6[3], v7[3], v4[3]]
    where v0 = g([s[0], s[4], s[8], s[12]], m[0], m[1])
          v1 = g([s[1], s[5], s[9], s[13]], m[2], m[3])
          v2 = g([s[2], s[6], s[10], s[14]], m[4], m[5])
          v3 = g([s[3], s[7], s[11], s[15]], m[6], m[7])
          v4 = g([v0[0], v1[1], v2[2], v3[3]], m[8], m[9])
          v5 = g([v1[0], v2[1], v3[2], v0[3]], m[10], m[11])
          v6 = g([v2[0], v3[1], v0[2], v1[3]], m[12], m[13])
          v7 = g([v3[0], v0[1], v1[2], v2[3]], m[14], m[15])

definition permute(m: [16]u32) =
    [m[2], m[6], m[3], m[10], m[7], m[0], m[4], m[13],
     m[1], m[11], m[12], m[5], m[9], m[14], m[15], m[8]]
"""
        g16_acc = core_defs + """
definition lane16(cv: [128]u32, msg: [256]u32, meta: [64]u32, i: int) =
    [r7[0] xor r7[8], r7[1] xor r7[9], r7[2] xor r7[10], r7[3] xor r7[11],
     r7[4] xor r7[12], r7[5] xor r7[13], r7[6] xor r7[14], r7[7] xor r7[15]]
    where s0 = [cv[i], cv[i + 16], cv[i + 32], cv[i + 48], cv[i + 64], cv[i + 80], cv[i + 96], cv[i + 112],
                1779033703, 3144134277, 1013904242, 2773480762,
                meta[i], meta[i + 16], meta[i + 32], meta[i + 48]]
          m0 = list j in 0..<16 of msg[16 * j + i]
          r1 = round(s0, m0)
          m1 = permute(m0)
          r2 = round(r1, m1)
          m2 = permute(m1)
          r3 = round(r2, m2)
          m3 = permute(m2)
          r4 = round(r3, m3)
          m4 = permute(m3)
          r5 = round(r4, m4)
          m5 = permute(m4)
          r6 = round(r5, m5)
          m6 = permute(m5)
          r7 = round(r6, m6)
    requires 0 <= i < 16

definition group16(cv: [128]u32, msg: [256]u32, meta: [64]u32) =
    list k in 0..<128 of lane16(cv, msg, meta, k mod 16)[k div 16]

procedure spec
    takes cv: [128]u32, msg: [256]u32, meta: [64]u32
    may change cv
    may use avx, avx512
    ensures cv = group16(old cv, msg, meta)
"""
        g4_acc = core_defs + """
definition lane4(cv: [32]u32, msg: [64]u32, meta: [16]u32, i: int) =
    [r7[0] xor r7[8], r7[1] xor r7[9], r7[2] xor r7[10], r7[3] xor r7[11],
     r7[4] xor r7[12], r7[5] xor r7[13], r7[6] xor r7[14], r7[7] xor r7[15]]
    where s0 = [cv[i], cv[i + 4], cv[i + 8], cv[i + 12], cv[i + 16], cv[i + 20], cv[i + 24], cv[i + 28],
                1779033703, 3144134277, 1013904242, 2773480762,
                meta[i], meta[i + 4], meta[i + 8], meta[i + 12]]
          m0 = list j in 0..<16 of msg[4 * j + i]
          r1 = round(s0, m0)
          m1 = permute(m0)
          r2 = round(r1, m1)
          m2 = permute(m1)
          r3 = round(r2, m2)
          m3 = permute(m2)
          r4 = round(r3, m3)
          m4 = permute(m3)
          r5 = round(r4, m4)
          m5 = permute(m4)
          r6 = round(r5, m5)
          m6 = permute(m5)
          r7 = round(r6, m6)
    requires 0 <= i < 4

definition group4(cv: [32]u32, msg: [64]u32, meta: [16]u32) =
    list k in 0..<32 of lane4(cv, msg, meta, k mod 4)[k div 4]

procedure spec
    takes cv: [32]u32, msg: [64]u32, meta: [16]u32
    may change cv
    may use 256 bytes of stack
    ensures cv = group4(old cv, msg, meta)
"""
        root = os.path.dirname(HERE)
        fast_dir = os.path.join(root, "examples", "b3stdin", "fast")
        lib_dir = os.path.join(root, "examples", "lib")
        w_hash = subprocess.run([sys.executable, os.path.join(HERE, "ode_tool.py"), "hash", os.path.join(fast_dir, "b3_wide.ode")], capture_output=True, text=True, check=True).stdout.split()[0]
        n4_hash = subprocess.run([sys.executable, os.path.join(HERE, "ode_tool.py"), "hash", os.path.join(fast_dir, "b3_neon4.ode")], capture_output=True, text=True, check=True).stdout.split()[0]
        ode16 = f"""use w = "{w_hash}"
extern "C" fn compress16_avx512(cv, msg, meta) = "{{CID}}" {{
    var v0: u32x16 := cv.u32x16(0)
    var v1: u32x16 := cv.u32x16(64)
    var v2: u32x16 := cv.u32x16(128)
    var v3: u32x16 := cv.u32x16(192)
    var v4: u32x16 := cv.u32x16(256)
    var v5: u32x16 := cv.u32x16(320)
    var v6: u32x16 := cv.u32x16(384)
    var v7: u32x16 := cv.u32x16(448)
    var v8: u32x16 := broadcast_u32x16(0x6A09E667)
    var v9: u32x16 := broadcast_u32x16(0xBB67AE85)
    var v10: u32x16 := broadcast_u32x16(0x3C6EF372)
    var v11: u32x16 := broadcast_u32x16(0xA54FF53A)
    var v12: u32x16 := meta.u32x16(0)
    var v13: u32x16 := meta.u32x16(64)
    var v14: u32x16 := meta.u32x16(128)
    var v15: u32x16 := meta.u32x16(192)
    let m0: u32x16 = msg.u32x16(0)
    let m1: u32x16 = msg.u32x16(64)
    let m2: u32x16 = msg.u32x16(128)
    let m3: u32x16 = msg.u32x16(192)
    let m4: u32x16 = msg.u32x16(256)
    let m5: u32x16 = msg.u32x16(320)
    let m6: u32x16 = msg.u32x16(384)
    let m7: u32x16 = msg.u32x16(448)
    let m8: u32x16 = msg.u32x16(512)
    let m9: u32x16 = msg.u32x16(576)
    let m10: u32x16 = msg.u32x16(640)
    let m11: u32x16 = msg.u32x16(704)
    let m12: u32x16 = msg.u32x16(768)
    let m13: u32x16 = msg.u32x16(832)
    let m14: u32x16 = msg.u32x16(896)
    let m15: u32x16 = msg.u32x16(960)
    w.rounds(16, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
             m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15)
    cv.u32x16(0) := v0 ^ v8
    cv.u32x16(64) := v1 ^ v9
    cv.u32x16(128) := v2 ^ v10
    cv.u32x16(192) := v3 ^ v11
    cv.u32x16(256) := v4 ^ v12
    cv.u32x16(320) := v5 ^ v13
    cv.u32x16(384) := v6 ^ v14
    cv.u32x16(448) := v7 ^ v15
}}
"""
        ode4 = f"""use n4 = "{n4_hash}"
extern "C" fn compress4_neon(cv, msg, meta) = "{{CID}}" {{
    var v0: u32x4 := cv.u32x4(0)
    var v1: u32x4 := cv.u32x4(16)
    var v2: u32x4 := cv.u32x4(32)
    var v3: u32x4 := cv.u32x4(48)
    var v4: u32x4 := cv.u32x4(64)
    var v5: u32x4 := cv.u32x4(80)
    var v6: u32x4 := cv.u32x4(96)
    var v7: u32x4 := cv.u32x4(112)
    var v8: u32x4 := n4.bcast32(0x6A09E667)
    var v9: u32x4 := n4.bcast32(0xBB67AE85)
    var v10: u32x4 := n4.bcast32(0x3C6EF372)
    var v11: u32x4 := n4.bcast32(0xA54FF53A)
    var v12: u32x4 := meta.u32x4(0)
    var v13: u32x4 := meta.u32x4(16)
    var v14: u32x4 := meta.u32x4(32)
    var v15: u32x4 := meta.u32x4(48)
    frame var m0: u32x4 := msg.u32x4(0)
    frame var m1: u32x4 := msg.u32x4(16)
    frame var m2: u32x4 := msg.u32x4(32)
    frame var m3: u32x4 := msg.u32x4(48)
    frame var m4: u32x4 := msg.u32x4(64)
    frame var m5: u32x4 := msg.u32x4(80)
    frame var m6: u32x4 := msg.u32x4(96)
    frame var m7: u32x4 := msg.u32x4(112)
    frame var m8: u32x4 := msg.u32x4(128)
    frame var m9: u32x4 := msg.u32x4(144)
    frame var m10: u32x4 := msg.u32x4(160)
    let m11: u32x4 = msg.u32x4(176)
    let m12: u32x4 = msg.u32x4(192)
    let m13: u32x4 = msg.u32x4(208)
    let m14: u32x4 = msg.u32x4(224)
    let m15: u32x4 = msg.u32x4(240)
    n4.rounds4(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
               m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15)
    cv.u32x4(0) := v0 ^ v8
    cv.u32x4(16) := v1 ^ v9
    cv.u32x4(32) := v2 ^ v10
    cv.u32x4(48) := v3 ^ v11
    cv.u32x4(64) := v4 ^ v12
    cv.u32x4(80) := v5 ^ v13
    cv.u32x4(96) := v6 ^ v14
    cv.u32x4(112) := v7 ^ v15
}}
"""
        with tempfile.TemporaryDirectory() as tmp:
            for nm, txt in [("g16.acc", g16_acc), ("g4.acc", g4_acc)]:
                with open(os.path.join(tmp, nm), "w") as f: f.write(txt)
            for tgt, src_t, acc in [("x86_64", ode16, g16_acc), ("arm64", ode4, g4_acc)]:
                p = os.path.join(tmp, f"g_{tgt}.ode")
                with open(p, "w") as f: f.write(src_t.replace("{CID}", accord1.ident(acc)))
                cmd = [sys.executable, os.path.join(HERE, "ode_tool.py"), "check", p, "--target", tgt, "--verifier", "both", "--store", tmp, "--store", fast_dir, "--store", lib_dir]
                r = subprocess.run(cmd, capture_output=True, text=True)
                self.assertEqual(r.returncode, 0, (tgt, r.stdout, r.stderr))
                self.assertIn("shown:", r.stdout + r.stderr)
            # Causal refusal tests for metArg bounds, comprehension stride, lane index, and output div index.
            sys.path.insert(0, os.path.join(root, "proof-core"))
            import accord1_random
            old_restated = accord1_random.restated(g16_acc)
            good_lean, good_rust = accord1_random.compared(accord1.bundle(g16_acc), old_restated)
            self.assertEqual(accord1_random.answer(good_lean), "the same contract", good_lean)
            self.assertEqual(accord1_random.answer(good_rust), "the same contract", good_rust)
            for label, old, new in [
                ("metarg_tight_bound", "requires 0 <= i < 16", "requires 0 <= i < 8"),
                ("comp_stride", "msg[16 * j + i]", "msg[16 * j + 1]"),
                ("lane_mod", "k mod 16", "k mod 8"),
                ("lane_div", "[k div 16]", "[k div 8]"),
            ]:
                bad_txt = g16_acc.replace(old, new, 1)
                self.assertNotEqual(bad_txt, g16_acc, label)
                got_lean, got_rust = accord1_random.compared(accord1.bundle(bad_txt), old_restated)
                self.assertTrue(got_lean.startswith(accord1_random.OTHER), (label, "lean", got_lean))
                self.assertTrue(got_rust.startswith(accord1_random.OTHER), (label, "rust", got_rust))

    def test_blake3_dynamic_xof_loop(self):
        """Dynamic-length BLAKE3 XOF loop over []u32 calling fixed-size SIMD one_xof (arm64 NEON & x86_64 AVX-512) + causal refusals."""
        root = os.path.dirname(HERE)
        fast_dir = os.path.join(root, "examples", "b3stdin", "fast")
        lib_dir = os.path.join(root, "examples", "lib")
        defs = """accord 1

definition rot32(x: u32, n: int) =
    (x * 2**(32 - n)) mod 2**32 + x div 2**n
    requires 0 < n < 32

definition le32(b: [64]u8, i: int) =
    b[4 * i] + 256 * b[4 * i + 1] + 65536 * b[4 * i + 2] + 16777216 * b[4 * i + 3]
    requires 0 <= i < 16

definition g(s: [4]u32, mx: u32, my: u32) =
    [a2, b2, c2, d2]
    where a1 = (s[0] + s[1] + mx) mod 2**32
          d1 = rot32(s[3] xor a1, 16)
          c1 = (s[2] + d1) mod 2**32
          b1 = rot32(s[1] xor c1, 12)
          a2 = (a1 + b1 + my) mod 2**32
          d2 = rot32(d1 xor a2, 8)
          c2 = (c1 + d2) mod 2**32
          b2 = rot32(b1 xor c2, 7)

definition round(s: [16]u32, m: [16]u32) =
    [v4[0], v5[0], v6[0], v7[0], v7[1], v4[1], v5[1], v6[1],
     v6[2], v7[2], v4[2], v5[2], v5[3], v6[3], v7[3], v4[3]]
    where v0 = g([s[0], s[4], s[8], s[12]], m[0], m[1])
          v1 = g([s[1], s[5], s[9], s[13]], m[2], m[3])
          v2 = g([s[2], s[6], s[10], s[14]], m[4], m[5])
          v3 = g([s[3], s[7], s[11], s[15]], m[6], m[7])
          v4 = g([v0[0], v1[1], v2[2], v3[3]], m[8], m[9])
          v5 = g([v1[0], v2[1], v3[2], v0[3]], m[10], m[11])
          v6 = g([v2[0], v3[1], v0[2], v1[3]], m[12], m[13])
          v7 = g([v3[0], v0[1], v1[2], v2[3]], m[14], m[15])

definition permute(m: [16]u32) =
    [m[2], m[6], m[3], m[10], m[7], m[0], m[4], m[13],
     m[1], m[11], m[12], m[5], m[9], m[14], m[15], m[8]]

definition compress_xof(cv: [8]u32, block: [64]u8, block_len: u8, counter: u64, flags: u8) =
    [r7[0] xor r7[8], r7[1] xor r7[9], r7[2] xor r7[10], r7[3] xor r7[11],
     r7[4] xor r7[12], r7[5] xor r7[13], r7[6] xor r7[14], r7[7] xor r7[15],
     r7[8] xor cv[0], r7[9] xor cv[1], r7[10] xor cv[2], r7[11] xor cv[3],
     r7[12] xor cv[4], r7[13] xor cv[5], r7[14] xor cv[6], r7[15] xor cv[7]]
    where m0 = [le32(block, 0), le32(block, 1), le32(block, 2), le32(block, 3),
                le32(block, 4), le32(block, 5), le32(block, 6), le32(block, 7),
                le32(block, 8), le32(block, 9), le32(block, 10), le32(block, 11),
                le32(block, 12), le32(block, 13), le32(block, 14), le32(block, 15)]
          s0 = [cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
                1779033703, 3144134277, 1013904242, 2773480762,
                counter mod 2**32, counter div 2**32, block_len, flags]
          r1 = round(s0, m0)
          m1 = permute(m0)
          r2 = round(r1, m1)
          m2 = permute(m1)
          r3 = round(r2, m2)
          m3 = permute(m2)
          r4 = round(r3, m3)
          m4 = permute(m3)
          r5 = round(r4, m4)
          m5 = permute(m4)
          r6 = round(r5, m5)
          m6 = permute(m5)
          r7 = round(r6, m6)
"""
        arm_acc = defs + """
procedure spec
    takes cv: [8]u32, block: [64]u8, block_len: u8, start_ctr: u64, flags: u8, dst: []u32
    requires len(dst) mod 16 = 0
    requires start_ctr + len(dst) div 16 < 2**64
    may change dst
    may use 96 bytes of stack
    may reveal len(dst)
    ensures every k in 0..<len(dst) has dst[k] = compress_xof(cv, block, block_len, start_ctr + k div 16, flags)[k mod 16]
"""
        x86_acc = defs + """
procedure spec
    takes cv: [8]u32, block: [64]u8, len_flags: u64, start_ctr: u64, dst: []u32
    requires len(dst) mod 16 = 0
    requires start_ctr + len(dst) div 16 < 2**64
    may change dst
    may use 96 bytes of stack
    may use avx, avx512
    may reveal len(dst)
    ensures every k in 0..<len(dst) has dst[k] = compress_xof(cv, block, len_flags mod 256, start_ctr + k div 16, (len_flags div 256) mod 256)[k mod 16]
"""
        with tempfile.TemporaryDirectory() as tmp:
            for nm, txt in [("xarm.acc", arm_acc), ("xx86.acc", x86_acc)]:
                with open(os.path.join(tmp, nm), "w") as f: f.write(txt)
            cid_arm = accord1.ident(arm_acc)
            cid_x86 = accord1.ident(x86_acc)
            src0, _ = accord1.source(f'extern "C" fn f(cv, block, block_len, start_ctr, flags, dst) = "{cid_arm}" {{}}\n', [tmp])
            xof_fn = [l.split()[2].split("(")[0] for l in src0.splitlines() if l.startswith("spec fn compress_xof_")][0]
            ode_arm = f"""
use vec = "josbuj3ycbq375ahvlrk2xriujgsphdy2bxicdk35dupip6wldla"
use b3b = "53qqwhovhnohrvrncu2vf2z73vbftwxqkadjdlfvlcppmrfaqrdq"

fn one_xof(cv: [8]u32, block: [64]u8, block_len: u64, ctr: u64, flags: u64, out dst: [16]u32)
    ensures dst == {xof_fn}(cv, block, u8(block_len), ctr, u8(flags))
    stack(0)
{{
    let h0: u32x4 = cv.u32x4(0)
    let h1: u32x4 = cv.u32x4(16)
    var v0: u32x4 := h0
    var v1: u32x4 := h1
    var v2: u32x4 := vec.const_u32x4(0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A)
    var v3: u32x4 := vec.pack_u64x2(ctr, (block_len & 255) + ((flags & 255) << 32))
    let b0: u32x4 = block.u32x4(0)
    let b1: u32x4 = block.u32x4(16)
    let b2: u32x4 = block.u32x4(32)
    let b3_v: u32x4 = block.u32x4(48)
    b3b.rounds(v0, v1, v2, v3, b0, b1, b2, b3_v)
    dst.u32x4(0) := v0 ^ v2
    dst.u32x4(16) := v1 ^ v3
    dst.u32x4(32) := v2 ^ h0
    dst.u32x4(48) := v3 ^ h1
}}

extern "C" fn xof_seq_neon(cv, block, block_len, start_ctr, flags, dst) = "{cid_arm}" {{
    let nblocks: u64 = dst.len >> 4
    var i: u64 := 0
    while (i << 4) + 16 <= dst.len
        invariant i <= nblocks
        invariant 16 * nblocks = len(dst)
        invariant every k in 0..<16 * i has dst[k] = compress_xof(cv, block, block_len, start_ctr + k div 16, flags)[k mod 16]
        decreases nblocks - i
    {{
        one_xof(cv, block, block_len, start_ctr + i, flags, out dst + (i << 6))
        i := i + 1
    }}
}}
"""
            ode_x86 = f"""
use vec = "josbuj3ycbq375ahvlrk2xriujgsphdy2bxicdk35dupip6wldla"
use b3b = "53qqwhovhnohrvrncu2vf2z73vbftwxqkadjdlfvlcppmrfaqrdq"

fn one_xof(cv: [8]u32, block: [64]u8, len_flags: u64, ctr: u64, out dst: [16]u32)
    ensures dst == {xof_fn}(cv, block, u8(len_flags), ctr, u8(len_flags >> 8))
    needs(avx, avx512)
    stack(0)
{{
    let h0: u32x4 = cv.u32x4(0)
    let h1: u32x4 = cv.u32x4(16)
    var v0: u32x4 := h0
    var v1: u32x4 := h1
    var v2: u32x4 := vec.const_u32x4(0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A)
    let blen: u64 = len_flags & 255
    let flgs: u64 = (len_flags >> 8) & 255
    var v3: u32x4 := vec.pack_u64x2(ctr, blen + (flgs << 32))
    let b0: u32x4 = block.u32x4(0)
    let b1: u32x4 = block.u32x4(16)
    let b2: u32x4 = block.u32x4(32)
    let b3_v: u32x4 = block.u32x4(48)
    b3b.rounds(v0, v1, v2, v3, b0, b1, b2, b3_v)
    dst.u32x4(0) := v0 ^ v2
    dst.u32x4(16) := v1 ^ v3
    dst.u32x4(32) := v2 ^ h0
    dst.u32x4(48) := v3 ^ h1
}}

extern "C" fn xof_seq_avx512(cv, block, len_flags, start_ctr, dst) = "{cid_x86}" {{
    let nblocks: u64 = dst.len >> 4
    var i: u64 := 0
    while (i << 4) + 16 <= dst.len
        invariant i <= nblocks
        invariant 16 * nblocks = len(dst)
        invariant every k in 0..<16 * i has dst[k] = compress_xof(cv, block, len_flags mod 256, start_ctr + k div 16, (len_flags div 256) mod 256)[k mod 16]
        decreases nblocks - i
    {{
        one_xof(cv, block, len_flags, start_ctr + i, out dst + (i << 6))
        i := i + 1
    }}
}}
"""
            for tgt, src_txt in [("arm64", ode_arm), ("x86_64", ode_x86)]:
                p = os.path.join(tmp, f"xof_{tgt}.ode")
                with open(p, "w") as f: f.write(src_txt)
                cmd = [sys.executable, os.path.join(HERE, "ode_tool.py"), "check", p, "--target", tgt, "--verifier", "both", "--store", tmp, "--store", fast_dir, "--store", lib_dir]
                r = subprocess.run(cmd, capture_output=True, text=True)
                self.assertEqual(r.returncode, 0, (tgt, r.stdout, r.stderr))
                self.assertIn("shown:", r.stdout + r.stderr)
            # Causal refusal: wrong counter in loop body must be refused.
            bad_ode = os.path.join(tmp, "xof_bad.ode")
            with open(bad_ode, "w") as f: f.write(ode_arm.replace("start_ctr + i,", "start_ctr + i + 1,", 1))
            r_bad = subprocess.run([sys.executable, os.path.join(HERE, "ode_tool.py"), "check", bad_ode, "--target", "arm64", "--verifier", "both", "--store", tmp, "--store", fast_dir, "--store", lib_dir], capture_output=True, text=True)
            self.assertNotEqual(r_bad.returncode, 0, "wrong counter in XOF loop must be refused")
            # Causal refusals in restates: dropping counter overflow bound or mutating div/mod stride.
            sys.path.insert(0, os.path.join(root, "proof-core"))
            import accord1_random
            old_restated = accord1_random.restated(x86_acc)
            good_lean, good_rust = accord1_random.compared(accord1.bundle(x86_acc), old_restated)
            self.assertEqual(accord1_random.answer(good_lean), "the same contract", good_lean)
            self.assertEqual(accord1_random.answer(good_rust), "the same contract", good_rust)
            for label, old, new in [
                ("drop_ctr_bound", "requires start_ctr + len(dst) div 16 < 2**64", "requires len(dst) >= 0"),
                ("bad_xof_stride", "k div 16", "k div 8"),
                ("bad_xof_mod", "k mod 16", "k mod 8"),
            ]:
                bad_txt = x86_acc.replace(old, new, 1)
                self.assertNotEqual(bad_txt, x86_acc, label)
                got_lean, got_rust = accord1_random.compared(accord1.bundle(bad_txt), old_restated)
                self.assertTrue(got_lean.startswith(accord1_random.OTHER), (label, "lean", got_lean))
                self.assertTrue(got_rust.startswith(accord1_random.OTHER), (label, "rust", got_rust))

    def test_blake3_recursive_chain_blocks(self):
        """Recursive Accord 1 definition (chain_blocks with decreases and byte slices) verifies compress_blocks on arm64 & x86_64 with both verifiers, plus causal refusals."""
        root = os.path.dirname(HERE)
        fast_dir = os.path.join(root, "examples", "b3stdin", "fast")
        lib_dir = os.path.join(root, "examples", "lib")
        arm_acc = """accord 1

definition rotr32(x: u32, n: int) =
    (x * 2**(32 - n)) mod 2**32 + x div 2**n
    requires 0 < n < 32

definition le32(b: [64]u8, i: int) =
    b[4 * i] + 256 * b[4 * i + 1] + 65536 * b[4 * i + 2] + 16777216 * b[4 * i + 3]
    requires 0 <= i < 16

definition g(s: [4]u32, mx: u32, my: u32) =
    [a2, b2, c2, d2]
    where a1 = (s[0] + s[1] + mx) mod 2**32
          d1 = rotr32(s[3] xor a1, 16)
          c1 = (s[2] + d1) mod 2**32
          b1 = rotr32(s[1] xor c1, 12)
          a2 = (a1 + b1 + my) mod 2**32
          d2 = rotr32(d1 xor a2, 8)
          c2 = (c1 + d2) mod 2**32
          b2 = rotr32(b1 xor c2, 7)

definition round(s: [16]u32, m: [16]u32) =
    [v4[0], v5[0], v6[0], v7[0], v7[1], v4[1], v5[1], v6[1],
     v6[2], v7[2], v4[2], v5[2], v5[3], v6[3], v7[3], v4[3]]
    where v0 = g([s[0], s[4], s[8], s[12]], m[0], m[1])
          v1 = g([s[1], s[5], s[9], s[13]], m[2], m[3])
          v2 = g([s[2], s[6], s[10], s[14]], m[4], m[5])
          v3 = g([s[3], s[7], s[11], s[15]], m[6], m[7])
          v4 = g([v0[0], v1[1], v2[2], v3[3]], m[8], m[9])
          v5 = g([v1[0], v2[1], v3[2], v0[3]], m[10], m[11])
          v6 = g([v2[0], v3[1], v0[2], v1[3]], m[12], m[13])
          v7 = g([v3[0], v0[1], v1[2], v2[3]], m[14], m[15])

definition permute(m: [16]u32) =
    [m[2], m[6], m[3], m[10], m[7], m[0], m[4], m[13],
     m[1], m[11], m[12], m[5], m[9], m[14], m[15], m[8]]

definition compress_cv(cv: [8]u32, block: [64]u8, block_len: u8, counter: u64, flags: u8) =
    [r7[0] xor r7[8], r7[1] xor r7[9], r7[2] xor r7[10], r7[3] xor r7[11],
     r7[4] xor r7[12], r7[5] xor r7[13], r7[6] xor r7[14], r7[7] xor r7[15]]
    where m0 = [le32(block, 0), le32(block, 1), le32(block, 2), le32(block, 3),
                le32(block, 4), le32(block, 5), le32(block, 6), le32(block, 7),
                le32(block, 8), le32(block, 9), le32(block, 10), le32(block, 11),
                le32(block, 12), le32(block, 13), le32(block, 14), le32(block, 15)]
          s0 = [cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
                1779033703, 3144134277, 1013904242, 2773480762,
                counter mod 2**32, counter div 2**32, block_len, flags]
          r1 = round(s0, m0)
          m1 = permute(m0)
          r2 = round(r1, m1)
          m2 = permute(m1)
          r3 = round(r2, m2)
          m3 = permute(m2)
          r4 = round(r3, m3)
          m4 = permute(m3)
          r5 = round(r4, m4)
          m5 = permute(m4)
          r6 = round(r5, m5)
          m6 = permute(m5)
          r7 = round(r6, m6)

definition chain_blocks(cv: [8]u32, src: []u8, k: int, counter: u64, flags: u8) =
    if k = 0 then cv
    else compress_cv(chain_blocks(cv, src, k - 1, counter, flags), src[64 * (k - 1)..<64 * k], 64, counter, flags)
    requires 0 <= k
    requires 64 * k <= len(src)
    decreases k

procedure spec
    takes cv: [8]u32, src: []u8, counter: u64, flags: u8
    requires len(src) mod 64 = 0
    may change cv
    may use 96 bytes of stack
    may reveal len(src)
    ensures cv = chain_blocks(old cv, src, len(src) div 64, counter, flags)
"""
        x86_acc = arm_acc.replace("    may reveal len(src)", "    may use avx, avx512\n    may reveal len(src)")
        with tempfile.TemporaryDirectory() as tmp:
            for nm, txt in [("cb_arm.acc", arm_acc), ("cb_x86.acc", x86_acc)]:
                with open(os.path.join(tmp, nm), "w") as f: f.write(txt)
            cid_arm = accord1.ident(arm_acc)
            cid_x86 = accord1.ident(x86_acc)
            src0, _ = accord1.source(f'extern "C" fn f(cv, src, counter, flags) = "{cid_arm}" {{}}\n', [tmp])
            cv_fn = [l.split()[2].split("(")[0] for l in src0.splitlines() if l.startswith("spec fn compress_cv_")][0]
            def make_ode(cid, needs_line):
                return f"""
use vec = "josbuj3ycbq375ahvlrk2xriujgsphdy2bxicdk35dupip6wldla"
use b3b = "53qqwhovhnohrvrncu2vf2z73vbftwxqkadjdlfvlcppmrfaqrdq"

fn one_block(mut cv: [8]u32, block: [64]u8, counter: u64, flags: u64)
    ensures cv == {cv_fn}(old(cv), block, 64, counter, u8(flags))
    {needs_line}
    stack(0)
{{
    var v0: u32x4 := cv.u32x4(0)
    var v1: u32x4 := cv.u32x4(16)
    var v2: u32x4 := vec.const_u32x4(0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A)
    var v3: u32x4 := vec.pack_u64x2(counter, 64 + ((flags & 255) << 32))
    let b0: u32x4 = block.u32x4(0)
    let b1: u32x4 = block.u32x4(16)
    let b2: u32x4 = block.u32x4(32)
    let b3_v: u32x4 = block.u32x4(48)
    b3b.rounds(v0, v1, v2, v3, b0, b1, b2, b3_v)
    cv.u32x4(0) := v0 ^ v2
    cv.u32x4(16) := v1 ^ v3
}}

extern "C" fn compress_blocks(cv, src, counter, flags) = "{cid}" {{
    let nblocks: u64 = src.len >> 6
    var i: u64 := 0
    while i < nblocks
        invariant i <= nblocks
        invariant 64 * nblocks = len(src)
        invariant cv = chain_blocks(old cv, src, i, counter, flags)
        decreases nblocks - i
    {{
        one_block(mut cv, src + (i << 6), counter, flags)
        i := i + 1
    }}
}}
"""
            for tgt, cid, nl in [("arm64", cid_arm, ""), ("x86_64", cid_x86, "needs(avx, avx512)")]:
                p = os.path.join(tmp, f"cb_{tgt}.ode")
                with open(p, "w") as f: f.write(make_ode(cid, nl))
                r = subprocess.run([sys.executable, os.path.join(HERE, "ode_tool.py"), "check", p, "--target", tgt, "--verifier", "both", "--store", tmp, "--store", fast_dir, "--store", lib_dir], capture_output=True, text=True)
                self.assertEqual(r.returncode, 0, (tgt, r.stdout, r.stderr))
                self.assertIn("shown:", r.stdout + r.stderr)
            # Causal refusal: wrong block stride in loop body.
            bad_ode = os.path.join(tmp, "cb_bad.ode")
            with open(bad_ode, "w") as f: f.write(make_ode(cid_arm, "").replace("i << 6", "i << 5", 1))
            rb = subprocess.run([sys.executable, os.path.join(HERE, "ode_tool.py"), "check", bad_ode, "--target", "arm64", "--verifier", "both", "--store", tmp, "--store", fast_dir, "--store", lib_dir], capture_output=True, text=True)
            self.assertNotEqual(rb.returncode, 0, "wrong block stride must be refused")
            # Causal refusals in restates: slice start, slice end, step, and tighter requires.
            sys.path.insert(0, os.path.join(root, "proof-core"))
            import accord1_random
            old_restated = accord1_random.restated(x86_acc)
            good_lean, good_rust = accord1_random.compared(accord1.bundle(x86_acc), old_restated)
            self.assertEqual(accord1_random.answer(good_lean), "the same contract", good_lean)
            self.assertEqual(accord1_random.answer(good_rust), "the same contract", good_rust)
            for label, old, new in [
                ("slice_start", "64 * (k - 1)..<64 * k", "64 * (k - 1) + 1..<64 * k"),
                ("slice_end", "64 * (k - 1)..<64 * k", "64 * (k - 1)..<64 * k + 1"),
                ("rec_step", "chain_blocks(cv, src, k - 1", "chain_blocks(cv, src, k - 2"),
                ("tight_req", "requires 64 * k <= len(src)", "requires 128 * k <= len(src)"),
            ]:
                bad_txt = x86_acc.replace(old, new, 1)
                self.assertNotEqual(bad_txt, x86_acc, label)
                got_lean, got_rust = accord1_random.compared(accord1.bundle(bad_txt), old_restated)
                self.assertTrue(got_lean.startswith(accord1_random.OTHER), (label, "lean", got_lean))
                self.assertTrue(got_rust.startswith(accord1_random.OTHER), (label, "rust", got_rust))


if __name__ == "__main__":
    unittest.main()
