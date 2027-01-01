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


if __name__ == "__main__":
    unittest.main()
