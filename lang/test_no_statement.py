"""A cast and a value alone are no statements: each says what it is and what to write.

Stored attempts of the last suite wrote `return (v & 63) as u8` and `return (v % 4294967296) as u32`
(the cast of another language), and `g ^ (e & (f ^ g))` as the whole body of an `inline fn` (its value,
with no `return`); all three were told "expected assignment or call statement". What is tested, on
x86-64 and AArch64:

- test_01: `as` and a type after a value is refused as that, where it is written (after a `return`,
  after the value of a `let`, inside parentheses); with the cast left out, as the refusal says, the
  source is `shown`;
- test_02: a value alone on a line is refused as that, with the `return` to write; with the `return`
  written the source is `shown`;
- test_03: what is neither is told what it was told: a variable named `as`, two words in a row, a call
  as a statement (which is a statement).
"""
import os
import re
import shutil
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck")):
    if d not in sys.path:
        sys.path.insert(0, d)

import ode_audit
import ode_unified

TASKS = os.path.join(ROOT, "paper", "EXPERIMENTS", "tasks")
ARCHES = ("x86_64", "arm64")
VERIFIERS = ("odeverify", "verify2")

# a helper that gives a byte (the first attempt's shape), and its caller
LOW6 = """\
inline fn low6(v: u64) -> u8 {
    return RESULT
}
fn f(a: u64) -> u64
    requires a <= 1000
    returns a % 64
    trace depends on a
{
    let r: u64 := low6(a)
    return r
}
"""
SUM = """\
fn f(a: u64, b: u64) -> u64
    requires a <= 100, b <= 100
    returns a + b + 1
    trace depends on a, b
{
    let s := a + b
    LINE
    return r
}
"""
# the second attempt's shape: a cast in a `return` inside an `if`
PICK = """\
fn f(a: u64, b: u64) -> u32
    requires a <= 100, b <= 100
    returns (if b == 1 then a else a + b)
    trace depends on a, b
{
    if b == 1 { return RESULT }
    return a + b
}
"""
# the third attempt's shape: the value of an `inline fn` with no `return`
CH = """\
use spec = "wcnemo3me6sc6h3bhpmf643xiljll7sxguyi3eyguff6p36gx6yq"  // sha256_4way_spec.ode
def ch4(w) { [spec.ch(w[i], w[i + 4], w[i + 8]) for i in 0..4] }
inline fn ch(e: u32x4, f: u32x4, g: u32x4) -> u32x4 {
    BODY
}
fn f(out: 16 bytes, inp: 48 bytes)
    requires disjoint(out, inp, 1)
    ensures out = bytes_of(ch4(words(inp)))
{
    let e: u32x4 := inp.u32x4(0)
    let f2: u32x4 := inp.u32x4(16)
    let g: u32x4 := inp.u32x4(32)
    out.u32x4(0) := ch(e, f2, g)
}
"""


def cast(ty):
    return f"`as {ty}` is no part of the language: leave it out (a type is said where a variable is bound, `let x: u8 := ...`, and for a function's result, `-> u8`)"


def alone(value):
    return f"`{value}` is a value, and a value alone is no statement: give it as the result (`return {value}`) or bind it (`let x := {value}`)"


class NoStatementTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.mkdtemp(prefix="ode_no_statement_")

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.td, ignore_errors=True)

    def refusal(self, src_text):
        try:
            parsed = ode_unified.parse_unified(src_text, src="<ns>", c_abi_fn="f", stores=(TASKS,))
        except ode_unified.UnifiedErr as e:
            return str(e)
        errs = {im.get("hl_err") for fn in parsed["fns"] for im in fn["impls"].values()}
        self.assertEqual(len(errs), 1, errs)
        self.assertNotIn(None, errs, src_text)
        return errs.pop()

    def assert_shown(self, src_text, tag):
        for arch in ARCHES:
            src = os.path.join(self.td, f"{tag}.ode")
            with open(src, "w") as f:
                f.write(src_text)
            res = ode_audit.pack_verified(src, None, os.path.join(self.td, f"{tag}_{arch}.o"), os.path.join(self.td, f"{tag}_{arch}.proof"),
                                          fn_name="f", target=arch, c_abi=True, verifier="both", stores=(TASKS,))
            self.assertEqual(res["verdict"], "shown", f"{tag} ({arch}): {res}")
            for v in VERIFIERS:
                self.assertTrue(res["verifiers"][v]["ok"], f"{tag} ({arch}): {v}")

    def test_01_a_cast_is_refused_as_that_and_left_out_the_source_is_shown(self):
        # (the source with the cast, its line, the type, the same with the cast left out)
        cases = (
            ("return_u8", LOW6.replace("RESULT", "(v & 63) as u8"), 2, "u8", LOW6.replace("RESULT", "(v & 63)")),
            ("return_in_if", PICK.replace("RESULT", "(a % 4294967296) as u32"), 6, "u32", PICK.replace("RESULT", "(a % 4294967296)")),
            ("let_value", SUM.replace("LINE", "let r := (s + 1) as u64"), 7, "u64", SUM.replace("LINE", "let r := (s + 1)")),
            ("let_name", SUM.replace("LINE", "let r := s as u64 + 1"), 7, "u64", SUM.replace("LINE", "let r := s + 1")),
            ("inside", SUM.replace("LINE", "let r := (s as u64) + 1"), 7, "u64", SUM.replace("LINE", "let r := (s) + 1")),
            ("usize", SUM.replace("LINE", "let r := (s + 1) as usize"), 7, "usize", SUM.replace("LINE", "let r := (s + 1)")),
            ("number", SUM.replace("LINE", "let r := (s + 1) as number"), 7, "number", SUM.replace("LINE", "let r := (s + 1)")),
            ("after_a_number", SUM.replace("LINE", "let r := s + 1 as u64"), 7, "u64", SUM.replace("LINE", "let r := s + 1")),
            ("after_a_bracket", SUM.replace("    LINE\n    return r\n", "    return s + 1 as u8\n"), 7, "u8", SUM.replace("    LINE\n    return r\n", "    return s + 1\n")),
        )
        for tag, bad, line, ty, good in cases:
            with self.subTest(tag):
                err = self.refusal(bad)
                self.assertTrue(err.endswith(f"line {line}: {cast(ty)}"), err)
                self.assertEqual(re.sub(rf" as {ty}\b", "", bad), good)     # the cast left out, and nothing else
                self.assert_shown(good, "cast_" + tag)
        err = self.refusal(CH.replace("out.u32x4(0) := ch(e, f2, g)", "out.u32x4(0) := ch(e, f2, g) as u32x4").replace("BODY", "return g ^ (e & (f ^ g))"))
        self.assertTrue(err.endswith(f"line 13: {cast('u32x4')}"), err)
        # the two places the refusal names for a type
        self.assert_shown(SUM.replace("LINE", "let r: u64 := s + 1"), "let_typed")
        self.assert_shown(LOW6.replace("RESULT", "v & 63").replace("let r: u64 := low6(a)", "let x: u8 := low6(a)\n    let r: u64 := x"), "let_u8")

    def test_02_a_value_alone_is_refused_as_that_and_returned_the_source_is_shown(self):
        value = "g ^ (e & (f ^ g))"
        err = self.refusal(CH.replace("BODY", value))
        self.assertTrue(err.endswith(f"line 4: {alone(value)}"), err)
        given = re.findall(r"\(`(return [^`]+)`\)", err)
        self.assertEqual(given, ["return " + value])
        self.assert_shown(CH.replace("BODY", given[0]), "value_returned")
        # a name alone; a value alone before other statements (bound, as the refusal says, it is a statement)
        err = self.refusal(SUM.replace("LINE", "s\n    let r := s + 1"))
        self.assertTrue(err.endswith(f"line 7: {alone('s')}"), err)
        err = self.refusal(SUM.replace("LINE", "s + 1\n    let r := s + 1"))
        self.assertTrue(err.endswith(f"line 7: {alone('s + 1')}"), err)
        self.assert_shown(SUM.replace("LINE", "let x := s + 1\n    let r := x"), "value_bound")
        # the whole body of a function; a value alone in a block of one line
        whole = SUM.replace("    let s := a + b\n    LINE\n    return r\n", "    a + b + 1\n")
        err = self.refusal(whole)
        self.assertTrue(err.endswith(f"line 6: {alone('a + b + 1')}"), err)
        self.assert_shown(whole.replace("    a + b + 1\n", "    return a + b + 1\n"), "whole_body_returned")
        err = self.refusal(PICK.replace("return RESULT", "a"))
        self.assertTrue(err.endswith("line 6: a value alone is no statement: give it as the result (`return ...`) or bind it (`let x := ...`)"), err)
        err = self.refusal(PICK.replace("{ return RESULT }", "{ a\n    }"))                 # the brace before it on its line
        self.assertTrue(err.endswith("line 6: a value alone is no statement: give it as the result (`return ...`) or bind it (`let x := ...`)"), err)
        # a value over two lines: what the line holds is not the value, and nothing is said of it
        err = self.refusal(SUM.replace("LINE", "s +\n        1\n    let r := s + 1"))
        self.assertTrue(err.endswith("line 7: expected assignment or call statement"), err)
        # a value that begins with a parenthesis is told what it was told
        err = self.refusal(CH.replace("BODY", "(" + value + ")"))
        self.assertTrue(err.endswith("line 4: unexpected token '(' at start of statement (bind expressions with `let x := (...)` or `return (...)`, "
                                     "and omit outer parentheses around `if`/`while` conditions)"), err)

    def test_03_what_is_neither_is_told_what_it_was_told(self):
        named_as = SUM.replace("    let s := a + b\n    LINE\n", "    var as: u64 := a + b\n    as := as + 1\n    let r := as\n")
        self.assertIn("var as: u64", named_as)
        self.assert_shown(named_as, "a_variable_named_as")
        err = self.refusal(SUM.replace("LINE", "frobnicate s\n    let r := s + 1"))
        self.assertTrue(err.endswith("line 7: expected assignment or call statement"), err)
        err = self.refusal(SUM.replace("LINE", "s as\n    let r := s + 1"))
        self.assertTrue(err.endswith("line 7: expected assignment or call statement"), err)
        # `as` and a type with no value before it on the line is no cast
        err = self.refusal(SUM.replace("LINE", "as u64\n    let r := s + 1"))
        self.assertTrue(err.endswith("line 7: expected assignment or call statement"), err)
        # a body for both machines that holds instructions is told to say its machine, as before
        err = self.refusal(SUM.replace("    let s := a + b\n    LINE\n    return r\n", "    mov rax, rdi\n    ret\n"))
        self.assertTrue(err.endswith("line 6: inside `fn f`, expected `for <arch> ... { ... }`, got 'mov rax, rdi'"), err)


if __name__ == "__main__":
    unittest.main()
