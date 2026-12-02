"""`*` takes a constant factor, and there is no `*%`: the refusal and the documents say so.

Neither machine's table has a multiply instruction: `a * 3` is shifts and adds, and `a * b` of two
variables is refused. The Quickstart listed `a * b` among the operators (and `a *% b`, which no
compiler of this language ever took), and in the last suite every one of the six cells of one task
lost a round writing a weight times a value. What is tested, on x86-64 and AArch64:

- test_01: a product of two variables is refused where it is written, and the refusal says why and
  what to write; `*%` is refused as no operator of the language;
- test_02: what the refusal says to write is `shown`: one case for each value of the factor, with its
  constant, as jumps and as `select`s;
- test_03: a constant factor, on either side, is lowered as before and `shown`;
- test_04: the tables have no multiply instruction, and the documents say what the compiler takes.
"""
import os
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
import odec

ARCHES = ("x86_64", "arm64")
VERIFIERS = ("odeverify", "verify2")
REFUSAL = ("scalar `*` takes a constant factor (neither machine's table has a multiply instruction): where a factor is one of a "
           "few values, write one case for each with its constant in a small helper `fn` (`if w == 2 { return v * 2 }`, or "
           "`select(w == 2, v * 2, ...)`) rather than nesting two factor ladders in one function; for a 0/1 flag, `select(b == 0, 0, a)`")
NO_WRAP = "no operator `*%`: scalar `*` is exact, and takes a constant factor"

# a value times a weight that is 1, 2, 3 or 4 (the shape of the task the six cells were on)
SCALE_DEF = "def scale(v, w) { if w == 1 then v else if w == 2 then 2 * v else if w == 3 then 3 * v else 4 * v }\n"
SCALE_HEAD = """\
fn f(v: u64, w: u64) -> u64
    requires v < 4294967296, 1 <= w, w <= 4
    returns scale(v, w)
"""
PRODUCT = SCALE_DEF + SCALE_HEAD + """\
    trace depends on w
{
    return w * v
}
"""
CASES_AS_JUMPS = SCALE_DEF + SCALE_HEAD + """\
    trace depends on w
{
    if w == 2 { return v * 2 }
    if w == 3 { return v * 3 }
    if w == 4 { return v * 4 }
    return v
}
"""
CASES_AS_SELECTS = SCALE_DEF + SCALE_HEAD + """\
{
    return select(w == 2, v * 2, select(w == 3, v * 3, select(w == 4, v * 4, v)))
}
"""
CONSTANT = """\
fn f(a: u64) -> u64
    requires a <= 1000
    returns RETURNS
    trace depends on a
{
    return VALUE
}
"""


def lowered(src_text):
    parsed = ode_unified.parse_unified(src_text, src="<mul>", c_abi_fn="f")
    im = [fn for fn in parsed["fns"] if fn["name"] == "f"][0]["impls"]
    return {arch: (tuple(v["lines"]), v.get("hl_err")) for arch, v in im.items()}


class ScalarMulTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.mkdtemp(prefix="ode_scalar_mul_")

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.td, ignore_errors=True)

    def assert_shown(self, src_text, tag):
        for arch in ARCHES:
            src = os.path.join(self.td, f"{tag}.ode")
            with open(src, "w") as f:
                f.write(src_text)
            res = ode_audit.pack_verified(src, None, os.path.join(self.td, f"{tag}_{arch}.o"), os.path.join(self.td, f"{tag}_{arch}.proof"),
                                          fn_name="f", target=arch, c_abi=True, verifier="both")
            self.assertEqual(res["verdict"], "shown", f"{tag} ({arch}): {res}")
            for v in VERIFIERS:
                self.assertTrue(res["verifiers"][v]["ok"], f"{tag} ({arch}): {v}")

    def test_01_a_product_of_two_variables_is_refused_and_told_what_to_write(self):
        for tag, src, line, want in (
            ("two variables", PRODUCT, 7, REFUSAL),
            ("the other way round", PRODUCT.replace("w * v", "v * w"), 7, REFUSAL),
            ("two sums", PRODUCT.replace("w * v", "(w + 1) * (v + 1)"), 7, REFUSAL),
            ("wrapping, two variables", PRODUCT.replace("w * v", "w *% v"), 7, NO_WRAP),
            ("wrapping, a constant", PRODUCT.replace("w * v", "v *% 3"), 7, NO_WRAP),
        ):
            with self.subTest(tag):
                for arch, (_, err) in lowered(src).items():
                    self.assertIsNotNone(err, f"{tag} ({arch})")
                    self.assertTrue(err.endswith(f"line {line}: {want}"), err)

    def test_02_one_case_for_each_value_of_the_factor_is_shown(self):
        for tag, src in (("jumps", CASES_AS_JUMPS), ("selects", CASES_AS_SELECTS)):
            for arch, (lines, err) in lowered(src).items():
                self.assertIsNone(err, f"{tag} ({arch})")
            self.assert_shown(src, "cases_as_" + tag)
        # the forms the refusal gives are in these sources
        self.assertIn("if w == 2 { return v * 2 }", REFUSAL)
        self.assertIn("    if w == 2 { return v * 2 }\n", CASES_AS_JUMPS)
        self.assertIn("select(w == 2, v * 2, ...)", REFUSAL)
        self.assertIn("select(w == 2, v * 2, select(", CASES_AS_SELECTS)

    def test_03_a_constant_factor_is_lowered_as_before(self):
        times3 = {"x86_64": ("mov rax, rdi", "shl rax, 1", "add rax, rdi", "ret"), "arm64": ("mov x12, x0", "lsl x0, x12, 1", "add x0, x0, x12", "ret")}
        want = {
            "a * 3": times3, "3 * a": times3,
            "a * 1": {"x86_64": ("mov rax, rdi", "ret"), "arm64": ("ret",)},
            "a * 0": {"x86_64": ("mov rax, 0", "ret"), "arm64": ("mov x0, 0", "ret")},
        }
        for value, by_arch in want.items():
            src = CONSTANT.replace("VALUE", value).replace("RETURNS", value)
            got = lowered(src)
            self.assertEqual({a: l for a, (l, _) in got.items()}, by_arch, value)
            self.assert_shown(src, "constant_" + value.replace(" ", "").replace("*", "x"))

    def test_04_the_tables_have_no_multiply_and_the_documents_say_what_is_taken(self):
        for target in ARCHES:
            mod = odec._asm_mod(target)
            rows = mod.ROWS if target == "arm64" else [v[0] for v in mod.ROWS.values()]
            self.assertGreater(len(rows), 60, target)
            self.assertFalse([r.name for r in rows if "mul" in r.name.lower() or "mul" in r.asm.lower() or r.name.lower().startswith("madd")], target)
        docs = {}
        for name in ("docs/QUICKSTART.md", "paper/quickstart.typ", "paper/HIGH-LEVEL-ODE-SPEC.md"):
            with open(os.path.join(ROOT, name), encoding="utf-8") as f:
                docs[name] = f.read()
            self.assertNotIn("*%", docs[name], name)
        # ... nor does what the suite tells the coder (`paper/EXPERIMENTS/run_suite.py`)
        sys.path.insert(0, os.path.join(ROOT, "paper", "EXPERIMENTS"))
        import run_suite
        self.assertNotIn("*%", run_suite.SYSTEM_PROMPT)
        for name in ("docs/QUICKSTART.md", "paper/quickstart.typ"):
            self.assertIn("`a * K` (`K` a constant)", docs[name], name)
            self.assertNotIn("`a * b`", docs[name], name)


if __name__ == "__main__":
    unittest.main()
