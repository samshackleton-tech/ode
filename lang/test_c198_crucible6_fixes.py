"""Causal tests for Crucible Run 6 Step 7/8 compiler and diagnostic fixes."""
import pathlib
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "lang"))
sys.path.insert(0, str(ROOT / "proof-core"))
import hl_inline  # noqa: E402
import ode_audit  # noqa: E402
import ode_tool  # noqa: E402
import ode_unified  # noqa: E402


class TestCrucible6Fixes(unittest.TestCase):
    def _pack(self, src: str, arch: str):
        with tempfile.TemporaryDirectory() as td:
            ode_p = pathlib.Path(td) / "t.ode"
            obj_p = pathlib.Path(td) / "t.o"
            proof_p = pathlib.Path(td) / "t.proof"
            ode_p.write_text(src, encoding="utf-8")
            return ode_audit.pack_verified(
                str(ode_p),
                out_obj=str(obj_p),
                out_proof=str(proof_p),
                target=arch,
                verifier="both",
            )

    def test_01_stack_decl_stmt_inside_inline_fn_both_isas(self):
        # Crucible 6 gpt-6.2-astra arm64 exp_selfload R3 regression:
        # `stack(arm64) n0` / `stack(x86_64) n0` inside an `inline fn` crashed
        # `_subst_inline_stmts` with `internal: unhandled statement StackDeclStmt`.
        src = """
def step_spec(a, b) {
    a + b + 1
}

fn add_one(x: u64, y: u64) -> u64
    requires x < 1000, y < 1000
    returns step_spec(x, y) below 2001
    trace depends on nothing
{
    return x + y + 1
}

inline fn bump(var a: u64, b: u64) {
    let n0 := add_one(a, b)
    stack(arm64) n0
    stack(x86_64) n0
    a := n0
}

fn loop_bump(x: u64, y: u64) -> u64
    requires x < 100, y < 100
    returns step_spec(x, y)
    trace depends on nothing
{
    var acc: u64 := x
    stack(arm64) y
    stack(x86_64) y
    bump(acc, y)
    return acc
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                res = self._pack(src, arch)
                self.assertEqual(res.get("verdict"), "shown", f"{arch}: {res}")

    def test_02_inline_fn_comma_requires_and_disjoint_diag(self):
        # 1. Comma-separated `requires a < 100, b < 100` on an `inline fn` must split cleanly
        #    into separate check facts and verify on both ISAs.
        ok_src = """
inline fn add_pair(a: u64, b: u64) -> u64
    requires a < 100, b < 100
    returns a + b
{
    return a + b
}

fn use_pair(x: u64, y: u64) -> u64
    requires x < 50, y < 50
    returns x + y
    trace depends on nothing
{
    return add_pair(x, y)
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch, case="comma_requires"):
                res = self._pack(ok_src, arch)
                self.assertEqual(res.get("verdict"), "shown", f"{arch}: {res}")

        # 1b. Direct `parse_hl_inline` callers also split comma-separated `requires`.
        direct_inl = hl_inline.parse_hl_inline(
            "inline fn add_pair(a: u64, b: u64) -> u64\n  requires a < 100, b < 100\n  returns a + b\n{\n  return a + b\n}\n",
            1,
            src="direct.ode",
        )
        self.assertEqual(direct_inl.requires, ("a < 100", "b < 100"))

        # 2. `requires disjoint(...)` on an `inline fn` must fail at parse/compile time
        #    with a clear message instead of emitting `fact disjoint(...)` to the verifier.
        bad_src = """
inline fn bad_inl(out: 16 bytes, inp: 16 bytes)
    requires disjoint(out, inp, 1)
{
    out[0] := inp[0]
}

fn entry(out: 16 bytes, inp: 16 bytes)
    requires disjoint(out, inp, 1)
    ensures out = inp
    trace depends on nothing
{
    bad_inl(out, inp)
}
"""
        with self.assertRaises(Exception) as cm:
            ode_unified.parse_unified(bad_src, "bad_inl.ode", target="x86_64")
        msg = str(cm.exception)
        self.assertIn("disjoint", msg)
        self.assertIn("inline fn", msg)

    def test_03_requires_single_eq_buffer_image_diag(self):
        # Crucible 6 gpt-6.2-sol x86_64 exp_prompt R3 regression:
        # `requires ct = ct_image(...)` previously failed inside the generated combined spec
        # with cryptic `line 1061: name expected, not '='`.
        bad_src = """
def img(a) {
    [a[i] for i in 0..4]
}

fn bad_req(out: 4 bytes, inp: 4 bytes, ct: 4 bytes)
    requires disjoint(out, inp, 1), disjoint(out, ct, 1)
    requires ct = img(inp)
    ensures out = img(inp)
    trace depends on nothing
{
    unroll i in 0..4 {
        out[i] := ct[i]
    }
}
"""
        with self.assertRaises(Exception) as cm:
            ode_unified.parse_unified(bad_src, "bad_req.ode", target="x86_64")
        msg = str(cm.exception)
        self.assertIn("single `=` in `requires`", msg)
        self.assertIn("line 6", msg)

    def test_04_ode_tool_depth_and_sequential_writes_hints(self):
        h1 = ode_tool._diagnostic_hint(
            "refused: definitions opened one inside another, too many deep",
            "x86_64",
        )
        self.assertIsNotNone(h1)
        self.assertIn("maintains v == spec_fn(...)", h1)

        h2 = ode_tool._diagnostic_hint(
            "refused: a place: where the written places begin is not known by a number from where they began before",
            "x86_64",
        )
        self.assertIsNotNone(h2)
        self.assertIn("start the second loop at `end`", h2)


if __name__ == "__main__":
    unittest.main()
