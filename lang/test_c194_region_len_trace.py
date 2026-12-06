"""Causal tests for Part B (region-length trace agreement at entry & call boundaries)."""
import os
import pathlib
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "lang"))
import ode_audit  # noqa: E402


class TestRegionLenTrace(unittest.TestCase):
    def _pack(self, src: str, arch: str):
        with tempfile.TemporaryDirectory() as td:
            ode_p = pathlib.Path(td) / "t.ode"
            obj_p = pathlib.Path(td) / "t.o"
            ode_p.write_text(src, encoding="utf-8")
            return ode_audit.pack_verified(
                str(ode_p),
                out_obj=str(obj_p),
                out_proof=str(pathlib.Path(td) / "t.proof"),
                target=arch,
                verifier="both",
            )

    def test_01_region_len_loop_without_trace_depends_on_n(self):
        src = """
fn count_len(a: n bytes, n: u64) -> u64
    requires n <= 1000
    returns n
    trace depends on nothing
{
    var acc: u64 := 0
    for i in 0..n
        maintains acc == i
    {
        acc := acc + 1
    }
    return acc
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                res = self._pack(src, arch)
                self.assertEqual(res.get("verdict"), "shown", f"{arch}: {res}")

    def test_02_caller_passing_hidden_scalar_as_callee_len_refused(self):
        src = """
fn count_len(a: n bytes, n: u64) -> u64
    requires n <= 1000
    returns n
    trace depends on nothing
{
    var acc: u64 := 0
    for i in 0..n
        maintains acc == i
    {
        acc := acc + 1
    }
    return acc
}

fn bad_caller(a: n bytes, n: u64, k: u64) -> u64
    requires n <= 1000
    requires k <= n
    returns k
    trace depends on nothing
{
    return count_len(a, k)
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                with self.assertRaises(ode_audit.PackProofError):
                    res = self._pack(src, arch)
                    if res.get("verdict") != "shown":
                        raise RuntimeError(res)

    def test_03_non_len_scalar_branch_still_refused(self):
        src = """
fn bad_non_len(a: n bytes, n: u64, k: u64) -> u64
    requires n <= 1000
    requires k <= n
    returns if k == 0 then 1 else 2
    trace depends on nothing
{
    if k == 0 {
        return 1
    }
    return 2
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                with self.assertRaises(ode_audit.PackProofError):
                    res = self._pack(src, arch)
                    if res.get("verdict") != "shown":
                        raise RuntimeError(res)


if __name__ == "__main__":
    unittest.main()
