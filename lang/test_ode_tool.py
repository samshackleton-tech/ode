#!/usr/bin/env python3
"""End-to-end CLI tests for `lang/ode_tool.py` on pure Ode 2.0 `.ode` and `.ocl` files."""
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TOOL = os.path.join(HERE, "ode_tool.py")
VERIFY2_BIN = os.path.join(ROOT, "proof-core", "verify2-rs", "target", "release", "ode-verify2")

ALL_ZERO_SRC = """\
spec fn zeros_from(a: &[u8], i: nat) -> bool
    requires i <= a.len
    decreases a.len - i
{
    if i == a.len { true }
    else if a[i] != 0 { false }
    else { zeros_from(a, i + 1) }
}

extern "C" fn all_zero(a: &[trace u8]) -> trace bool
    ensures result == zeros_from(a, 0)
    stack(0)
{
    for i in 0..a.len
        invariant zeros_from(a, i) == zeros_from(a, 0)
    {
        if a[i] != 0 { return false }
    }
    return true
}
"""

BUGGY_SRC = ALL_ZERO_SRC.replace("return false", "return true")


def _run(*args, stdin_text=None):
    return subprocess.run(
        [sys.executable, TOOL, *args],
        input=stdin_text,
        capture_output=True,
        text=True,
    )


class TestOdeToolCLI(unittest.TestCase):
    def test_loop_assumption_is_not_the_measure(self):
        src = """extern "C" fn head_case(n: trace u64) -> trace u64
    requires n <= 8
    ensures result == (if n == 0 { 0 } else { 1 })
    stack(0)
{
    var i: trace u64 := 0
    var j: trace u64 := 0
    while i < n
        invariant i <= n, j == (if i == 0 { 0 } else { 1 })
        decreases n - i
    {
        j := 1
        i := i + 1
    }
    return j
}
"""
        joined = """extern "C" fn head_case(n: trace u64) -> trace u64
    ensures result == (if n == 0 { 0 } else { 1 })
    stack(0)
{
    var j: trace u64 := 0
    if n != 0 { j := 1 }
    join invariant j <= 1, j == (if n == 0 { 0 } else { 1 })
    return j
}"""
        fact = "j == (if i == 0 { 0 } else { 1 })"
        missing_bound = src.replace("i <= n, " + fact, "j <= 1")
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "head_case.ode"
            for arch in ("x86_64", "arm64"):
                for text in (src, joined, missing_bound):
                    with path.open("w", encoding="utf-8") as f:
                        f.write(text)
                    r = _run("pack", str(path), "--c-abi", "--fn", "head_case", "--target", arch,
                             "--verifier", "both", "--out", str(path.with_suffix(".o")),
                             "--proof", str(path.with_suffix(".proof")))
                    msg = r.stdout + r.stderr
                    self.assertEqual(r.returncode, 1, msg)
                    self.assertNotIn("maintains", msg)
                    if text == src:
                        self.assertIn("while assuming `invariant` `" + fact + "`", msg)
                        self.assertIn("guard has not run", msg)
                        self.assertNotIn("must be >= 0", msg)
                    elif text == joined:
                        self.assertIn("head_case.ode:7, pc", msg)
                        self.assertNotIn("| return j", msg)
                        self.assertIn("`join` at line 7", msg)
                        self.assertIn("while assuming `invariant` `j == (if n == 0 { 0 } else { 1 })`", msg)
                    else:
                        self.assertIn("`decreases n - i` must be >= 0", msg)
                        self.assertNotIn("while assuming", msg)

    def test_01_hash_canon_advise_check_pack_audit_spec_test_refute(self):
        with tempfile.TemporaryDirectory(prefix="odetool2_") as td:
            src_p = Path(td) / "all_zero.ode"
            src_p.write_text(ALL_ZERO_SRC, encoding="utf-8")
            bad_p = Path(td) / "bad.ode"
            bad_p.write_text(BUGGY_SRC, encoding="utf-8")

            # 1. hash
            rh = _run("hash", str(src_p))
            self.assertEqual(rh.returncode, 0, rh.stderr)
            self.assertRegex(rh.stdout.split()[0], r"^[a-z2-7]{52}$")

            # 2. canon (--json, --out-dir, --glossary-out)
            g_p = Path(td) / "glossary.json"
            rc = _run("canon", str(src_p), "--fn", "all_zero", "--target", "x86_64",
                      "--out-dir", td, "--glossary-out", str(g_p), "--json")
            self.assertEqual(rc.returncode, 0, rc.stderr)
            cdata = json.loads(rc.stdout)
            cid = cdata["contract_id"]
            self.assertRegex(cid, r"^[a-z2-7]{52}$")
            ocl_p = Path(cdata["ocl_path"])
            self.assertTrue(ocl_p.is_file())

            # 3. spec-test on both .ode and canonical .ocl + glossary
            rs1 = _run("spec-test", str(src_p), "--call", "zeros_from", "--arg", "[0, 0, 0]", "--arg", "0")
            self.assertEqual(rs1.returncode, 0, rs1.stderr)
            self.assertEqual(json.loads(rs1.stdout), 1)
            rs2 = _run("spec-test", str(ocl_p), "--glossary", str(g_p),
                       "--call", "zeros_from", "--arg", "[0, 7, 0]", "--arg", "0")
            self.assertEqual(rs2.returncode, 0, rs2.stderr)
            self.assertEqual(json.loads(rs2.stdout), 0)

            # 4. advise --asm --target x86_64 and arm64
            for arch in ("x86_64", "arm64"):
                ra = _run("advise", str(src_p), "--target", arch, "--asm")
                self.assertEqual(ra.returncode, 0, f"{arch}: {ra.stderr}")
                self.assertIn("all_zero", ra.stdout)

            # 5. check
            rk = _run("check", str(src_p), "--target", "x86_64")
            self.assertEqual(rk.returncode, 0, rk.stdout + rk.stderr)
            self.assertIn("shown:", rk.stdout)

            # 6. pack + audit (both ISAs, both verifiers if verify2 built)
            vmode = "both" if os.path.exists(VERIFY2_BIN) else "odeverify"
            cids = {}
            for arch in ("x86_64", "arm64"):
                out_o = Path(td) / f"az_{arch}.o"
                out_p = Path(td) / f"az_{arch}.proof"
                rp = _run("pack", str(src_p), "--fn", "all_zero", "--target", arch,
                          "--out", str(out_o), "--proof", str(out_p), "--verifier", vmode, "--json")
                self.assertEqual(rp.returncode, 0, f"{arch}: {rp.stdout}\n{rp.stderr}")
                pdata = json.loads(rp.stdout)
                self.assertEqual(pdata["verdict"], "shown")
                cids[arch] = pdata["contract_b32"]

                rau = _run("audit", str(out_o), "--proof", str(out_p),
                           "--expect-contract", cid, "--show-contract", "--glossary", str(g_p),
                           "--verifier", vmode)
                self.assertEqual(rau.returncode, 0, rau.stdout + rau.stderr)
                self.assertIn("shown", rau.stdout)
                self.assertIn("zeros_from", rau.stdout)
            self.assertEqual(cids["x86_64"], cid)
            self.assertEqual(cids["arm64"], cid)

            # 7. refute catches buggy implementation without invoking Lean
            rref = _run("refute", str(bad_p), "--target", "x86_64", "--json")
            self.assertEqual(rref.returncode, 1, rref.stdout + rref.stderr)

            # 8. compare
            rcmp = _run("compare", str(src_p), str(src_p), "--fn", "all_zero", "--target", "x86_64")
            self.assertEqual(rcmp.returncode, 0, rcmp.stderr)

            # 9. serve (persistent JSON-lines worker)
            req_line = json.dumps({"cmd": "advise", "source": str(src_p), "fn": "all_zero", "target": "x86_64"}) + "\n"
            rsrv = _run("serve", stdin_text=req_line)
            self.assertEqual(rsrv.returncode, 0, rsrv.stderr)
            resp = json.loads(rsrv.stdout.strip())
            self.assertTrue(resp["ok"], resp)


if __name__ == "__main__":
    unittest.main()
