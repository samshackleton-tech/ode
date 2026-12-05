#!/usr/bin/env python3
"""Causal tests for Task 2:
  2A. Semantic equality (`plainEq`) & zero-identity (`constOf == 0`) in bitwise XOR
      across `Core.lean` (`odeverify`), `SoundStep.lean`, and `verify2-rs` (`ode-verify2`).
  2B. Human-readable `vN` variable provenance (`where:`) in `need entail` / `need compare`
      diagnostics via `Advice.lean` (`odeprove --locate`) and `lang/ode_tool.py`.
"""
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LANG = os.path.join(ROOT, "lang")
KCHECK = os.path.join(ROOT, "kcheck")
TASKS = os.path.join(ROOT, "paper", "EXPERIMENTS", "tasks")
STD = os.path.join(ROOT, "std")

for p in (HERE, LANG, KCHECK):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit


def _run_tool(cmd, args):
    return subprocess.run(
        [sys.executable, os.path.join(LANG, "ode_tool.py"), cmd] + args,
        capture_output=True, text=True,
    )


XOR_CONGRUENCE_SRC = """fn xor_eq_identity(x: u64, a: u64, b: u64, z: u64) -> u64
    requires x < 256, a < 256, b < 256, a <= b, b <= a, z <= 0
    returns (x ^ b) below 256
    trace depends on x, a, b, z
{
    let t: u64 := x ^ a
    return t ^ z
}

fn xor_self_cancel(x: u64, y: u64) -> u64
    requires x < 256, y < 256, x <= y, y <= x
    returns 0 below 2
    trace depends on x, y
{
    return x ^ y
}
"""

XOR_NEG_SRC = """fn xor_bad(x: u64, a: u64, b: u64) -> u64
    requires x < 256, a < 256, b < 256
    returns (x ^ b) below 256
    trace depends on x, a, b
{
    return x ^ a
}
"""

XT_PROVENANCE_SRC = """use spec = "6e3axxtscwljkxjwsfovynnuvj6z6qzmrzp5r6z4hw6eu7ch56eq"

fn xt(a: u64) -> u64
    requires a < 256
    returns spec.xtime(a) below 256
{
    let hi := a >> 7
    return ((a << 1) & 255) ^ (hi * 27)
}
"""

COMPARE_PROVENANCE_SRC = """def tag_of(x) {
    if x == 1 then 10 else 20
}
fn bad_cmp(buf: n bytes, n: number) -> u64
    requires n >= 1, n <= 16
    returns tag_of(buf[0]) below 32
    trace depends on buf, n
{
    return 10
}
"""


class TestEntailProvenanceAndXor(unittest.TestCase):
    def test_01_xor_plain_eq_and_zero_dual_verified(self):
        with tempfile.TemporaryDirectory(prefix="t2_xor_") as td:
            p = os.path.join(td, "xor_eq.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(XOR_CONGRUENCE_SRC)
            for fn in ("xor_eq_identity", "xor_self_cancel"):
                for arch in ("x86_64", "arm64"):
                    out_o = os.path.join(td, f"{fn}_{arch}.o")
                    out_p = out_o + ".proof"
                    r = _run_tool("pack", [
                        p, "--fn", fn, "--target", arch, "--c-abi",
                        "--verifier", "both",
                        "--out", out_o, "--proof", out_p,
                    ])
                    self.assertEqual(r.returncode, 0, f"{fn}/{arch}:\n{r.stdout}\n{r.stderr}")
                    self.assertIn("shown", r.stdout + r.stderr)

    def test_02_xor_unequal_operands_refused(self):
        with tempfile.TemporaryDirectory(prefix="t2_neg_") as td:
            p = os.path.join(td, "xor_neg.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(XOR_NEG_SRC)
            r = _run_tool("check", [p, "--fn", "xor_bad", "--target", "x86_64"])
            self.assertNotEqual(r.returncode, 0, f"expected refusal, got:\n{r.stdout}\n{r.stderr}")

    def test_03_need_entail_shows_var_provenance(self):
        with tempfile.TemporaryDirectory(prefix="t2_prov_") as td:
            p = os.path.join(td, "xt.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(XT_PROVENANCE_SRC)
            r = _run_tool("check", [
                p, "--fn", "xt", "--target", "x86_64",
                "--store", TASKS, "--store", STD,
            ])
            out = r.stdout + "\n" + r.stderr
            self.assertNotEqual(r.returncode, 0)
            self.assertIn("where:", out, f"missing `where:` provenance in:\n{out}")
            where_block = out.split("where:", 1)[1]
            self.assertIn("^", where_block, f"missing xor provenance inside `where:` block:\n{where_block}")

    def test_04_need_compare_shows_byte_provenance(self):
        with tempfile.TemporaryDirectory(prefix="t2_cmp_") as td:
            p = os.path.join(td, "cmp.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(COMPARE_PROVENANCE_SRC)
            r = _run_tool("check", [p, "--fn", "bad_cmp", "--target", "x86_64"])
            out = r.stdout + "\n" + r.stderr
            self.assertNotEqual(r.returncode, 0)
            self.assertIn("where:", out, f"missing `where:` provenance in:\n{out}")
            where_block = out.split("where:", 1)[1]
            self.assertIn("buf[", where_block, f"missing byte provenance inside `where:` block:\n{where_block}")

    def test_05_sparse_row_parser_rejects_negative_indices(self):
        sys.path.insert(0, os.path.join(ROOT, "lang"))
        import ode_tool
        self.assertIsNone(ode_tool._parse_sparse_row_tokens(["0", "-1:5"]))
        self.assertIsNone(ode_tool._parse_sparse_row_tokens(["0", "-99:1"]))
        self.assertEqual(ode_tool._parse_sparse_row_tokens(["7", "0:2", "2:-3"]), [7, 2, 0, -3])

    def test_06_xor_flat_assoc_comm_and_multi_cancel_dual_verified(self):
        """Flat associative/commutative/multi-cancelling XOR normalization matches re-associated
        and permuted XOR trees (as in AES MixColumns) across both `odeverify` and `ode-verify2`."""
        src = (
            "fn xor_assoc_4(a: u64, b: u64, c: u64, d: u64) -> u64\n"
            "    requires a < 256, b < 256, c < 256, d < 256\n"
            "    returns ((d ^ b) ^ (a ^ c)) below 256\n"
            "    trace depends on nothing\n"
            "{\n"
            "    let t1: u64 := a ^ b\n"
            "    let t2: u64 := t1 ^ c\n"
            "    return t2 ^ d\n"
            "}\n\n"
            "fn xor_multi_cancel(a: u64, b: u64, c: u64) -> u64\n"
            "    requires a < 256, b < 256, c < 256\n"
            "    returns c below 256\n"
            "    trace depends on nothing\n"
            "{\n"
            "    let t1: u64 := (a ^ b) ^ c\n"
            "    let t2: u64 := b ^ a\n"
            "    return t1 ^ t2\n"
            "}\n\n"
            "fn xor_all_cancel(a: u64, b: u64, c: u64) -> u64\n"
            "    requires a < 256, b < 256, c < 256\n"
            "    returns 0 below 2\n"
            "    trace depends on nothing\n"
            "{\n"
            "    let t1: u64 := (a ^ b) ^ c\n"
            "    let t2: u64 := c ^ (b ^ a)\n"
            "    return t1 ^ t2\n"
            "}\n"
        )
        with tempfile.TemporaryDirectory(prefix="t_flat_xor_") as td:
            p = os.path.join(td, "flat_xor.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src)
            for fn in ("xor_assoc_4", "xor_multi_cancel", "xor_all_cancel"):
                for arch in ("x86_64", "arm64"):
                    out_o = os.path.join(td, f"{fn}_{arch}.o")
                    out_p = out_o + ".proof"
                    r = _run_tool("pack", [
                        p, "--fn", fn, "--target", arch, "--c-abi",
                        "--verifier", "both",
                        "--out", out_o, "--proof", out_p,
                    ])
                    self.assertEqual(r.returncode, 0, f"{fn}/{arch}:\n{r.stdout}\n{r.stderr}")
                    self.assertIn("shown", r.stdout + r.stderr)

    def test_07_xor_flat_negative_unequal_refused(self):
        """Distinct XOR bags must still be refused."""
        src = (
            "fn xor_bad_4(a: u64, b: u64, c: u64, d: u64) -> u64\n"
            "    requires a < 256, b < 256, c < 256, d < 256\n"
            "    returns ((a ^ b) ^ d) below 256\n"
            "    trace depends on nothing\n"
            "{\n"
            "    return (a ^ b) ^ c\n"
            "}\n"
        )
        with tempfile.TemporaryDirectory(prefix="t_flat_xor_neg_") as td:
            p = os.path.join(td, "bad.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src)
            r = _run_tool("check", [p, "--fn", "xor_bad_4", "--target", "x86_64"])
            self.assertNotEqual(r.returncode, 0, f"expected refusal, got:\n{r.stdout}\n{r.stderr}")

    def test_08_xor_flat_deep_chain_and_confluent_reassoc(self):
        """Highest-var-first confluent XOR reduction matches re-associated deep XOR trees
        (where fixed-depth expansion mismatches frontiers) and stays sub-second without Simplex blowup."""
        import time
        src = (
            "def arx_step0(a, b, c, d) { ((a + b) % 18446744073709551616) ^ c }\n"
            "def arx_step1(a, b, c, d) { ((b + c) % 18446744073709551616) ^ d }\n"
            "def arx_step2(a, b, c, d) { ((c + d) % 18446744073709551616) ^ a }\n"
            "def arx_step3(a, b, c, d) { ((d + a) % 18446744073709551616) ^ b }\n"
            "def arx_n(a, b, c, d, n) {\n"
            "    if n <= 0 then (a ^ b) ^ (c ^ d)\n"
            "    else arx_n(arx_step0(a, b, c, d), arx_step1(a, b, c, d), arx_step2(a, b, c, d), arx_step3(a, b, c, d), n - 1)\n"
            "}\n"
            "fn xor_chain_fast(a: u64, b: u64, c: u64, d: u64) -> u64\n"
            "    returns arx_n(a, b, c, d, 3)\n"
            "    trace depends on nothing\n"
            "{\n"
            "    var v0: u64 := a\n"
            "    var v1: u64 := b\n"
            "    var v2: u64 := c\n"
            "    var v3: u64 := d\n"
            "    unroll r in 0..3 {\n"
            "        let n0: u64 := (v0 +% v1) ^ v2\n"
            "        let n1: u64 := (v1 +% v2) ^ v3\n"
            "        let n2: u64 := (v2 +% v3) ^ v0\n"
            "        let n3: u64 := (v3 +% v0) ^ v1\n"
            "        v0 := n0\n"
            "        v1 := n1\n"
            "        v2 := n2\n"
            "        v3 := n3\n"
            "    }\n"
            "    return ((v3 ^ v1) ^ v0) ^ v2\n"
            "}\n"
        )
        with tempfile.TemporaryDirectory(prefix="t_flat_xor_fast_") as td:
            p = os.path.join(td, "fast.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src)
            for arch in ("x86_64", "arm64"):
                t0 = time.monotonic()
                r = _run_tool("pack", [
                    p, "--fn", "xor_chain_fast", "--target", arch, "--c-abi",
                    "--verifier", "both",
                    "--out", os.path.join(td, f"{arch}.o"),
                    "--proof", os.path.join(td, f"{arch}.proof"),
                ])
                dt = time.monotonic() - t0
                self.assertEqual(r.returncode, 0, f"{arch} ({dt:.2f}s):\n{r.stdout}\n{r.stderr}")
                self.assertIn("shown", r.stdout + r.stderr)
                self.assertLess(dt, 5.0, f"xor_chain_fast {arch} took {dt:.2f}s (expected < 5.0s)")

    def test_09_sdiv_smod_sym_split_matches_packed_bytes(self):
        """Spec `/` and `%` apply `symSplit` on packed byte sums, matching direct high-byte extracts."""
        src = (
            "def le32(buf, off) {\n"
            "    buf[off] + 256 * buf[off + 1] + 65536 * buf[off + 2] + 16777216 * buf[off + 3]\n"
            "}\n"
            "fn hi16_mod32(buf: 4 bytes) -> u64\n"
            "    returns (le32(buf, 0) / 65536) % 32\n"
            "    trace depends on nothing\n"
            "{\n"
            "    let b2: u64 := buf[2]\n"
            "    let b3: u64 := buf[3]\n"
            "    return (b2 + 256 * b3) & 31\n"
            "}\n"
            "fn lo16_mod32(buf: 4 bytes) -> u64\n"
            "    returns (le32(buf, 0) % 65536) % 32\n"
            "    trace depends on nothing\n"
            "{\n"
            "    let b0: u64 := buf[0]\n"
            "    let b1: u64 := buf[1]\n"
            "    return (b0 + 256 * b1) & 31\n"
            "}\n"
            "fn hi16_full(buf: 4 bytes) -> u64\n"
            "    returns le32(buf, 0) / 65536\n"
            "    trace depends on nothing\n"
            "{\n"
            "    let b2: u64 := buf[2]\n"
            "    let b3: u64 := buf[3]\n"
            "    return b2 + 256 * b3\n"
            "}\n"
            "fn lo16_full(buf: 4 bytes) -> u64\n"
            "    returns le32(buf, 0) % 65536\n"
            "    trace depends on nothing\n"
            "{\n"
            "    let b0: u64 := buf[0]\n"
            "    let b1: u64 := buf[1]\n"
            "    return b0 + 256 * b1\n"
            "}\n"
        )
        with tempfile.TemporaryDirectory(prefix="t_sdiv_split_") as td:
            p = os.path.join(td, "split.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src)
            for fn in ("hi16_mod32", "lo16_mod32", "hi16_full", "lo16_full"):
                for arch in ("x86_64", "arm64"):
                    r = _run_tool("pack", [
                        p, "--fn", fn, "--target", arch, "--c-abi",
                        "--verifier", "both",
                        "--out", os.path.join(td, f"{fn}_{arch}.o"),
                        "--proof", os.path.join(td, f"{fn}_{arch}.proof"),
                    ])
                    self.assertEqual(r.returncode, 0, f"{fn}/{arch}:\n{r.stdout}\n{r.stderr}")
                    self.assertIn("shown", r.stdout + r.stderr)


if __name__ == "__main__":
    unittest.main()
