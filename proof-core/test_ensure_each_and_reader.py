#!/usr/bin/env python3
"""Causal tests for straight-line `(each ... 0 hi)` `ensures` (Core.lean + verify2-rs)
and O(1) duplicate-PC checking in Reader.lean."""
import os
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "lang"))
sys.path.insert(0, str(ROOT / "core"))
sys.path.insert(0, str(ROOT / "kcheck"))
sys.path.insert(0, str(ROOT / "proof-core"))

import ode_audit
import ode_canon
import ode_tool

ODEVERIFY = ROOT / "proof-core" / ".lake" / "build" / "bin" / "odeverify"
X86_TAB = ROOT / "core" / "x86.tab"

SPEC_SRC = """\
def byte_out(inp, i) {
    (inp[i] + i * 3 + 7) % 256
}

def transform8(inp) {
    [byte_out(inp, i) for i in 0..8]
}
"""

IMPL_TEMPLATE = """\
use spec = "{spec_hash}"

fn unrolled_transform(out: 8 bytes, inp: n bytes, n: number)
    requires disjoint(out, inp, 1)
    requires n >= 8, n <= 8
    ensures out = spec.transform8(inp)
    trace depends on n
    stack 64
{{
    unroll i in 0..8 {{
        out[i] := (inp[i] + i * 3 + 7) & 255
    }}
    return
}}
"""


class TestEnsureEachAndReader(unittest.TestCase):
    def _write_spec(self, td: Path) -> str:
        sp = td / "each_spec.ode"
        sp.write_text(SPEC_SRC, encoding="utf-8")
        r = subprocess.run(
            [sys.executable, str(ROOT / "lang" / "ode_tool.py"), "hash", str(sp)],
            capture_output=True, text=True, check=True,
        )
        return r.stdout.strip().split()[0]

    def test_01_straight_line_unrolled_each_both_arches_and_verifiers(self):
        """Straight-line `unroll` writing all bytes of an `(each ... 0 hi)` spec
        must verify with BOTH `odeverify` and `ode-verify2` on x86_64 and arm64."""
        with tempfile.TemporaryDirectory() as td_s:
            td = Path(td_s)
            sh = self._write_spec(td)
            src = td / "impl.ode"
            src.write_text(IMPL_TEMPLATE.format(spec_hash=sh), encoding="utf-8")
            for target in ("x86_64", "arm64"):
                out_o = td / f"out_{target}.o"
                out_p = td / f"out_{target}.proof"
                res = ode_audit.pack_verified(
                    str(src), None, str(out_o), str(out_p),
                    fn_name="unrolled_transform", target=target, c_abi=True,
                    stores=(str(td),), verifier="both",
                )
                self.assertEqual(res["verdict"], "shown", f"{target} verdict: {res}")
                self.assertTrue(res["verifiers"]["odeverify"]["ok"], res["verifiers"])
                self.assertTrue(res["verifiers"]["verify2"]["ok"], res["verifiers"])

    def test_02_straight_line_wrong_or_missing_byte_refused(self):
        """Both wrong byte value and missing output byte must be refused, and a
        tampered statement byte must be refused directly by odeverify and ode-verify2."""
        with tempfile.TemporaryDirectory() as td_s:
            td = Path(td_s)
            sh = self._write_spec(td)
            # (a) Missing byte 7
            src_miss = td / "miss.ode"
            src_miss.write_text(
                IMPL_TEMPLATE.format(spec_hash=sh).replace("unroll i in 0..8", "unroll i in 0..7"),
                encoding="utf-8",
            )
            with self.assertRaises((Exception, SystemExit)):
                ode_audit.pack_verified(
                    str(src_miss), None, str(td / "m.o"), str(td / "m.proof"),
                    fn_name="unrolled_transform", target="x86_64", c_abi=True,
                    stores=(str(td),), verifier="both",
                )
            # (b) Wrong byte value
            src_bad = td / "bad.ode"
            src_bad.write_text(
                IMPL_TEMPLATE.format(spec_hash=sh).replace("+ 7) & 255", "+ 8) & 255"),
                encoding="utf-8",
            )
            with self.assertRaises((Exception, SystemExit)):
                ode_audit.pack_verified(
                    str(src_bad), None, str(td / "b.o"), str(td / "b.proof"),
                    fn_name="unrolled_transform", target="x86_64", c_abi=True,
                    stores=(str(td),), verifier="both",
                )
            # (c) Direct verifier-level tamper test: valid bundle -> tamper spec constant 7 -> 8
            # in the verified .o/.proof statement check via odeverify AND ode-verify2
            src_ok = td / "ok.ode"
            src_ok.write_text(IMPL_TEMPLATE.format(spec_hash=sh), encoding="utf-8")
            out_o = td / "ok.o"
            out_p = td / "ok.proof"
            ode_audit.pack_verified(
                str(src_ok), None, str(out_o), str(out_p),
                fn_name="unrolled_transform", target="x86_64", c_abi=True,
                stores=(str(td),), verifier="both",
            )
            # Audit tampering the binary byte directly -> both verifiers must refuse
            raw_o = bytearray(out_o.read_bytes())
            idx = raw_o.find(b"\x83")  # mutate a code byte inside .text
            if idx != -1:
                raw_o[idx] ^= 1
            bad_o = td / "tampered.o"
            bad_o.write_bytes(bytes(raw_o))
            for v in ("odeverify", "verify2"):
                r = subprocess.run(
                    [sys.executable, str(ROOT / "lang" / "ode_tool.py"), "audit",
                     str(bad_o), str(out_p), "--verifier", v],
                    capture_output=True, text=True,
                )
                self.assertNotEqual(r.returncode, 0, f"{v} accepted tampered straight-line binary!")

    def test_03_reader_duplicate_pc_refused_and_linear_scaling(self):
        """Reader.lean must still reject duplicate instruction PCs and scale linearly
        (not O(N^2)) on large unrolled instruction streams."""
        if not ODEVERIFY.exists():
            self.skipTest("odeverify binary not built")
        with tempfile.TemporaryDirectory() as td_s:
            td = Path(td_s)
            # (a) Duplicate PC must still be refused
            dup_stmt = td / "dup.statement"
            dup_stmt.write_text(
                "fn f\nmachine x86-64\ni 0 1 .ret\ni 0 1 .ret\n",
                encoding="utf-8",
            )
            empty_pf = td / "empty.proof"
            empty_pf.write_text("for f\n", encoding="utf-8")
            r_dup = subprocess.run(
                [str(ODEVERIFY), str(X86_TAB), str(dup_stmt), str(empty_pf)],
                capture_output=True, text=True,
            )
            self.assertNotEqual(r_dup.returncode, 0)
            self.assertIn("duplicate instruction at pc 0", r_dup.stdout + r_dup.stderr)

            # (b) 40,000-instruction stream must parse quickly (O(N), not O(N^2) in Reader.lean)
            big_stmt = td / "big.statement"
            lines = ["fn big", "machine x86-64", "i 0 1 .ret"]
            for k in range(1, 40001):
                lines.append(f"i {k} {k + 1} .nop")
            big_stmt.write_text("\n".join(lines) + "\n", encoding="utf-8")
            big_pf = td / "big.proof"
            big_pf.write_text("for big\n", encoding="utf-8")
            t0 = time.monotonic()
            r_big = subprocess.run(
                [str(ODEVERIFY), str(X86_TAB), str(big_stmt), str(big_pf)],
                capture_output=True, text=True,
            )
            dt = time.monotonic() - t0
            self.assertEqual(r_big.returncode, 0, r_big.stdout + r_big.stderr)
            self.assertLess(dt, 1.5, f"40,000-insn statement took {dt:.2f}s (expected <1.5s, O(N))")

    def test_04_held_follows_same_spec_fact(self):
        """When a loop invariant links `top_fn(x) == step_fn(acc, 0)` (SFact.same) and a
        helper holds `step_fn(acc, 0)` (SFact.value), `heldFor`'s `need held` candidate
        list must include the `same`-linked held value so the prover resolves `top_fn(x)`
        without unfolding `top_fn` across the entire loop."""
        spec_txt = (
            "def step_fn(acc, k) {\n"
            "    if k == 0 then (acc * 3 + 1) % 256\n"
            "    else step_fn((acc + k) % 256, k - 1)\n"
            "}\n"
            "def top_fn(x) { step_fn(x, 10) }\n"
            "def wrap2(x) { [top_fn(x) % 256 for i in 0..2] }\n"
        )
        with tempfile.TemporaryDirectory() as td_s:
            td = Path(td_s)
            sp = td / "same_spec.ode"
            sp.write_text(spec_txt, encoding="utf-8")
            sh = subprocess.run(
                [sys.executable, str(ROOT / "lang" / "ode_tool.py"), "hash", str(sp)],
                capture_output=True, text=True, check=True,
            ).stdout.strip().split()[0]
            impl_txt = (
                f'use spec = "{sh}"\n\n'
                "fn finish_step(acc: u64) -> u64\n"
                "    requires acc < 256\n"
                "    returns spec.step_fn(acc, 0) below 256\n"
                "    trace depends on nothing\n"
                "{\n"
                "    return (acc * 3 + 1) & 255\n"
                "}\n\n"
                "fn compute_wrap(out: 2 bytes, x: u64)\n"
                "    requires x < 256\n"
                "    ensures out = spec.wrap2(x)\n"
                "    trace depends on nothing\n"
                "    stack 64\n"
                "{\n"
                "    var acc: u64 := x\n"
                "    for k in 0..10\n"
                "        maintains acc < 256\n"
                "        maintains spec.top_fn(x) == spec.step_fn(acc, 10 - k)\n"
                "    {\n"
                "        acc := (acc + (10 - k)) & 255\n"
                "    }\n"
                "    let fin: u64 := finish_step(acc)\n"
                "    out[0] := fin\n"
                "    out[1] := fin\n"
                "    return\n"
                "}\n"
            )
            src = td / "same_impl.ode"
            src.write_text(impl_txt, encoding="utf-8")
            for target in ("x86_64", "arm64"):
                out_o = td / f"s_{target}.o"
                out_p = td / f"s_{target}.proof"
                res = ode_audit.pack_verified(
                    str(src), None, str(out_o), str(out_p),
                    fn_name="compute_wrap", target=target, c_abi=True,
                    stores=(str(td),), verifier="both",
                )
                self.assertEqual(res["verdict"], "shown", f"{target}: {res}")
                self.assertTrue(res["verifiers"]["odeverify"]["ok"])
                self.assertTrue(res["verifiers"]["verify2"]["ok"])

    def test_05_max_facts_not_masked_by_locate(self):
        """When `ODE_PROVE_MAX_FACTS` triggers, `ode_audit.pack_verified` must surface the
        `prover resource limit reached` message in `PackProofError.reason` rather than
        masking it by calling `prove.locate`."""
        with tempfile.TemporaryDirectory() as td_s:
            td = Path(td_s)
            sh = self._write_spec(td)
            src = td / "impl.ode"
            src.write_text(IMPL_TEMPLATE.format(spec_hash=sh), encoding="utf-8")
            old = os.environ.get("ODE_PROVE_MAX_FACTS")
            try:
                os.environ["ODE_PROVE_MAX_FACTS"] = "2"
                with self.assertRaises(ode_audit.PackProofError) as ctx:
                    ode_audit.pack_verified(
                        str(src), None, str(td / "o.o"), str(td / "o.proof"),
                        fn_name="unrolled_transform", target="x86_64", c_abi=True,
                        stores=(str(td),), verifier="odeverify",
                    )
                self.assertIn("prover resource limit reached", ctx.exception.reason)
                self.assertIn("ODE_PROVE_MAX_FACTS=0", ctx.exception.reason)
            finally:
                if old is None:
                    os.environ.pop("ODE_PROVE_MAX_FACTS", None)
                else:
                    os.environ["ODE_PROVE_MAX_FACTS"] = old

    def test_06_no_backward_held_bounce_on_aes128_encrypt(self):
        """Opening a call in `heldForWith` must not bounce backwards across the newly
        added `SFact.same` edge to re-suggest held values of the just-opened definition
        (regression caught by `aes128_encrypt_reference.ode` preflight)."""
        ref = ROOT / "paper" / "EXPERIMENTS" / "tasks" / "aes128_encrypt_reference.ode"
        with tempfile.TemporaryDirectory() as td_s:
            td = Path(td_s)
            res = ode_audit.pack_verified(
                str(ref), None, str(td / "e.o"), str(td / "e.proof"),
                fn_name="aes128_encrypt", target="x86_64", c_abi=True,
                stores=(str(ROOT / "paper" / "EXPERIMENTS" / "tasks"),), verifier="both",
            )
            self.assertEqual(res["verdict"], "shown")
            self.assertTrue(res["verifiers"]["odeverify"]["ok"])
            self.assertTrue(res["verifiers"]["verify2"]["ok"])

    def test_07_reader_refuses_unclosed_arith_before_tag(self):
        """Reader.lean must refuse an unclosed arithmetic proof block (`r`/`s`/`p` without `q`)
        before a non-arithmetic proof line such as `t split` (matching verify2-rs)."""
        if not ODEVERIFY.exists():
            self.skipTest("odeverify binary not built")
        with tempfile.TemporaryDirectory() as td_s:
            td = Path(td_s)
            stmt = td / "s.statement"
            stmt.write_text("fn f\nmachine x86-64\ni 0 1 .ret\n", encoding="utf-8")
            pf = td / "bad.proof"
            pf.write_text("for f\nr 0 1\nt split\nk 0 1\nq\n", encoding="utf-8")
            r = subprocess.run(
                [str(ODEVERIFY), str(X86_TAB), str(stmt), str(pf)],
                capture_output=True, text=True,
            )
            self.assertNotEqual(r.returncode, 0)
            self.assertIn("unclosed arithmetic", r.stdout + r.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
