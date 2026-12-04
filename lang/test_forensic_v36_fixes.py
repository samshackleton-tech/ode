#!/usr/bin/env python3
"""Causal tests for the v36 forensic toolchain & prover fixes:
1. 2.1/4.3/5.2: `after_the_declarations` lookahead is deterministically bounded (never stalls).
2. 2.2: `--effort`, `--try-harder`, `TRY_HARDER`, `ODE_PROVE_EFFORT`, `ODE_PROVE_FAST_FAIL` removed.
3. 2.3/4.2: Upfront whole-module contract/statement validation runs BEFORE `_prefilter_concrete`
   and BEFORE proving helper #1 (invalid helper `requires` fails immediately without concrete sim).
4. 5.1: Canonical spec `def` names (`f0`, `f7`, ...) demangle back to real `def` names in diagnostics,
   and cryptic Lean error messages carry clear actionable hints.
5. 5.3: `prover resource limit reached` (`ODE_PROVE_MAX_FACTS`) carries an actionable hint.
6. 6.5: `docs/QUICKSTART.md` documents value-returning `inline fn ... -> ty` within word limit.
"""
import contextlib
import io
import os
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for p in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "paper", "EXPERIMENTS")):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit
import ode_tool
import prove
import run_suite


class TestForensicV36Fixes(unittest.TestCase):
    def test_01_effort_and_try_harder_removed_everywhere(self):
        """CLI rejects `--effort` and `--try-harder`, `prove.effort` and `run_suite.is_try_harder_reply` are gone."""
        self.assertFalse(hasattr(prove, "effort"), "prove.effort() must be removed")
        self.assertFalse(hasattr(run_suite, "is_try_harder_reply"), "run_suite.is_try_harder_reply must be removed")
        self.assertFalse(hasattr(run_suite, "TRY_HARDER_ARMS"), "run_suite.TRY_HARDER_ARMS must be removed")
        for arm, env in run_suite.ARM_ENV.items():
            self.assertNotIn("ODE_PROVE_EFFORT", env, f"ARM_ENV[{arm}] still sets ODE_PROVE_EFFORT")
            self.assertNotIn("ODE_PROVE_FAST_FAIL", env, f"ARM_ENV[{arm}] still sets ODE_PROVE_FAST_FAIL")

        ode_cli = os.path.join(HERE, "ode_tool.py")
        for bad_flag in (["--effort", "deep"], ["--try-harder"]):
            r = subprocess.run(
                [sys.executable, ode_cli, "pack", "dummy.ode", "--out", "/tmp/x.o", "--proof", "/tmp/x.p"] + bad_flag,
                capture_output=True, text=True,
            )
            self.assertEqual(r.returncode, 2, f"expected argparse exit 2 for {bad_flag}, got {r.returncode}: {r.stderr}")

    def test_02_upfront_statement_validation_before_prefilter_and_proving(self):
        """Unsupported helper `requires` fails upfront in `statement.statement` BEFORE `_prefilter_concrete`
        and BEFORE proving any earlier helper."""
        src = """\
def h0_spec(x) { x + 1 }
def h1_spec(x) { x + 2 }

fn helper0(x: u64) -> u64
    requires x < 100
    returns h0_spec(x)
    trace depends on x
{
    return x + 1
}

fn helper_bad_req(x: u64) -> u64
    requires x == 0 || x == 4
    requires x < 100
    returns h1_spec(x)
    trace depends on x
{
    return x + 2
}

fn entry_fn(x: u64) -> u64
    requires x < 50
    returns h0_spec(x) + h1_spec(x * 4)
    trace depends on x
{
    let a := helper0(x)
    let b := helper_bad_req(x * 4)
    return a + b
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_upfront_") as td:
            p = os.path.join(td, "t.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src)
            prefilter_called = [0]
            prove_called = [0]
            orig_pf = ode_audit._prefilter_concrete
            orig_pr = prove.prove

            def spy_pf(*a, **kw):
                prefilter_called[0] += 1
                return orig_pf(*a, **kw)

            def spy_pr(*a, **kw):
                prove_called[0] += 1
                return orig_pr(*a, **kw)

            with mock.patch.object(ode_audit, "_prefilter_concrete", side_effect=spy_pf), \
                 mock.patch.object(prove, "prove", side_effect=spy_pr):
                with self.assertRaises(ode_audit.PackProofError) as ctx:
                    ode_audit.pack_verified(
                        p, None, os.path.join(td, "t.o"), os.path.join(td, "t.proof"),
                        fn_name="entry_fn", target="x86_64", c_abi=True,
                    )
            self.assertEqual(prefilter_called[0], 0, "_prefilter_concrete must NOT run before contract validation")
            self.assertEqual(prove_called[0], 0, "prove.prove must NOT run when contract validation fails upfront")
            self.assertIn("helper_bad_req", ctx.exception.reason)
            self.assertIn("does not read yet", ctx.exception.reason)

    def test_03_lookahead_bounded_deterministically(self):
        """`after_the_declarations` bounds prover queries deterministically and returns a clean summary
        instead of hanging or dumping noisy budget churn when lookahead hits its tight cap."""
        seen_envs = []

        def fake_pack_verified(*a, **kw):
            seen_envs.append({
                "asks": os.environ.get("ODE_PROVE_MAX_ASKS"),
                "lives": os.environ.get("ODE_PROVE_MAX_LIVES"),
                "churn": os.environ.get("ODE_PROVE_MAX_CHURN"),
                "work": os.environ.get("ODE_PROVE_MAX_WORK"),
            })
            raise ode_audit.PackProofError(
                "prove: no proof of f found (search budget exceeded after 80 verifier queries). "
                "The verifier's last word:\nneed entail\n",
                fn_sym="f", pc=0, reason="need entail\n",
            )

        with tempfile.TemporaryDirectory(prefix="ode_lk_") as td:
            src = os.path.join(td, "t.ode")
            with open(src, "w", encoding="utf-8") as f:
                f.write("fn f(x: u64) -> u64\n  returns x\n  trace depends on x\n{\n  var a: u64 := x\n  return a\n}\n")
            report = (
                "t.ode: line 5: `var a` has no free register in fn `f` on x86_64\n"
                "  1 declaration on the stack makes every variable of fn `f` fit (checked by lowering it so):\n"
                "    line 5: `stack(x86_64) var a`\n"
            )
            args = mock.MagicMock(
                source=src, spec=None, fn="f", target="x86_64", include=[], c_abi=True,
                store=[], verifier="odeverify",
            )
            old_asks = os.environ.get("ODE_PROVE_MAX_ASKS")
            with mock.patch.object(ode_audit, "pack_verified", side_effect=fake_pack_verified):
                res = ode_tool.after_the_declarations(args, report)
            self.assertEqual(os.environ.get("ODE_PROVE_MAX_ASKS"), old_asks, "env var must be restored")
            self.assertEqual(len(seen_envs), 1)
            self.assertLessEqual(int(seen_envs[0]["asks"]), 120)
            self.assertIsNotNone(res)
            self.assertIn("compiles cleanly", res)
            self.assertNotIn("need entail", res)

    def test_04_demangle_spec_def_names_and_cryptic_error_hints(self):
        """Canonical `f0`/`f7` spec names demangle back to real `def` names; cryptic messages get clear hints."""
        # 1. End-to-end demangling of real `def` name on a failing `need spec` proof
        src = """\
def my_custom_step(x, acc) {
    if x == 0 then acc else my_custom_step(x - 1, acc + 1)
}

fn demo_fn(x: u64) -> u64
    requires x <= 10
    returns my_custom_step(30, x)
    trace depends on x
{
    var acc: u64 := x
    for i in 0..5
        maintains acc <= x + 2 * i
        maintains my_custom_step(30, x) == my_custom_step(30 - i, acc)
    {
        acc := acc + 2
    }
    return acc
}
"""
        old_pf = os.environ.get("ODE_PREFILTER")
        try:
            os.environ["ODE_PREFILTER"] = "0"
            with tempfile.TemporaryDirectory(prefix="ode_dem_") as td:
                p = os.path.join(td, "d.ode")
                with open(p, "w", encoding="utf-8") as f:
                    f.write(src)
                with self.assertRaises(ode_audit.PackProofError) as ctx:
                    ode_audit.pack_verified(
                        p, None, os.path.join(td, "d.o"), os.path.join(td, "d.proof"),
                        fn_name="demo_fn", target="x86_64", c_abi=True,
                    )
                self.assertIn("need spec", ctx.exception.reason)
                self.assertIn("my_custom_step", ctx.exception.reason)
                self.assertNotIn("f0", ctx.exception.reason)
                diag, _ = ode_tool.format_source_diagnostic(
                    {"demo_fn": ctx.exception.info}, ctx.exception.pc, ctx.exception.fn_sym,
                    ctx.exception.reason, target="x86_64", contract=ctx.exception.contract,
                    spec_text=ctx.exception.spec_text,
                )
                self.assertIn("`my_custom_step(...) == my_custom_step(...)`", diag)
                self.assertNotIn("`f0`", diag)
        finally:
            if old_pf is None:
                os.environ.pop("ODE_PREFILTER", None)
            else:
                os.environ["ODE_PREFILTER"] = old_pf

        # 2. Cryptic Lean/prover messages get actionable plain-English hints (5.1 + 5.3)
        cases = [
            ("the name mystery_var stands for nothing here", "mystery_var"),
            ("a list written out where a number or a use of a definition is expected", "def"),
            ("a place: a byte of the run is not known written", "writes"),
            ("definitions opened one inside another, too many deep", "helper `fn`"),
            ("no rule for >>", "constant shift"),
            ("prover resource limit reached (2048 > 2000; ODE_PROVE_MAX_FACTS)", "ODE_PROVE_MAX_FACTS"),
        ]
        for msg, needle in cases:
            h = ode_tool._diagnostic_hint(msg, "x86_64")
            self.assertIsNotNone(h, f"missing hint for: {msg}")
            self.assertIn(needle, h, f"hint for {msg!r} missing {needle!r}: {h}")

    def test_05_quickstart_documents_inline_fn_return_type(self):
        """`docs/QUICKSTART.md` documents value-returning `inline fn ... -> ty` and stays <= 3500 words."""
        qs_path = os.path.join(ROOT, "docs", "QUICKSTART.md")
        with open(qs_path, encoding="utf-8") as f:
            txt = f.read()
        self.assertLessEqual(len(txt.split()), 3500)
        self.assertRegex(txt, r"inline fn\b[^\n]*->\s*\w+")


if __name__ == "__main__":
    unittest.main()
