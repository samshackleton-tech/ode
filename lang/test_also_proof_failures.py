"""Tests for modular all-function proof failure reporting (`also, other functions...`) and `prove.goes_on`."""
import contextlib
import io
import os
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, "lang"), os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck")]
import ode_tool
import prove


def _run_pack_cli(src_text, fn_name, target="x86_64"):
    """Run `ode_tool._cli()` on `src_text` in an isolated temp dir; return `(rc, output)`."""
    with tempfile.TemporaryDirectory(prefix="ode_test_also_") as td:
        src_p = os.path.join(td, "t.ode")
        out_o = os.path.join(td, "t.o")
        out_p = os.path.join(td, "t.proof")
        with open(src_p, "w", encoding="utf-8") as f:
            f.write(src_text)
        buf = io.StringIO()
        old_argv = sys.argv
        sys.argv = [
            "ode", "pack", src_p, "--c-abi", "--fn", fn_name,
            "--target", target, "--out", out_o, "--proof", out_p,
        ]
        try:
            with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(buf):
                rc = ode_tool._cli()
        finally:
            sys.argv = old_argv
        return rc, buf.getvalue()


ALSO_HDR = "also, other functions in this file also fail proof (checked against callees' contracts):"


class TestAlsoProofFailures(unittest.TestCase):
    def test_01_helper_and_entry_both_fail_x86_and_arm64(self):
        """When helper `h1` fails and entry `top` also fails against `h1`'s contract, both are reported
        in one `ode pack` call, and `top`'s reported line/reason match running `top` with `h1` fixed."""
        both_bad = """
def inc(x) { x + 1 }

fn h1(x: number) -> u64
    requires x <= 100
    returns inc(x)
    trace depends on x
{
    return x + 2
}

fn top(x: number) -> u64
    requires x <= 100
    returns inc(x) + 1
    trace depends on x
{
    let a := h1(x)
    return a + 2
}
"""
        only_top_bad = both_bad.replace("return x + 2", "return x + 1")
        # Both x86_64 and arm64 (disable concrete prefilter so prover runs on both)
        old_pf = os.environ.get("ODE_PREFILTER")
        os.environ["ODE_PREFILTER"] = "0"
        try:
            for tgt in ("x86_64", "arm64"):
                with self.subTest(target=tgt):
                    rc, out = _run_pack_cli(both_bad, "top", target=tgt)
                    self.assertEqual(rc, 1, out)
                    self.assertIn("refused in h1 (", out)
                    self.assertIn(ALSO_HDR, out)
                    tail = out.split(ALSO_HDR, 1)[1]
                    self.assertIn("fn `top`", tail)
                    self.assertIn(":18)", tail)
                    # Independent oracle: fix h1 so only top fails, verify same line & refusal kind
                    rc2, out2 = _run_pack_cli(only_top_bad, "top", target=tgt)
                    self.assertEqual(rc2, 1, out2)
                    self.assertIn("refused in top (", out2)
                    self.assertIn(":18,", out2)
                    self.assertIn("need entail", out2)
                    self.assertIn("need entail", tail)
                    self.assertNotIn(ALSO_HDR, out2)
        finally:
            if old_pf is None:
                os.environ.pop("ODE_PREFILTER", None)
            else:
                os.environ["ODE_PREFILTER"] = old_pf

    def test_02_passing_helper_omitted_and_passing_entry_has_no_also(self):
        """A passing helper between a failing helper and failing entry is NOT listed; and if only the
        helper fails while entry passes against the helper's contract, no `also` section is printed."""
        mid_passes = """
def inc(x) { x + 1 }

fn h_bad(x: number) -> u64
    requires x <= 100
    returns inc(x)
    trace depends on x
{
    return x + 2
}

fn h_ok(x: number) -> u64
    requires x <= 100
    returns inc(x) below 200
    trace depends on x
{
    return x + 1
}

fn top(x: number) -> u64
    requires x <= 100
    returns inc(x) + inc(x)
    trace depends on x
{
    let a := h_bad(x)
    let b := h_ok(x)
    return a + b + 1
}
"""
        entry_ok = """
def inc(x) { x + 1 }

fn h_bad(x: number) -> u64
    requires x <= 100
    returns inc(x) below 200
    trace depends on x
{
    return x + 2
}

fn top(x: number) -> u64
    requires x <= 100
    returns inc(x) + 1
    trace depends on x
{
    let a := h_bad(x)
    return a + 1
}
"""
        all_ok = entry_ok.replace("return x + 2", "return x + 1")
        old_pf = os.environ.get("ODE_PREFILTER")
        os.environ["ODE_PREFILTER"] = "0"
        try:
            rc, out = _run_pack_cli(mid_passes, "top", target="x86_64")
            self.assertEqual(rc, 1, out)
            self.assertIn("refused in h_bad (", out)
            self.assertIn(ALSO_HDR, out)
            tail = out.split(ALSO_HDR, 1)[1]
            self.assertIn("fn `top`", tail)
            self.assertNotIn("h_ok", tail)

            rc_e, out_e = _run_pack_cli(entry_ok, "top", target="x86_64")
            self.assertEqual(rc_e, 1, out_e)
            self.assertIn("refused in h_bad (", out_e)
            self.assertNotIn(ALSO_HDR, out_e)

            rc_ok, out_ok = _run_pack_cli(all_ok, "top", target="x86_64")
            self.assertEqual(rc_ok, 0, out_ok)
            self.assertIn("shown", out_ok)
        finally:
            if old_pf is None:
                os.environ.pop("ODE_PREFILTER", None)
            else:
                os.environ["ODE_PREFILTER"] = old_pf

    def test_03_identical_hard_refusals_grouped_and_entry_preserved(self):
        """Multiple helpers sharing the same hard trace refusal are grouped onto one `same refusal also in:`
        line, while a differently failing entry function stays separate and total output stays compact."""
        src = """
def pick(x) { if x == 0 then 1 else 2 }

fn h1(x: number) -> u64
    requires x <= 10
    returns pick(x) below 3
{
    if x == 0 { return 1 } else { return 2 }
}

fn h2(x: number) -> u64
    requires x <= 10
    returns pick(x) below 3
{
    if x == 0 { return 1 } else { return 2 }
}

fn h3(x: number) -> u64
    requires x <= 10
    returns pick(x) below 3
{
    if x == 0 { return 1 } else { return 2 }
}

fn h4(x: number) -> u64
    requires x <= 10
    returns pick(x) below 3
{
    if x == 0 { return 1 } else { return 2 }
}

fn top(x: number) -> u64
    requires x <= 10
    returns pick(x) + pick(x) + pick(x) + pick(x)
    trace depends on x
{
    let a := h1(x)
    let b := h2(x)
    let c := h3(x)
    let d := h4(x)
    return a + b + c + d + 1
}
"""
        old_pf = os.environ.get("ODE_PREFILTER")
        os.environ["ODE_PREFILTER"] = "0"
        try:
            rc, out = _run_pack_cli(src, "top", target="x86_64")
            self.assertEqual(rc, 1, out)
            self.assertIn("refused in h1 (", out)
            self.assertIn(ALSO_HDR, out)
            tail = out.split(ALSO_HDR, 1)[1]
            self.assertIn("fn `h2`", tail)
            self.assertIn("same refusal also in:", tail)
            self.assertIn("`h3`", tail)
            self.assertIn("`h4`", tail)
            self.assertIn("fn `top`", tail)
            # h3 and h4 are grouped under h2, not emitted as separate `- fn` bullets
            self.assertNotIn("  - fn `h3`", tail)
            self.assertNotIn("  - fn `h4`", tail)
            self.assertLess(len(out), 4500)
        finally:
            if old_pf is None:
                os.environ.pop("ODE_PREFILTER", None)
            else:
                os.environ["ODE_PREFILTER"] = old_pf

    def test_04_goes_on_handles_need_spec_reached_without_crash(self):
        """`prove.goes_on` returns False on `need spec (reached ...)` instead of crashing with
        `unknown verifier request`, while keeping True on normal `need` and False on hard refusals."""
        reached = (
            "prove: no proof of h0 found (fast-fail: stopped early). "
            "The verifier's last word:\n"
            "need spec (reached 1 specification definition opens without closing goal)\n"
            "m goal value f0 0\n"
        )
        self.assertFalse(prove.goes_on(reached))
        normal_need = (
            "prove: no proof of h0 found (fast-fail: stopped early). "
            "The verifier's last word:\n"
            "need entail\nf 0 1\ng -1 1\n"
        )
        self.assertTrue(prove.goes_on(normal_need))
        hard_ref = (
            "prove: no proof of h0 found. "
            "The verifier's last word:\n"
            "refused: a jump on a flag that may depend on values kept out of the trace\n"
        )
        self.assertFalse(prove.goes_on(hard_ref))

    def test_05_format_also_boundaries_cap_branch_compare_spec(self):
        """Boundary checks on `format_also_proof_failures`: empty list, `need branch` without goals,
        `need compare`, `need spec`, and tight `max_chars` cap preserving the entry function."""
        self.assertEqual(ode_tool.format_also_proof_failures([]), "")
        items = [
            {"fn_sym": "h_br", "pc": 4, "reason": "need branch\nf 0 1\n", "info": None, "contract": None},
            {"fn_sym": "h_cmp", "pc": 8, "reason": "need compare\nf 0 1\ng -5 1\n", "info": None, "contract": None},
            {"fn_sym": "h_sp", "pc": 12, "reason": "need spec\nm goal value f0 0\n", "info": None, "contract": None},
            {"fn_sym": "h_a", "pc": 16, "reason": "need entail\nf 0 1\ng -1 1\n", "info": None, "contract": None},
            {"fn_sym": "h_b", "pc": 20, "reason": "need entail\nf 0 1\ng -2 1\n", "info": None, "contract": None},
            {"fn_sym": "entry_fn", "pc": 24, "reason": "refused: four bytes at a place of a run that is no number\n", "info": None, "contract": None},
        ]
        full = ode_tool.format_also_proof_failures(items, target="x86_64", max_chars=4000)
        self.assertIn("need branch", full)
        self.assertNotIn("need branch: cannot show", full)
        self.assertIn("need compare: cannot decide whether", full)
        self.assertIn("need spec (`f0(...) == <computed value>`)", full)
        self.assertIn("fn `entry_fn`", full)

        tight = ode_tool.format_also_proof_failures(items, target="x86_64", max_chars=420)
        self.assertIn("fn `entry_fn`", tight)
        self.assertIn("... also failing:", tight)
        self.assertLess(len(tight), 900)

    def test_06_locate_only_skips_earlier_function_and_refuses_unknown(self):
        """`prove.locate(..., only_fn=...)` skips an earlier failing function and locates the target."""
        src = """
def inc(x) { x + 1 }

fn h1(x: number) -> u64
    requires x <= 10
    returns inc(x)
    trace depends on x
{
    return x + 2
}

fn top(x: number) -> u64
    requires x <= 10
    returns inc(x) + 1
    trace depends on x
{
    let a := h1(x)
    return a + 2
}
"""
        import ode_audit, ode_canon, ode_unified, ode as kspec_ode
        with tempfile.TemporaryDirectory(prefix="ode_loc_only_") as td:
            src_p = os.path.join(td, "t.ode")
            with open(src_p, "w", encoding="utf-8") as f:
                f.write(src)
            parsed = ode_unified.parse_unified(src, src_p, c_abi_fn="top")
            h1_inf = ode_tool.odec.compile_info(src_p, "h1", target="x86_64", parsed=parsed)
            top_inf = ode_tool.odec.compile_info(src_p, "top", target="x86_64", parsed=parsed)
            full_spec, _ = ode_unified.extract_spec(parsed, target_key="x86_64", fn_name=None, include_calling=True, src=src_p, fn_names=["h1", "top"])
            canon = ode_canon.canonicalize(full_spec, contract_name="top")
            hsym = canon["symbol"]
            obj_p = os.path.join(td, "b.o")
            elf_tgt = ode_audit.parse_elf64(h1_inf["elf"])["target"]
            with open(obj_p, "wb") as f:
                f.write(ode_audit.merge_elf_objects([h1_inf["elf"], top_inf["elf"]], elf_tgt, {"h1": "h0", "top": hsym}, hsym, embedded_ocl_bytes=canon["canonical"].encode("utf-8")))
            bound = ode_canon.bind_symbol(canon["canonical"], hsym)
            hspec, _ = ode_canon.build_helper_spec(full_spec, "top", {"h1": "h0"}, canon)
            comb = bound + ("\n" + hspec if hspec else "")
            stmt_p = os.path.join(td, "b.stmt")
            with open(stmt_p, "w", encoding="utf-8") as f:
                f.write("\n".join(prove.statement(comb, [(obj_p, "h0"), (obj_p, hsym)])) + "\n")
            pf_p = os.path.join(td, "b.proof")
            with open(pf_p, "w", encoding="utf-8") as f:
                f.write(f"for {hsym}\n")
            # Without only_fn, locate hits h0 first; with only_fn=hsym, it skips h0 and locates hsym!
            _, fn0, _ = prove.locate(stmt_p, pf_p)
            self.assertEqual(fn0, "h0")
            pc1, fn1, msg1 = prove.locate(stmt_p, pf_p, only_fn=hsym)
            self.assertEqual(fn1, hsym)
            self.assertIsNotNone(pc1)
            self.assertIn("need entail", msg1)
            # Negative check: unknown function name returns a refusal naming it
            _, fn_bad, msg_bad = prove.locate(stmt_p, pf_p, only_fn="no_such_fn")
            self.assertEqual(fn_bad, "no_such_fn")
            self.assertIn("is no function of the statement", msg_bad)

    def test_07_secondary_budget_stop_not_reported_as_false_failure(self):
        """When a valid function hits the secondary probe's small ask cap (`ODE_PROVE_EXTRA_MAX_ASKS=1`),
        `_check_extra` must not misreport its mid-proof partial `need entail` as a failure in `also`."""
        valid_caller = """
def inc(x) { x + 1 }

fn h_bad(x: number) -> u64
    requires x <= 100
    returns inc(x) below 200
    trace depends on x
{
    return x + 2
}

fn top_valid(x: number) -> u64
    requires x <= 100
    returns inc(x) + inc(x) + inc(x) + inc(x)
    trace depends on x
{
    let a := h_bad(x)
    let b := h_bad(x)
    let c := h_bad(x)
    let d := h_bad(x)
    return (a + b) + (c + d)
}
"""
        old_pf = os.environ.get("ODE_PREFILTER")
        old_asks = os.environ.get("ODE_PROVE_EXTRA_MAX_ASKS")
        os.environ["ODE_PREFILTER"] = "0"
        os.environ["ODE_PROVE_EXTRA_MAX_ASKS"] = "1"
        try:
            rc, out = _run_pack_cli(valid_caller, "top_valid", target="x86_64")
            self.assertEqual(rc, 1, out)
            self.assertIn("refused in h_bad (", out)
            self.assertNotIn("fn `top_valid`", out, f"false-positive secondary budget failure:\n{out}")
            self.assertNotIn(ALSO_HDR, out, f"unexpected also section:\n{out}")
        finally:
            if old_pf is None:
                os.environ.pop("ODE_PREFILTER", None)
            else:
                os.environ["ODE_PREFILTER"] = old_pf
            if old_asks is None:
                os.environ.pop("ODE_PROVE_EXTRA_MAX_ASKS", None)
            else:
                os.environ["ODE_PROVE_EXTRA_MAX_ASKS"] = old_asks

    def test_08_raise_pack_proof_error_pins_failing_fn_never_blames_next(self):
        """`_raise_pack_proof_error` must pass `only_fn` from `no proof of <sym> found` so a
        prover/verifier mismatch on `h0` never jumps ahead and blames unproved `h1`."""
        import ode_audit
        from unittest import mock

        captured = {}
        def fake_locate(stmt_path, proof_path, only_fn=None):
            captured["only_fn"] = only_fn
            if only_fn == "h0":
                return None, None, "shown"
            return 4, "h1", "need branch\n"

        with tempfile.TemporaryDirectory() as td:
            sp = os.path.join(td, "s.stmt")
            pp = os.path.join(td, "s.proof")
            with open(sp, "w") as f:
                f.write("")
            with open(pp, "w") as f:
                f.write("")
            exc = SystemExit("prove: no proof of h0 found. The verifier's last word:\nrefused: test mismatch\nin h0")
            with mock.patch.object(ode_audit.prove, "locate", side_effect=fake_locate):
                with self.assertRaises(ode_audit.PackProofError) as cm:
                    ode_audit._raise_pack_proof_error(
                        exc, sp, pp, {"h0": "wrapper_fn", "h1": "unrelated_next_fn"},
                        {}, "", "x86_64",
                    )
        self.assertEqual(captured.get("only_fn"), "h0")
        self.assertEqual(cm.exception.fn_sym, "wrapper_fn")
        self.assertIn("refused: test mismatch", cm.exception.reason)
        self.assertNotIn("need branch", cm.exception.reason)


if __name__ == "__main__":
    unittest.main()
