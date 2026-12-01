#!/usr/bin/env python3
"""Causal tests for equating repeated calls whose `returns` specs match an already-held call (#2)."""
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "lang"), str(ROOT / "proof-core"), str(ROOT / "kcheck")]

import ode_audit

VERIFY2_BIN = ROOT / "proof-core/verify2-rs/target/release/ode-verify2"
VERIFIER = "both" if VERIFY2_BIN.exists() else "odeverify"

# Realistic coder pattern: test `classify(x) == 1` then call `classify(x)` again in the branch.
DUP_CALL_BRANCH_SRC = """\
def classify(x) { if x >= 10 && x <= 20 then 1 else if x == 30 then 2 else 0 }

fn classify_fn(x: u64) -> u64
    requires x <= 100
    returns classify(x) below 3
    trace depends on x
    stack 0
{
    if x >= 10 {
        if x <= 20 { return 1 }
    }
    if x == 30 { return 2 }
    return 0
}

fn entry_dup(x: u64) -> u64
    requires x <= 100
    returns if classify(x) == 1 then 1 else 0
    trace depends on x
    stack 64
{
    if classify_fn(x) == 1 {
        let v: u64 := classify_fn(x)
        return v
    }
    return 0
}
"""

# Realistic buffer-parameter helper called twice with the same `(buf, n, pos)`.
DUP_BUF_CALL_SRC = """\
def tag_kind(buf, pos) { if buf[pos] == 48 then 2 else if buf[pos] == 2 then 1 else 0 }

fn tag_kind_fn(buf: n bytes, n: number, pos: u64) -> u64
    requires n <= 64, pos < n
    returns tag_kind(buf, pos) below 3
    trace depends on buf, n, pos
    stack 0
{
    let b: u64 := buf[pos]
    if b == 48 { return 2 }
    if b == 2 { return 1 }
    return 0
}

fn entry_buf_dup(buf: n bytes, n: number, pos: u64) -> u64
    requires n <= 64, pos < n
    returns 0
    trace depends on buf, n, pos
    stack 64
{
    let a: u64 := tag_kind_fn(buf, n, pos)
    let b: u64 := tag_kind_fn(buf, n, pos)
    return a - b
}
"""

# Two distinct helpers whose `returns` clauses evaluate to the same `def` call.
TWO_HELPERS_SAME_SPEC_SRC = """\
def classify(x) { if x >= 10 && x <= 20 then 1 else 0 }

fn f1(x: u64) -> u64
    requires x <= 100
    returns classify(x) below 2
    trace depends on x
    stack 0
{
    if x >= 10 {
        if x <= 20 { return 1 }
    }
    return 0
}

fn f2(x: u64) -> u64
    requires x <= 100
    returns classify(x) below 2
    trace depends on x
    stack 0
{
    if x < 10 { return 0 }
    if x > 20 { return 0 }
    return 1
}

fn entry_two(x: u64) -> u64
    requires x <= 100
    returns 0
    trace depends on x
    stack 64
{
    let a: u64 := f1(x)
    let b: u64 := f2(x)
    return a - b
}
"""

# Soundness negative test: different arguments `x` vs `x + 1` must NOT be equated!
DIFF_ARG_BAD_SRC = """\
def classify(x) { if x >= 10 && x <= 20 then 1 else 0 }

fn classify_fn(x: u64) -> u64
    requires x <= 100
    returns classify(x) below 2
    trace depends on x
    stack 0
{
    if x >= 10 {
        if x <= 20 { return 1 }
    }
    return 0
}

fn entry_diff_bad(x: u64) -> u64
    requires x <= 99
    returns 0
    trace depends on x
    stack 64
{
    let a: u64 := classify_fn(x)
    let b: u64 := classify_fn(x + 1)
    if a >= b { return a - b }
    return b - a
}
"""


def _pack(src, fn_name, target="x86_64", out_dir=None):
    if out_dir is None:
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "t.ode"
            p.write_text(src)
            return ode_audit.pack_verified(
                str(p), out_obj=td + "/a.o", out_proof=td + "/a.p",
                fn_name=fn_name, target=target, c_abi=True, verifier=VERIFIER,
            )
    p = Path(out_dir) / "t.ode"
    p.write_text(src)
    return ode_audit.pack_verified(
        str(p), out_obj=str(Path(out_dir) / "a.o"), out_proof=str(Path(out_dir) / "a.p"),
        fn_name=fn_name, target=target, c_abi=True, verifier=VERIFIER,
    )


class TestSameCallEq(unittest.TestCase):
    def test_01_duplicate_call_branch_shown_both_arches_both_verifiers(self):
        for tgt in ("x86_64", "arm64"):
            with self.subTest(target=tgt):
                res = _pack(DUP_CALL_BRANCH_SRC, "entry_dup", target=tgt)
                self.assertEqual(res["verdict"], "shown")

    def test_02_duplicate_buf_call_known_equal_both_arches_both_verifiers(self):
        for tgt in ("x86_64", "arm64"):
            with self.subTest(target=tgt):
                res = _pack(DUP_BUF_CALL_SRC, "entry_buf_dup", target=tgt)
                self.assertEqual(res["verdict"], "shown")

    def test_03_two_helpers_same_returns_spec_known_equal(self):
        for tgt in ("x86_64", "arm64"):
            with self.subTest(target=tgt):
                res = _pack(TWO_HELPERS_SAME_SPEC_SRC, "entry_two", target=tgt)
                self.assertEqual(res["verdict"], "shown")

    def test_04_different_args_not_equated_refused(self):
        for tgt in ("x86_64", "arm64"):
            with self.subTest(target=tgt):
                with self.assertRaises((Exception, SystemExit)):
                    _pack(DIFF_ARG_BAD_SRC, "entry_diff_bad", target=tgt)

    def test_05_different_arg_binary_audited_directly_refused_both_verifiers(self):
        # Bypass concrete pre-filter: compile two calls `classify_fn(x)` and `classify_fn(x + 1)`
        # (vs valid `classify_fn(x + 0)` with same instruction shape) and verify BOTH verifiers refuse!
        valid_src = """\
def classify(x) { if x >= 10 && x <= 20 then 1 else 0 }

fn classify_fn(x: u64) -> u64
    requires x <= 100
    returns classify(x) below 2
    trace depends on x
    stack 0
{
    if x >= 10 {
        if x <= 20 { return 1 }
    }
    return 0
}

fn entry_direct(x: u64) -> u64
    requires x <= 99
    returns 0
    trace depends on x
    stack 64
{
    let a: u64 := classify_fn(x + 0)
    let b: u64 := classify_fn(x + 0)
    return a - b
}
"""
        bad_src = valid_src.replace("let b: u64 := classify_fn(x + 0)", "let b: u64 := classify_fn(x + 1)")
        with tempfile.TemporaryDirectory() as td:
            res = _pack(valid_src, "entry_direct", target="x86_64", out_dir=td)
            self.assertEqual(res["verdict"], "shown")
            ocl_bytes = ode_audit.parse_elf64((Path(td) / "a.o").read_bytes())["by_name"][".ode.ocl"][0]["body"]
            sym = res["symbol"]
            import odec, ode_unified
            wp = Path(td) / "bad.ode"
            wp.write_text(bad_src)
            parsed = ode_unified.parse_unified(bad_src, str(wp), c_abi_fn="entry_direct")
            inf_h = odec.compile_info(str(wp), "classify_fn", target="x86_64", parsed=parsed)
            inf_e = odec.compile_info(str(wp), "entry_direct", target="x86_64", parsed=parsed)
            bad_obj = ode_audit.merge_elf_objects(
                [inf_h["elf"], inf_e["elf"]], "x86-64",
                {"classify_fn": "h0", "entry_direct": sym}, sym,
                embedded_ocl_bytes=ocl_bytes,
            )
            bad_obj_path = Path(td) / "bad.o"
            bad_obj_path.write_bytes(bad_obj)
            for vname in ("odeverify", "verify2"):
                if vname == "verify2" and not VERIFY2_BIN.exists():
                    continue
                with self.subTest(verifier=vname):
                    aud = ode_audit.audit_binary(str(bad_obj_path), str(Path(td) / "a.p"), verifier=vname)
                    self.assertNotEqual(aud["verdict"], "shown", f"{vname} equated calls with different args: {aud}")


if __name__ == "__main__":
    unittest.main()
