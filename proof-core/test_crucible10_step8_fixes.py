"""Causal regression tests for Ode Crucible Run 10 Steps 4-8 fixes.

Tests cover:
1. `proof-core/prove.py`: acyclic `join maintains` preserves prologue-saved
   parameter registers (`x19`, `x5`, `rbx`, ...) across `join` so subsequent
   calls passing `(src, sn)` succeed instead of losing `src`/`sn` to `join_written_regs`.
2. `lang/ode_unified.py`: bare token (e.g. `10240` missing `stack`) in a `fn`
   contract header reports the exact user `.ode` line number with a `stack`
   hint instead of leaking an internal merged-spec line number (`line 1736`).
3. `lang/ode_hl.py`: single-function local stack frame > 4095 bytes on `arm64`
   raises a clear `HLErr` naming the function, byte count, and 4095-byte limit
   instead of failing inside the AArch64 assembler (`5024 does not fit 12 bits`).
4. `lang/ode_tool.py`: `what a called function's contract says of its arguments
   is not followed` produces a clear nested-`def`-in-`ensures` hint.
5. `lang/ode_tool.py`: `no rule for >>` clearly states that `>>`/`<<` are not
   supported in specification expressions (use `/ 2^k` and `* 2^k`).
6. `paper/EXPERIMENTS/run_suite.py`: `classify_failure` maps `where the written
   places begin` to `place_error` and `no fn implementation found for target`
   to `compile_or_parse_error`.
"""
import os
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [
    str(ROOT / "lang"),
    str(ROOT / "proof-core"),
    str(ROOT / "kcheck"),
    str(ROOT / "paper" / "EXPERIMENTS"),
]

import ode_hl  # noqa: E402
import ode_tool  # noqa: E402
import ode_unified  # noqa: E402
import prove  # noqa: E402
import run_suite  # noqa: E402


JOIN_CALL_SRC = """\
def bsum(src, n) {
    if n < 2 then 0 else src[0] + src[1]
}

def second_ok(src, n) {
    if n < 2 then 0 else if src[1] == 0 then 0 else 1
}

def hdr_flag(src, n) {
    if n < 2 then 0
    else if src[0] == 0 then 0
    else if src[0] > 10 then second_ok(src, n)
    else 1
}

def check_fn(src, n) {
    if hdr_flag(src, n) == 0 then 0 else bsum(src, n)
}

fn inner_sum(src: sn bytes, sn: number) -> u64
    requires sn <= 256
    returns bsum(src, sn) below 512
    trace depends on src, sn
{
    if sn < 2 { return 0 }
    return src[0] + src[1]
}

fn check_second(src: sn bytes, sn: number) -> u64
    requires sn >= 2, sn <= 256
    returns second_ok(src, sn) below 2
    trace depends on src, sn
{
    if src[1] == 0 { return 0 }
    return 1
}

fn outer_check(src: sn bytes, sn: number) -> u64
    requires sn <= 256
    returns check_fn(src, sn) below 512
    trace depends on src, sn
{
    if sn < 2 { return 0 }
    let a := src[0]
    if a == 0 { return 0 }
    if a > 10 {
        let ok2 := check_second(src, sn)
        if ok2 == 0 { return 0 }
    }
    join maintains sn >= 2, sn <= 256, hdr_flag(src, sn) == 1
    let s := inner_sum(src, sn)
    return s
}
"""

BARE_STACK_NUM_SRC = """\
def id0(x) { x }

fn demo(x: u64) -> u64
    requires x <= 10
    returns id0(x) below 11
    10240
{
    return x
}
"""

BIG_ARM64_FRAME_SRC = """\
def zero0(x) { 0 }

fn big_frame(x: u64) -> u64
    requires x <= 10
    returns zero0(x) below 1
    stack 5120
for arm64 {
    buf a[2048] align 16
    buf b[2048] align 16
    buf c[512] align 16
    a[0] := 1
    b[0] := 1
    c[0] := 1
    return 0
}
"""


class TestCrucible10Step8Fixes(unittest.TestCase):
    def test_1_join_preserves_entry_params_for_callee_both_isas(self):
        """Acyclic `join maintains` must keep prologue-saved `(src, sn)` so a callee succeeds."""
        # Regression check: broken `join_written_regs` must not strip entry-saved regs
        self.assertFalse(
            hasattr(prove, "join_written_regs"),
            "join_written_regs walked back to prologue and stripped saved parameter registers",
        )
        with tempfile.TemporaryDirectory(prefix="ode_c10_join_") as td:
            src_p = Path(td) / "join_call.ode"
            src_p.write_text(JOIN_CALL_SRC, encoding="utf-8")
            for target in ("x86_64", "arm64"):
                out_o = Path(td) / f"out_{target}.o"
                out_pf = Path(td) / f"out_{target}.proof"
                rc = ode_tool.main([
                    "pack", str(src_p),
                    "--fn", "outer_check",
                    "--target", target,
                    "--verifier", "both",
                    "--out", str(out_o),
                    "--proof", str(out_pf),
                ])
                self.assertEqual(rc, 0, f"outer_check with join maintains failed on {target}")

    def test_2_bare_integer_contract_clause_reports_exact_user_line(self):
        """Bare `10240` on line 6 reports user line 6 and suggests `stack 10240`."""
        with self.assertRaises(ode_unified.UnifiedErr) as ctx:
            ode_unified.parse_unified(BARE_STACK_NUM_SRC, src="demo.ode", target="x86_64")
        msg = str(ctx.exception)
        self.assertIn("demo.ode: line 6:", msg)
        self.assertIn("stack 10240", msg)

    def test_3_arm64_frame_over_4095_raises_clear_hl_error(self):
        """A single arm64 function with local frame > 4095 B raises clear HLErr before asm."""
        with self.assertRaises((ode_hl.HLErr, ode_unified.UnifiedErr)) as ctx:
            ode_unified.parse_unified(BIG_ARM64_FRAME_SRC, src="big.ode", target="arm64")
        msg = str(ctx.exception)
        self.assertIn("big_frame", msg)
        self.assertIn("4095", msg)
        self.assertIn("split", msg.lower())

    def test_4_nested_def_in_callee_ensures_hint(self):
        """`what a called function's contract says of its arguments is not followed` gets a hint."""
        hint = ode_tool._diagnostic_hint(
            "refused: what a called function's contract says of its arguments is not followed",
            "x86_64",
        )
        self.assertIsNotNone(hint)
        self.assertIn("ensures", hint)
        self.assertIn("nested", hint.lower())

    def test_5_no_rule_for_shift_hint_explains_spec_disallows_shifts(self):
        """`no rule for >>` clearly tells coders that spec expressions do not support `>>`/`<<`."""
        hint = ode_tool._diagnostic_hint("refused: no rule for >>", "x86_64")
        self.assertIsNotNone(hint)
        self.assertIn("not supported", hint.lower())
        self.assertNotIn("also available", hint.lower())

    def test_6_classify_failure_maps_place_and_missing_target(self):
        """Crucible classifier avoids `other` for written-places-begin and missing target impl."""
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "refused: a place: where the written places begin is not known by a number",
                1,
            ),
            "place_error",
        )
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "ode: /tmp/x25519.ode: no `fn` implementation found for target `arm64`",
                1,
            ),
            "compile_or_parse_error",
        )

    def test_7_requires_clause_and_buffer_image_and_empty_body_exact_lines(self):
        """`requires` def-calls, buffer-image `=`, and empty bodies report exact source lines."""
        src_req = (
            "def ok(a, n) { 1 }\n"
            "fn f(a: n bytes, n: number) -> u64\n"
            "    requires ok(a, n) == 1\n"
            "    returns ok(a, n) below 2\n"
            "{ return 1 }\n"
        )
        with self.assertRaises(ode_unified.UnifiedErr) as ctx:
            ode_unified.parse_unified(src_req, src="req.ode", target="x86_64")
        msg = str(ctx.exception)
        self.assertIn("req.ode: line 2:", msg)
        self.assertIn("ok(a, n) == 1", msg)
        self.assertIn("not allowed in `requires`", msg)

        src_buf_eq = (
            "def zeros(n) { [0 for i in 0..32] }\n"
            "fn g(wt: 32 bytes, n: number) -> u64\n"
            "    requires wt = zeros(n)\n"
            "    returns 0 below 1\n"
            "{ return 0 }\n"
        )
        with self.assertRaises(ode_unified.UnifiedErr) as ctx2:
            ode_unified.parse_unified(src_buf_eq, src="bufeq.ode", target="x86_64")
        self.assertIn("cannot assert a buffer image in `requires`", str(ctx2.exception))

        src_empty = (
            "def z(x) { 0 }\n"
            "fn empty_fn(x: u64) -> u64\n"
            "    returns z(x) below 1\n"
            "{\n    // TODO\n}\n"
        )
        with self.assertRaises(ode_unified.UnifiedErr) as ctx3:
            ode_unified.parse_unified(src_empty, src="empty.ode", target="arm64")
        self.assertIn("has an empty body", str(ctx3.exception))

    def test_8_select_vs_short_circuit_calls_writes_slice_and_named_args(self):
        """Distinct `select` vs `&&`/`||` call errors, fixed `writes` slice, and named call args."""
        src_sel = (
            "def id0(x) { x }\n"
            "fn h(x: u64) -> u64\n    requires x <= 10\n    returns id0(x) below 11\n{ return x }\n"
            "fn f(x: u64) -> u64\n    requires x <= 10\n    returns id0(x) below 11\n"
            "    trace depends on x\n"
            "{\n    return select(x < 5, h(x), 0)\n}\n"
        )
        def _compile_x86(src_txt, nm):
            p = ode_unified.parse_unified(src_txt, src=nm, target="x86_64")
            return ode_unified.target_source_view(p, "x86_64", src=nm)

        with self.assertRaises((ode_hl.HLErr, ode_unified.UnifiedErr)) as c_sel:
            _compile_x86(src_sel, "sel.ode")
        self.assertIn("ONLY if `h`'s preconditions hold on both paths", str(c_sel.exception))

        src_sc = (
            "def id0(x) { x }\n"
            "fn h(x: u64) -> u64\n    requires x <= 10\n    returns id0(x) below 11\n{ return x }\n"
            "fn f(x: u64) -> u64\n    requires x <= 10\n    returns id0(x) below 11\n"
            "    trace depends on x\n"
            "{\n    if x < 5 && h(x) == 0 { return 0 }\n    return x\n}\n"
        )
        with self.assertRaises((ode_hl.HLErr, ode_unified.UnifiedErr)) as c_sc:
            _compile_x86(src_sc, "sc.ode")
        self.assertIn("do not hoist it ahead of short-circuit", str(c_sc.exception))

        src_slice = (
            "def zeros() { [0 for i in 0..32] }\n"
            "fn f(out: 32 bytes)\n    ensures out = zeros()\n"
            "{\n    for i in 0..32 writes out[0..32] = zeros() { out[i] := 0 }\n}\n"
        )
        with self.assertRaises((ode_hl.HLErr, ode_unified.UnifiedErr)) as c_sl:
            _compile_x86(src_slice, "sl.ode")
        self.assertIn("fixed slice `out[0..32]` is not supported", str(c_sl.exception))

        src_named = (
            "def id0(x) { x }\n"
            "fn h(x: u64) -> u64\n    requires x <= 10\n    returns id0(x) below 11\n{ return x }\n"
            "fn f(x: u64) -> u64\n    requires x <= 10\n    returns id0(x) below 11\n"
            "{\n    return h(out = x)\n}\n"
        )
        with self.assertRaises((ode_hl.HLErr, ode_unified.UnifiedErr)) as c_nm:
            _compile_x86(src_named, "nm.ode")
        self.assertIn("calls in Ode are positional", str(c_nm.exception))

    def test_9_written_byte_offset_phase_and_implicit_ret_and_runtime_loop_hint(self):
        """`ProveMain` prints run/offset/phase; implicit `ret` is not called an early loop return."""
        # Runtime-loop unfolding depth hint does NOT advise `unroll` `join maintains`
        hint_rt = ode_tool._diagnostic_hint(
            "need spec\nc 2\no 14\nh 1",
            "x86_64",
            info={"hl_meta": {"loops": [{"kind": "for", "line": 10, "end_line": 20}]}},
            row={"line": 15},
        )
        self.assertIn("inside this loop", hint_rt)
        self.assertNotIn("long replicated", hint_rt)

        # Live written-byte refusal on missing loop `writes` prints run, offset, phase, and function return site
        bad_out = (
            "def zeros() { [0 for i in 0..8] }\n"
            "fn fill_bad(out: 8 bytes)\n"
            "    ensures out = zeros()\n"
            "    stack 0\n"
            "{\n"
            "    for i in 0..8 {\n"
            "        out[i] := 0\n"
            "    }\n"
            "}\n"
        )
        with tempfile.TemporaryDirectory(prefix="ode_c10_wb_") as td:
            p = Path(td) / "fill_bad.ode"
            p.write_text(bad_out, encoding="utf-8")
            import subprocess
            for target in ("x86_64", "arm64"):
                r = subprocess.run(
                    [sys.executable, str(ROOT / "lang" / "ode_tool.py"), "pack", str(p),
                     "--fn", "fill_bad", "--target", target,
                     "--out", str(Path(td) / f"b_{target}.o"),
                     "--proof", str(Path(td) / f"b_{target}.proof")],
                    capture_output=True, text=True,
                )
                self.assertNotEqual(r.returncode, 0)
                comb = r.stdout + r.stderr
                self.assertIn("offset 0, phase ensures-return", comb, comb)
                self.assertIn("obligation site: function return (after loop", comb, comb)
                self.assertNotIn("early return inside", comb, comb)

    def test_10_writable_varlen_bytes_and_statement_requires_detail(self):
        """Writable variable-length `dst: n bytes` reports fixed-size requirement clearly."""
        bad_varlen = (
            "def z(n) { [0 for i in 0..8] }\n"
            "fn bad_out(dst: n bytes, n: number)\n"
            "    requires n == 8\n"
            "    ensures dst = z(n)\n"
            "    stack 0\n"
            "{\n    dst[0] := 0\n}\n"
        )
        with tempfile.TemporaryDirectory(prefix="ode_c10_vl_") as td:
            p = Path(td) / "vl.ode"
            p.write_text(bad_varlen, encoding="utf-8")
            import subprocess
            r = subprocess.run(
                [sys.executable, str(ROOT / "lang" / "ode_tool.py"), "pack", str(p),
                 "--fn", "bad_out", "--target", "x86_64",
                 "--out", str(Path(td) / "v.o"), "--proof", str(Path(td) / "v.proof")],
                capture_output=True, text=True,
            )
            self.assertNotEqual(r.returncode, 0)
            self.assertIn("fixed literal byte count", r.stdout + r.stderr)


if __name__ == "__main__":
    unittest.main()
