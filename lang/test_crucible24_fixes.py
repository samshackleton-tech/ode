#!/usr/bin/env python3
"""Causal dual-ISA tests for Crucible 24 (c645) Steps 4-9 compiler, prover, diagnostic, & harness fixes."""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
for d in ("lang", "proof-core", "core", "arm64", "kcheck", "paper/EXPERIMENTS"):
    p = str(ROOT / d)
    if p not in sys.path:
        sys.path.insert(0, p)

import ode2_parse
import ode_audit
import ode_tool
import ode_unified
import run_suite




class TestCrucible24Fixes(unittest.TestCase):
    def test_01_preserves_all_return_tail_call_both_isas(self):
        """A `preserves_all` function whose only call is a syntactic tail call (`return helper(...)`)
        must reserve `x30` (arm64) and call alignment (x86_64) when lowering to a non-tail call."""
        src = """spec fn pick(a: nat, b: nat, k: nat) -> nat {
    if k == 4 { (a + b) % 18446744073709551616 } else { a }
}

fn add_pair(a: u64, b: u64) -> u64
    ensures result == (a + b) % 18446744073709551616
    calling { preserves_all }
{
    return a +% b
}

fn dispatch(a: u64, b: u64, k: vartime u64) -> u64
    ensures result == pick(a, b, k)
    calling { preserves_all }
{
    if k == 4 {
        return add_pair(a, b)
    }
    return a
}

extern "C" fn top_dispatch(a: u64, b: u64, k: vartime u64) -> u64
    ensures result == pick(a, b, k)
    stack(128)
{
    return dispatch(a, b, k)
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_c24_tail_") as td:
            sp = os.path.join(td, "tail.ode")
            with open(sp, "w", encoding="utf-8") as f:
                f.write(src)
            for arch in ("x86_64", "arm64"):
                op = os.path.join(td, f"tail_{arch}.o")
                res = ode_audit.pack_verified(
                    sp, op, fn_name="top_dispatch", target=arch,
                    c_abi=True, verifier='both',
                )
                self.assertEqual(res["verdict"], "shown", (arch, res))

    def test_02_void_inline_tail_call_statement_both_isas(self):
        """Standalone void `inline fn` call on the last line of an `inline fn` body expands
        as a statement (not as a value), while genuine value-position use still refuses."""
        src = """inline fn bump(out dst: [2]u8, v: u8) {
    dst[1] := v +% 1
}

inline fn fill_pair(out dst: [2]u8, v: u8) {
    dst[0] := v
    bump(dst, v)
}

extern "C" fn write_pair(out dst: [2]u8, v: u8)
    ensures dst == [v, (v + 1) % 256]
    stack(0)
{
    fill_pair(dst, v)
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_c24_void_") as td:
            sp = os.path.join(td, "void_tail.ode")
            with open(sp, "w", encoding="utf-8") as f:
                f.write(src)
            for arch in ("x86_64", "arm64"):
                op = os.path.join(td, f"void_tail_{arch}.o")
                res = ode_audit.pack_verified(
                    sp, op, fn_name="write_pair", target=arch,
                    c_abi=True, verifier='both',
                )
                self.assertEqual(res["verdict"], "shown", (arch, res))

        bad_val = """inline fn bump(out dst: [2]u64, v: u64) {
    dst[1] := v +% 1
}
extern "C" fn bad_use(out dst: [2]u64, v: u64) -> u64
    ensures result == 0
    stack(0)
{
    let x = bump(dst, v)
    return x
}
"""
        with self.assertRaises(ode_unified.UnifiedErr) as ctx:
            ode_unified.parse_unified(bad_val, "<bad_void_val>", target="x86_64")
        self.assertIn("used as a value", str(ctx.exception))

    def test_03_void_preserves_all_loop_keeps_rax_both_isas(self):
        """A void `preserves_all` caller invoking a void `preserves_all` callee in a loop keeps
        `rax` across the loop header on x86-64 (instead of assuming `.call` clobbers `rax`)."""
        src = """record Box1 {
    w0: u64,
}

spec fn step_n(x: nat, n: nat) -> nat
    decreases n
{
    if n == 0 { x % 18446744073709551616 } else { step_n((x + 1) % 18446744073709551616, n - 1) }
}

fn inc_box(out o: Box1, x: u64)
    ensures o.w0 == (x + 1) % 18446744073709551616
    calling { preserves_all }
{
    o.w0 := x +% 1
}

fn repeat_inc(out o: Box1, x: u64)
    ensures o.w0 == step_n(x, 4)
    calling { preserves_all }
{
    frame var cur: Box1
    frame var tmp: Box1
    cur.w0 := x
    for i in 0..4
        invariant step_n(x, 4) == step_n(cur.w0, 4 - i)
    {
        inc_box(out tmp, cur.w0)
        cur.w0 := tmp.w0
    }
    o.w0 := cur.w0
}

extern "C" fn top_repeat(out o: Box1, x: u64)
    ensures o.w0 == step_n(x, 4)
    stack(256)
{
    repeat_inc(o, x)
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_c24_rax_") as td:
            sp = os.path.join(td, "keep_rax.ode")
            with open(sp, "w", encoding="utf-8") as f:
                f.write(src)
            for arch in ("x86_64", "arm64"):
                op = os.path.join(td, f"keep_rax_{arch}.o")
                res = ode_audit.pack_verified(
                    sp, op, fn_name="top_repeat", target=arch,
                    c_abi=True, verifier='both',
                )
                self.assertEqual(res["verdict"], "shown", (arch, res))

    def test_04_byte_prefix_le_bytes_strided_spec_both_isas(self):
        """Byte-indexed prefix `out[0..off] == f(...)[0..off]` on `out: out [32]u8` against
        `le_bytes(8, [...])`: the bound may be any number that is seen to be a multiple of 8. One that is none is refused, and it is said why."""
        src = """spec fn seq4(base: nat) -> [32]u8 {
    le_bytes(8, [base + j for j in 0..4])
}

spec fn wrap_seq4(base: nat) -> [32]u8 {
    seq4(base)
}

extern "C" fn fill_seq4(out dst: [32]u8, base: u64 in 0..1000)
    ensures dst == wrap_seq4(base)
    stack(0)
{
    dst.u64(0) := base
    dst.u64(8) := base + 1
    var rank: vartime u64 := 1
    for off in 16..32 step 8
        invariant off == (rank * 2) * 4 + 8, rank >= 1, rank <= 3,
                  dst[0..off] == wrap_seq4(base)[0..off]
    {
        dst.u64(off) := base + rank + 1
        rank := rank + 1
    }
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_c24_leb_") as td:
            sp = os.path.join(td, "seq4.ode")
            with open(sp, "w", encoding="utf-8") as f:
                f.write(src)
            for arch in ("x86_64", "arm64"):
                op = os.path.join(td, f"seq4_{arch}.o")
                res = ode_audit.pack_verified(
                    sp, op, fn_name="fill_seq4", target=arch,
                    c_abi=True, verifier='both',
                )
                self.assertEqual(res["verdict"], "shown", (arch, res))

        steps = """spec fn seq4(base: nat) -> [32]u8 { le_bytes(8, [base + j for j in 0..4]) }
extern "C" fn seq(out dst: [32]u8, base: u64 in 0..1000)
    ensures dst == seq4(base)
{
    for off in 0..32 step 8 invariant dst[0..off] == seq4(base)[0..off] { dst.u64(off) := base + (off >> 3) }
}
"""
        halves = steps.replace("step 8", "step 4").replace("dst.u64(off) := base + (off >> 3)", "dst.u32(off) := u32(select(off & 7 == 0, base + (off >> 3), 0))")
        with tempfile.TemporaryDirectory() as td:
            sp, op = os.path.join(td, "seq.ode"), os.path.join(td, "seq.o")
            for text, words in ((steps, "shown"), (halves, "its elements are of 8 bytes")):
                Path(sp).write_text(text)
                for arch in ("x86_64", "arm64"):
                    with self.subTest(words, arch=arch):
                        r = subprocess.run([sys.executable, str(ROOT / "lang/ode_tool.py"), "pack", sp, "--out", op, "--target", arch], capture_output=True, text=True)
                        self.assertEqual(r.returncode, words != "shown", r.stdout + r.stderr)
                        self.assertIn(words, r.stdout + r.stderr)

    def test_05_diagnostics_operators_and_classifiers(self):
        """`<<<`/`==>` lexer messages, exact kept-reg hint, trace-aware `need compare`, and classifiers."""
        with self.assertRaises(ode2_parse.Ode2ParseErr) as c1:
            ode2_parse.parse_ode2("fn f(x: u64) -> u64 ensures result == x stack(0) { return x <<< 1 }", src="<rot>")
        self.assertIn("`<<<`", str(c1.exception))

        with self.assertRaises(ode2_parse.Ode2ParseErr) as c2:
            ode2_parse.parse_ode2("spec fn p(a: nat) -> bool { a == 0 ==> a < 1 }", src="<imp>")
        self.assertIn("`==>`", str(c2.exception))

        h_rax = ode_tool._diagnostic_hint(
            "at the return a register a callee keeps (rax) does not hold what it held at entry",
            "x86_64",
            info={"hl": True},
        )
        self.assertIn("`rax`", h_rax)
        self.assertNotIn("rbp", h_rax)

        # Pass real rows through the formatter. A hand-built 'goal' string
        # hid a bug: the live parser never supplied such a field.
        for arch, i, k in [('x86_64', 7, 6), ('arm64', 0, 1)]:
            def compare(row):
                return ode_tool.format_source_diagnostic(
                    {'f': {'hl_meta': {'fn': 'f'}}}, None, 'f', 'need compare\ngs ' + row, target=arch,
                    contract={'trace': ['i'], 'args': [('i', 'number'), ('k', 'number')]})[0]
            for row in ['-1 94:1', f'0 {i}:1 {k}:-1', f'0 {i}:1 14:-1']:
                hint = compare(row)
                self.assertIn('never add a machine branch on data kept out of the trace', hint)
                self.assertNotIn('`if ... { ... } else { ... }`', hint)
            self.assertIn('`if ... { ... } else { ... }`', compare(f'0 {i}:1'))

        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "refused in read_fcs (x.ode:89):\n"
                "  refused: at the return the register that held the address to return to does not hold what it held at entry",
                1,
            ),
            "return_address_refusal",
        )
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "ode: x.ode: line 390: `for` loop bound must be `trace`-authorized",
                2,
            ),
            "trace_refusal",
        )
        # Secondary block must not override primary failure classification.
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "refused in f (x.ode:10):\n  need entail\n"
                "also, other functions in this file also fail proof:\n"
                "  refused: at the return the register that held the address to return to does not hold what it held at entry",
                1,
            ),
            "arith_need_entail",
        )


if __name__ == "__main__":
    unittest.main()
