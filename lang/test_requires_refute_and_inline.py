"""Tests for multi-line `requires`/`trace` continuations, `refute_conc` `below`
and pure-scalar boundary probing, and `inline fn` single-use stack args,
left-associative BinOp temp lifetimes, and buffer-parameter errors."""

import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck")):
    if d not in sys.path:
        sys.path.insert(0, d)

import ode_audit
import ode_hl
import ode_unified

STD_DIR = os.path.join(ROOT, "std")


def _pack(src_text, fn_name, target, stores=()):
    with tempfile.TemporaryDirectory(prefix="ode_c6_") as td:
        p = os.path.join(td, "t.ode")
        with open(p, "w", encoding="utf-8") as f:
            f.write(src_text)
        try:
            ode_audit.pack_verified(
                p,
                out_obj=os.path.join(td, "t.o"),
                out_proof=os.path.join(td, "t.proof"),
                fn_name=fn_name,
                target=target,
                c_abi=True,
                stores=stores,
                verifier="both",
            )
            return "shown", ""
        except BaseException as exc:
            return "fail", str(exc)


class RequiresRefuteInlineTests(unittest.TestCase):
    def test_01_multiline_requires_and_trace_continuations(self):
        src = """
def sum_ok(a, b, n) {
    if (a + b) * 4 <= n then a + b else 0
}

fn check_sum(buf: n bytes, n: number, a: number, b: number) -> u64
    requires n <= 4096, a <= 512,
             (a + b) * 4 <= n, b <= 512
    returns sum_ok(a, b, n)
    trace depends on buf, n,
                     a, b
    stack 0
{
    return a + b
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                st, msg = _pack(src, "check_sum", arch)
                self.assertEqual(st, "shown", msg)

    def test_02_refute_conc_ret_below_and_high_scalar_boundary(self):
        # (a) Helper matches `returns` formula, yet violates `below 4294967297`
        #     ONLY when `pc` approaches `requires pc < 4294967296`.
        bad_below = """
def jpc(pc, off) {
    if off >= 32768 then
        if pc + 1 + off < 65536 then 4294967296 else pc + 1 + off - 65536
    else pc + 1 + off
}

fn jump_bad_below(pc: u64, off: u64) -> u64
    requires pc < 4294967296
    requires off < 65536
    returns jpc(pc, off) below 4294967297
    trace depends on pc, off
{
    if off >= 32768 {
        if pc + 1 + off < 65536 { return 4294967296 }
        return pc + 1 + off - 65536
    }
    return pc + 1 + off
}
"""
        # (b) Helper clamps at 4294967296, disagreeing with `jpc` ONLY for pc >= 4294967295.
        bad_clamp = """
def jpc(pc, off) {
    if off >= 32768 then
        if pc + 1 + off < 65536 then 4294967296 else pc + 1 + off - 65536
    else pc + 1 + off
}

fn jump_bad_clamp(pc: u64, off: u64) -> u64
    requires pc < 4294967296
    requires off < 65536
    returns jpc(pc, off) below 4294967297
    trace depends on pc, off
{
    if off >= 32768 {
        if pc + 1 + off < 65536 { return 4294967296 }
        return pc + 1 + off - 65536
    }
    let s := pc + 1 + off
    if s >= 4294967296 { return 4294967296 }
    return s
}
"""
        # (c) Valid helper with tight bound proves `shown` with zero false positives.
        good = """
def jpc(pc, off) {
    if off >= 32768 then
        if pc + 1 + off < 65536 then 4294967296 else pc + 1 + off - 65536
    else pc + 1 + off
}

fn jump_ok(pc: u64, off: u64) -> u64
    requires pc < 4294967296
    requires off < 65536
    returns jpc(pc, off) below 4295000064
    trace depends on pc, off
{
    if off >= 32768 {
        if pc + 1 + off < 65536 { return 4294967296 }
        return pc + 1 + off - 65536
    }
    return pc + 1 + off
}
"""
        # (d) Exact off-by-one boundary (`got == rb`): `x + 1` with `x <= 99` and `below 100`.
        exact_eq_below = """
def inc(x) { x + 1 }

fn inc_bad_eq(x: u64) -> u64
    requires x <= 99
    returns inc(x) below 100
    trace depends on x
{
    return x + 1
}
"""
        # (e) Exact `(hi, lo+1)` pair: bug fires ONLY when `a >= 100000` AND `b == 1`.
        hi_and_one = """
def sum2(a, b) { a + b }

fn sum_bad_hi_one(a: u64, b: u64) -> u64
    requires a <= 1000000, b <= 1000000
    returns sum2(a, b)
    trace depends on a, b
{
    if a >= 100000 && b == 1 { return 0 }
    return a + b
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch, case="bad_below"):
                st, msg = _pack(bad_below, "jump_bad_below", arch)
                self.assertEqual(st, "fail")
                self.assertIn("refused with a proof", msg)
                self.assertIn("violates contract bound `below 4294967297`", msg)
            with self.subTest(arch=arch, case="bad_clamp"):
                st, msg = _pack(bad_clamp, "jump_bad_clamp", arch)
                self.assertEqual(st, "fail")
                self.assertIn("refused with a proof", msg)
                self.assertIn("disagrees with contract", msg)
            with self.subTest(arch=arch, case="exact_eq_below"):
                st, msg = _pack(exact_eq_below, "inc_bad_eq", arch)
                self.assertEqual(st, "fail")
                self.assertIn("refused with a proof", msg)
                self.assertIn("violates contract bound `below 100`", msg)
            with self.subTest(arch=arch, case="hi_and_one"):
                st, msg = _pack(hi_and_one, "sum_bad_hi_one", arch)
                self.assertEqual(st, "fail")
                self.assertIn("refused with a proof", msg)
                self.assertIn("disagrees with contract", msg)
            with self.subTest(arch=arch, case="good"):
                st, msg = _pack(good, "jump_ok", arch)
                self.assertEqual(st, "shown", msg)

    def test_03_inline_single_use_stack_arg_and_binop_temp_lifetime(self):
        # 8 state u32x4 regs (all live after mix_round!) + 4 live locals (kv, ex, ch, maj)
        # = 12 live xmm regs on x86_64 (limit 14). Dropping EITHER the single-use `stack var`
        # exemption (+1) OR incremental BinOp folding (+1) pushes peak xmm to 15 (refused);
        # with both fixes active peak stays at 14 and verifies `shown` on both architectures.
        src = """
use vec = "7zpczpzr6tshzr6ew4fnhluakp3vs4q3xu4pndhflmztv6rdpqra"

def s1(e) { ((e >>> 6) ^ (e >>> 11)) ^ (e >>> 25) }
def lane_mix(a, b, c, d, e, f, g, h, w, kv) {
    (h + s1(e) + (g ^ (e & (f ^ g))) + kv + (kv ^ d) + w) + ((a & b) ^ ((a ^ b) & c))
        + b + c + d + e + f + g
}

inline fn big_s1(x: u32x4) -> u32x4 {
    return vec.rotr32(x, 6) ^ vec.rotr32(x, 11) ^ vec.rotr32(x, 25)
}

inline fn mix_round(
    var a: u32x4, var b: u32x4, var c: u32x4, var d: u32x4,
    var e: u32x4, var f: u32x4, var g: u32x4, var h: u32x4,
    wt: u32x4, kbuf: 16 bytes
) {
    let kv: u32x4 := kbuf.u32x4(0)
    let ex: u32x4 := kv ^ d
    let ch: u32x4 := g ^ (e & (f ^ g))
    let maj: u32x4 := (a & b) ^ ((a ^ b) & c)
    let t1: u32x4 := h +% big_s1(e) +% ch +% kv +% ex +% wt
    a := t1 +% maj
}

fn mix_test(out: 16 bytes, inp: 128 bytes, wbuf: 16 bytes, kbuf: 16 bytes)
    requires disjoint(out, inp, wbuf, kbuf, 1)
    ensures out = bytes_of([
        lane_mix(words(inp)[0], words(inp)[4], words(inp)[8], words(inp)[12],
                 words(inp)[16], words(inp)[20], words(inp)[24], words(inp)[28],
                 words(wbuf)[0], words(kbuf)[0]),
        lane_mix(words(inp)[1], words(inp)[5], words(inp)[9], words(inp)[13],
                 words(inp)[17], words(inp)[21], words(inp)[25], words(inp)[29],
                 words(wbuf)[1], words(kbuf)[1]),
        lane_mix(words(inp)[2], words(inp)[6], words(inp)[10], words(inp)[14],
                 words(inp)[18], words(inp)[22], words(inp)[26], words(inp)[30],
                 words(wbuf)[2], words(kbuf)[2]),
        lane_mix(words(inp)[3], words(inp)[7], words(inp)[11], words(inp)[15],
                 words(inp)[19], words(inp)[23], words(inp)[27], words(inp)[31],
                 words(wbuf)[3], words(kbuf)[3])
    ])
    stack 128
{
    var a: u32x4 := inp.u32x4(0)
    var b: u32x4 := inp.u32x4(16)
    var c: u32x4 := inp.u32x4(32)
    var d: u32x4 := inp.u32x4(48)
    var e: u32x4 := inp.u32x4(64)
    var f: u32x4 := inp.u32x4(80)
    var g: u32x4 := inp.u32x4(96)
    var h: u32x4 := inp.u32x4(112)
    stack var w0: u32x4 := wbuf.u32x4(0)
    mix_round(a, b, c, d, e, f, g, h, w0, kbuf)
    out.u32x4(0) := a +% b +% c +% d +% e +% f +% g
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                st, msg = _pack(src, "mix_test", arch, stores=(STD_DIR,))
                self.assertEqual(st, "shown", msg)

    def test_04_inline_mutated_stack_arg_preserves_by_value_semantics(self):
        # When caller passes a `stack var` BOTH as `var` (mutated) and by-value,
        # the by-value param MUST still copy before mutation (call-by-value semantics).
        src = """
inline fn add_old(var dst: u64, orig: u64) {
    dst := dst + 10
    dst := dst + orig
}

fn byval_test(x: u64) -> u64
    requires x <= 100
    returns x + 10 + x
    stack 32
{
    stack var s: u64 := x
    add_old(s, s)
    return s
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                st, msg = _pack(src, "byval_test", arch)
                self.assertEqual(st, "shown", msg)

    def test_05_inline_bytes_param_pointer_offset_clear_error(self):
        src = """
inline fn wr(out: 16 bytes, v: u64) {
    out.u64(0) := v
}

fn bad_slice(out: 32 bytes, v: u64)
    ensures out = bytes_of([0, 0, 0, 0, 0, 0, 0, 0])
    stack 0
{
    wr(out + 16, v)
}
"""
        with self.assertRaises(ode_unified.UnifiedErr) as cm:
            parsed = ode_unified.parse_unified(src, "t.ode", c_abi_fn="bad_slice")
            ode_unified.target_source_view(parsed, "x86_64", "t.ode")
        err = str(cm.exception)
        self.assertIn("inline fn `wr`", err)
        self.assertIn("`out`", err)
        self.assertNotIn("__inl_", err)
        self.assertNotIn("unsupported register variable type `bytes`", err)

    def test_06_count_var_uses_covers_all_hl_stmt_and_expr_forms(self):
        import hl_inline
        from hl_ast import (
            AssignStmt, BinOp, BlockStmt, Call, Cmp, ExprStmt, ForStmt, IfStmt,
            IndexLoad, LetStmt, NotOp, Num, ReturnStmt, Select, StoreStmt, Var, WhileStmt,
        )
        x = Var("x", 1)
        y = Var("y", 1)
        stmts = [
            LetStmt("t", "u64", IndexLoad("x", BinOp("+", x, Num(1, 1), 1), "u8", 1), False, 1),  # 2
            AssignStmt("t", ":=", Select(NotOp(Cmp("==", x, y, 1), 1), x, Call("f", [x], 1), 1), 1),  # 3
            StoreStmt("x", x, "u8", x, 1),  # 3
            IfStmt(Cmp("<", x, Num(5, 1), 1), [BlockStmt([ExprStmt(x, 1)], 1)], [ReturnStmt(x, 1)], 1),  # 3
            WhileStmt(Cmp("<", x, Num(9, 1), 1), [], [], None, [AssignStmt("t", ":=", x, 1)], 1),  # 2*(1+1)=4
            ForStmt("i", x, y, 1, False, [], [], None, [AssignStmt("t", ":=", x, 1)], 1),  # 1 + 2*1=3
        ]
        self.assertEqual(hl_inline._count_var_uses_stmts(stmts, "x"), 18)
        self.assertEqual(hl_inline._count_var_uses_stmts(stmts, "z"), 0)
        # Single use inside a loop must count as >= 2 (still hoisted out of loop).
        loop_only = [ForStmt("i", Num(0, 1), Num(4, 1), 1, False, [], [], None, [AssignStmt("t", ":=", x, 1)], 1)]
        self.assertGreaterEqual(hl_inline._count_var_uses_stmts(loop_only, "x"), 2)


if __name__ == "__main__":
    unittest.main()
