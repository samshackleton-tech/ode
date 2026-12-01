#!/usr/bin/env python3
"""Causal tests for `stack` / `stack(x86_64)` / `stack(arm64)` on scalar parameter declarations (#6)."""
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "lang"), str(ROOT / "proof-core"), str(ROOT / "kcheck")]

import ode_audit
import ode_unified

VERIFY2_BIN = ROOT / "proof-core/verify2-rs/target/release/ode-verify2"
VERIFIER = "both" if VERIFY2_BIN.exists() else "odeverify"


def _pack(src, fn_name, target="x86_64"):
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "t.ode"
        p.write_text(src)
        return ode_audit.pack_verified(
            str(p), out_obj=td + "/a.o", out_proof=td + "/a.p",
            fn_name=fn_name, target=target, c_abi=True, verifier=VERIFIER,
        )


def _var_loc_str(src, fn_name, var_name, target="x86_64", c_abi_fn=None):
    u = ode_unified.parse_unified(src, "t.ode", c_abi_fn=c_abi_fn or fn_name)
    f = next(x for x in u["fns"] if x["name"] == fn_name)
    im = f["impls"][target]
    assert "hl_err" not in im, im.get("hl_err")
    for nm, _role, loc, _note in im["hl_meta"]["var_map"]:
        if nm == var_name:
            return loc
    raise AssertionError(f"`{var_name}` not found in var_map of `{fn_name}`")


LEAF_CLOB = """\
fn leaf6(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64) -> u64
    requires a <= 10, b <= 10, c <= 10, d <= 10, e <= 10, f <= 10
    returns 0 below 1
    trace depends on a, b, c, d, e, f
    stack 16
{
    let t0 := a + 1
    let t1 := b + 1
    let t2 := c + 1
    let t3 := d + 1
    let t4 := e + 1
    let t5 := f + 1
    let s := t0 + t1 + t2 + t3 + t4 + t5
    if s > 999 { return 1 }
    return 0
}
"""


class TestStackParams(unittest.TestCase):
    def test_01_identical_contract_hash_and_target_scoped_storage(self):
        base = """\
fn add3({p_a}, b: u64, c: u64) -> u64
    requires a <= 100, b <= 100, c <= 100
    returns a + b + c
    trace depends on a, b, c
    stack 64
{
    return a + b + c
}
"""
        s_plain = base.replace("{p_a}", "a: u64")
        s_x86 = base.replace("{p_a}", "stack(x86_64) a: u64")
        s_both = base.replace("{p_a}", "stack a: u64")
        s_arm = base.replace("{p_a}", "stack(arm64) a: u64")

        # Storage placement: target-scoped `stack(x86_64)` spills ONLY on x86_64 (free reg on arm64)!
        self.assertTrue(_var_loc_str(s_x86, "add3", "a", "x86_64").startswith("[sp+"))
        self.assertEqual(_var_loc_str(s_x86, "add3", "a", "arm64"), "x0")
        self.assertEqual(_var_loc_str(s_arm, "add3", "a", "x86_64"), "rdi")
        self.assertTrue(_var_loc_str(s_arm, "add3", "a", "arm64").startswith("[sp+"))
        self.assertTrue(_var_loc_str(s_both, "add3", "a", "x86_64").startswith("[sp+"))
        self.assertTrue(_var_loc_str(s_both, "add3", "a", "arm64").startswith("[sp+"))

        # Content-addressed `.ocl` contract ID MUST be identical regardless of `stack` storage!
        syms = set()
        for label, src in (("plain", s_plain), ("x86", s_x86), ("arm", s_arm), ("both", s_both)):
            for tgt in ("x86_64", "arm64"):
                with self.subTest(variant=label, target=tgt):
                    res = _pack(src, "add3", target=tgt)
                    self.assertEqual(res["verdict"], "shown")
                    syms.add(res["symbol"])
        self.assertEqual(len(syms), 1, f"stack param changed contract hash: {syms}")

    def test_02_stack_param_solves_call_live_overflow_without_body_renames(self):
        # 8 call-live scalar params on x86_64 exceed the 6 callee-saved regs; marking 2 params
        # `stack(x86_64)` in the signature frees 2 regs with ZERO edits to the body!
        body_tpl = LEAF_CLOB + """\
fn sum8({p_decl}) -> u64
    requires p0 <= 10, p1 <= 10, p2 <= 10, p3 <= 10, p4 <= 10, p5 <= 10, p6 <= 10, p7 <= 10
    returns p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7
    trace depends on p0, p1, p2, p3, p4, p5, p6, p7
    stack 128
{
    let z := leaf6(0, 0, 0, 0, 0, 0)
    return p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + z
}

fn entry(x: u64) -> u64
    requires x <= 10
    returns x + 1 + 2 + 3 + 4 + 5 + 6 + 7
    trace depends on x
    stack 256
{
    return sum8(x, 1, 2, 3, 4, 5, 6, 7)
}
"""
        plain_p = "p0: u64, p1: u64, p2: u64, p3: u64, p4: u64, p5: u64, p6: u64, p7: u64"
        stack_p = "stack(x86_64) p0: u64, stack(x86_64) p1: u64, p2: u64, p3: u64, p4: u64, p5: u64, p6: u64, p7: u64"
        # Confirm plain overflows on x86_64 and diagnostic mentions signature `stack(x86_64)`
        u_bad = ode_unified.parse_unified(body_tpl.replace("{p_decl}", plain_p), "t.ode", c_abi_fn="entry")
        f_bad = next(x for x in u_bad["fns"] if x["name"] == "sum8")
        self.assertIn("hl_err", f_bad["impls"]["x86_64"])
        self.assertIn("directly on the stack in the signature", str(f_bad["impls"]["x86_64"]["hl_err"]))
        # Marking p0, p1 as `stack(x86_64)` compiles AND packs `shown` on both arches & verifiers!
        src_ok = body_tpl.replace("{p_decl}", stack_p)
        for tgt in ("x86_64", "arm64"):
            with self.subTest(target=tgt):
                res = _pack(src_ok, "entry", target=tgt)
                self.assertEqual(res["verdict"], "shown")

    def test_03_stack_param_read_only_and_mutated_in_while_maintains_across_call(self):
        src_ro = LEAF_CLOB + """\
def count_to(p, lim, acc) { if p >= lim then acc else count_to(p + 1, lim, acc + 1) }

fn walk_ro(pos: u64, stack lim: u64) -> u64
    requires pos <= lim, lim <= 10
    returns count_to(pos, lim, 0)
    trace depends on pos, lim
    stack 64
{
    var p := pos
    var acc: u64 := 0
    while p < lim
        maintains pos <= p, p <= lim, acc <= p - pos, count_to(p, lim, acc) == count_to(pos, lim, 0)
        decreases lim - p
    {
        let z := leaf6(0, 0, 0, 0, 0, 0)
        acc := acc + 1 + z
        p := p + 1
    }
    return acc
}
"""
        src_mut = LEAF_CLOB + """\
def count_down(k, acc) { if k == 0 then acc else count_down(k - 1, acc + 1) }

fn walk_mut(stack k: u64, n: u64) -> u64
    requires k == n, n <= 10
    returns count_down(n, 0)
    trace depends on k, n
    stack 64
{
    var acc: u64 := 0
    while k > 0
        maintains k <= n, acc <= n - k, count_down(k, acc) == count_down(n, 0)
        decreases k
    {
        let z := leaf6(0, 0, 0, 0, 0, 0)
        acc := acc + 1 + z
        k := k - 1
    }
    return acc
}
"""
        for label, src, fn in (("read_only", src_ro, "walk_ro"), ("mutated", src_mut, "walk_mut")):
            for tgt in ("x86_64", "arm64"):
                with self.subTest(kind=label, target=tgt):
                    res = _pack(src, fn, target=tgt)
                    self.assertEqual(res["verdict"], "shown")

    def test_04_stack_u8_param_and_7th_private_callee_saved_arg_reg(self):
        src = LEAF_CLOB + """\
fn priv7(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, stack(x86_64) g: u8) -> u64
    requires a <= 10, b <= 10, c <= 10, d <= 10, e <= 10, f <= 10
    returns a + b + c + d + e + f + g
    trace depends on a, b, c, d, e, f, g
    stack 128
{
    // `g` arrives in `rbx` (callee-saved!) on x86_64; prologue must push `rbx` THEN store `rbx`
    // into `[rsp + off]` so `g` retains its entry value even when locals/copied params use `rbx`!
    let z := leaf6(0, 0, 0, 0, 0, 0)
    return a + b + c + d + e + f + g + z
}

fn entry7(x: u8) -> u64
    returns 1 + 2 + 3 + 4 + 5 + 6 + x
    trace depends on x
    stack 256
{
    return priv7(1, 2, 3, 4, 5, 6, x)
}
"""
        for tgt in ("x86_64", "arm64"):
            with self.subTest(target=tgt):
                res = _pack(src, "entry7", target=tgt)
                self.assertEqual(res["verdict"], "shown")

    def test_05_stack_param_constant_time_trace_discipline(self):
        src_ok = """\
fn ct_add(stack a: u64, b: u64) -> u64
    requires a <= 100, b <= 100
    returns a + b
    trace depends on nothing
    stack 64
{
    return a + b
}
"""
        src_leak = """\
fn ct_leak(stack a: u64, b: u64) -> u64
    requires a <= 100, b <= 100
    returns if a == 0 then b else a + b
    trace depends on nothing
    stack 64
{
    if a == 0 { return b }
    return a + b
}
"""
        for tgt in ("x86_64", "arm64"):
            with self.subTest(target=tgt):
                res = _pack(src_ok, "ct_add", target=tgt)
                self.assertEqual(res["verdict"], "shown")
                with self.assertRaises((Exception, SystemExit)):
                    _pack(src_leak, "ct_leak", target=tgt)

    def test_06_errors_buffer_param_bad_target_and_inline_refused(self):
        src_buf = """\
fn bad_buf(stack buf: n bytes, n: number) -> u64
    requires n >= 1
    returns buf[0]
    trace depends on buf, n
    stack 64
{
    return buf[0]
}
"""
        src_tgt = """\
fn bad_tgt(stack(mips) x: u64) -> u64
    requires x <= 10
    returns x
    trace depends on x
    stack 64
{
    return x
}
"""
        src_inl = """\
inline fn bad_inl(stack x: u64) -> u64 { return x }
fn top(x: u64) -> u64
    requires x <= 10
    returns x
    trace depends on x
    stack 64
{
    return bad_inl(x)
}
"""
        with self.assertRaises(ode_unified.UnifiedErr) as cm1:
            ode_unified.parse_unified(src_buf, "t.ode", c_abi_fn="bad_buf")
        self.assertIn("buffer parameter", str(cm1.exception))
        self.assertIn("stack", str(cm1.exception))

        with self.assertRaises(ode_unified.UnifiedErr) as cm2:
            ode_unified.parse_unified(src_tgt, "t.ode", c_abi_fn="bad_tgt")
        self.assertIn("mips", str(cm2.exception))

        with self.assertRaises(ode_unified.UnifiedErr) as cm3:
            ode_unified.parse_unified(src_inl, "t.ode", c_abi_fn="top")
        self.assertIn("stack", str(cm3.exception))

    def test_07_prologue_saves_stack_param_before_copied_param_reuses_its_reg(self):
        # On x86_64, `X86_CALLER_POOL` starts with `r9` (the 6th param reg). `leaf5` uses only
        # 5 arg regs (`rdi..r8`) and preserves `r9`. With `stack(x86_64) p5: u64` in `r9`, `p0`
        # (live across `leaf5`) is copied directly into the freed `r9`!
        # Prologue MUST store `r9` (`p5`) to `[rsp+off]` BEFORE `mov r9, rdi` (`p0`).
        src_x86 = """\
fn leaf5(a: u64, b: u64, c: u64, d: u64, e: u64) -> u64
    requires a <= 20, b <= 20, c <= 20, d <= 20, e <= 20
    returns a + b + c + d + e
    trace depends on a, b, c, d, e
    stack 0
{
    return a + b + c + d + e
}

fn reuse_r9(p0: u64, p1: u64, p2: u64, p3: u64, p4: u64, stack p5: u64) -> u64
    requires p0 <= 20, p1 <= 20, p2 <= 20, p3 <= 20, p4 <= 20, p5 <= 20
    returns (p1 + p2 + p3 + p4 + 1) + p0 * 2 + p5
    trace depends on p0, p1, p2, p3, p4, p5
    stack 64
{
    let r: u64 := leaf5(p1, p2, p3, p4, 1)
    return r + p0 * 2 + p5
}
"""
        res_x = _pack(src_x86, "reuse_r9", target="x86_64")
        self.assertEqual(res_x["verdict"], "shown")
        # Confirm `p0` actually copied into `r9` (the freed entry reg of `stack p5`)!
        self.assertEqual(_var_loc_str(src_x86, "reuse_r9", "p0", "x86_64"), "r9")

        # On arm64 C-ABI (8 params `x0..x7`), `leaf7` uses `x0..x6` and touches `x8..x11` while
        # preserving `x7`. With `stack p7: u64` in `x7`, `p0` (`x0`, live across `leaf7`) copies
        # directly into the freed `x7`! Prologue MUST store `x7` (`p7`) BEFORE `mov x7, x0` (`p0`).
        src_arm = """\
fn leaf7(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64) -> u64
    requires a <= 20, b <= 20, c <= 20, d <= 20, e <= 20, f <= 20, g <= 20
    returns a + b + c + d + e + f + g
    trace depends on a, b, c, d, e, f, g
    stack 0
{
    let t0 := a + b
    let t1 := c + d
    let t2 := e + f
    let t3 := g + 0
    return t0 + t1 + t2 + t3
}

fn reuse_x7(p0: u64, p1: u64, p2: u64, p3: u64, p4: u64, p5: u64, p6: u64, stack p7: u64) -> u64
    requires p0 <= 20, p1 <= 20, p2 <= 20, p3 <= 20, p4 <= 20, p5 <= 20, p6 <= 20, p7 <= 20
    returns (p1 + p2 + p3 + p4 + p5 + p6 + 1) + p0 * 2 + p7
    trace depends on p0, p1, p2, p3, p4, p5, p6, p7
    stack 64
{
    let r: u64 := leaf7(p1, p2, p3, p4, p5, p6, 1)
    return r + p0 * 2 + p7
}
"""
        res_a = _pack(src_arm, "reuse_x7", target="arm64")
        self.assertEqual(res_a["verdict"], "shown")
        self.assertEqual(_var_loc_str(src_arm, "reuse_x7", "p0", "arm64"), "x7")


if __name__ == "__main__":
    unittest.main()
