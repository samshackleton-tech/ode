#!/usr/bin/env python3
"""Causal tests for proof-clause local liveness across calls in hl_alloc._analyze_calls_and_vars."""
import os
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "lang"), str(ROOT / "proof-core"), str(ROOT / "kcheck")]

import ode_audit
import ode_unified
from hl_ast import X86_CALLEE_SAVED, ARM_CALLEE_SAVED

VERIFIER = "both" if (ROOT / "proof-core/ode-verify2/target/release/ode-verify2").exists() else "odeverify"


def _pack(src, fn_name, target="x86_64"):
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "t.ode"
        p.write_text(src)
        return ode_audit.pack_verified(
            str(p), out_obj=td + "/a.o", out_proof=td + "/a.p",
            fn_name=fn_name, target=target, c_abi=True, verifier=VERIFIER,
        )


def _var_reg(src, fn_name, var_name, target="x86_64", c_abi_fn=None):
    u = ode_unified.parse_unified(src, "t.ode", c_abi_fn=c_abi_fn or fn_name)
    f = next(x for x in u["fns"] if x["name"] == fn_name)
    for nm, _role, loc, _note in f["impls"][target]["hl_meta"]["var_map"]:
        if nm == var_name:
            return loc
    raise AssertionError(f"variable `{var_name}` not found in var_map of `{fn_name}`")


def _survives_clobber_all(src, fn_name, reg, target):
    """True if `reg` is preserved across `clobber_all` on `target` (callee-saved or outside callee clobber mask)."""
    if target == "x86_64":
        return reg in set(X86_CALLEE_SAVED)
    if reg in set(ARM_CALLEE_SAVED):
        return True
    u = ode_unified.parse_unified(src, "t.ode", c_abi_fn=fn_name)
    cf = next(x for x in u["fns"] if x["name"] == "clobber_all")
    clob = set(cf["impls"][target]["hl_meta"].get("clobbers") or ())
    if not clob:
        # Derive written regs from lowered body if hl_meta omits clobbers
        for _nm, _role, loc, _note in cf["impls"][target]["hl_meta"]["var_map"]:
            clob.add(loc)
    return reg not in clob


# Helper that writes every caller-saved scalar register on x86_64 (rdi, rsi, rdx, rcx, r8, r9, r11)
# and on arm64 (x0..x11) so any caller local live across it MUST be placed in a callee-saved reg.
CLOBBER_HELPER_SRC = """\
fn clobber_all(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64) -> u64
    requires a <= 10, b <= 10, c <= 10, d <= 10, e <= 10, f <= 10
    returns 0 below 1
    trace depends on a, b, c, d, e, f
    stack 8
{
    let t0 := a + 1
    let t1 := b + 1
    let t2 := c + 1
    let t3 := d + 1
    let t4 := e + 1
    let t5 := f + 1
    let t6 := t0 + 2
    let t7 := t0 + t1 + t2 + t3 + t4 + t5 + t6
    if t7 > 999 { return 1 }
    return 0
}
"""


class TestProofClauseCallLiveness(unittest.TestCase):
    def test_01_while_maintains_local_survives_call_and_proves(self):
        src = CLOBBER_HELPER_SRC + """\
def count_to(p, lim, acc) { if p >= lim then acc else count_to(p + 1, lim, acc + 1) }

fn walk_while(pos: u64, lim: u64) -> u64
    requires pos <= lim, lim <= 10
    returns count_to(pos, lim, 0)
    trace depends on pos, lim
    stack 64
{
    let start := pos
    var p := pos
    var acc: u64 := 0
    while p < lim
        maintains start <= p, p <= lim, acc <= p - start, count_to(p, lim, acc) == count_to(start, lim, 0)
        decreases lim - p
    {
        let z := clobber_all(0, 0, 0, 0, 0, 0)
        acc := acc + 1 + z
        p := p + 1
    }
    return acc
}
"""
        for tgt, cs in (("x86_64", set(X86_CALLEE_SAVED)), ("arm64", set(ARM_CALLEE_SAVED))):
            with self.subTest(target=tgt):
                reg = _var_reg(src, "walk_while", "start", target=tgt)
                self.assertTrue(_survives_clobber_all(src, "walk_while", reg, tgt), f"`start` in while maintains must survive clobbering call on {tgt}, got {reg}")
                res = _pack(src, "walk_while", target=tgt)
                self.assertEqual(res["verdict"], "shown")

    def test_02_for_maintains_and_writes_local_survives_call(self):
        src = CLOBBER_HELPER_SRC + """\
def zeros(k) { [ 0 for j in 0..4 ] }

fn fill_for(out: 4 bytes, base: u64) -> u64
    requires base <= 10
    ensures out = zeros(base)
    returns base
    trace depends on base
    stack 64
{
    let tag := base
    for i in 0..4
        maintains tag == base
        writes out[.. i] = zeros(base)
    {
        let z := clobber_all(0, 0, 0, 0, 0, 0)
        out[i] := z
    }
    return base
}
"""
        src_writes_only = CLOBBER_HELPER_SRC + """\
def zeros(k) { [ 0 for j in 0..4 ] }

fn fill_for_w(out: 4 bytes, base: u64) -> u64
    requires base <= 10
    returns base
    trace depends on base
    stack 64
{
    let w_only := base
    for i in 0..4
        writes out[.. i] = zeros(w_only)
    {
        let z := clobber_all(0, 0, 0, 0, 0, 0)
        out[i] := z
    }
    return base
}
"""
        for tgt, cs in (("x86_64", set(X86_CALLEE_SAVED)), ("arm64", set(ARM_CALLEE_SAVED))):
            with self.subTest(target=tgt):
                reg_tag = _var_reg(src, "fill_for", "tag", target=tgt)
                self.assertIn(reg_tag, cs, f"`tag` in for maintains must survive clobbering call on {tgt}, got {reg_tag}")
                res = _pack(src, "fill_for", target=tgt)
                self.assertEqual(res["verdict"], "shown")
                reg_w = _var_reg(src_writes_only, "fill_for_w", "w_only", target=tgt)
                self.assertIn(reg_w, cs, f"`w_only` in for writes must survive clobbering call on {tgt}, got {reg_w}")

    def test_03_join_local_survives_call_and_proves(self):
        src = CLOBBER_HELPER_SRC + """\
def same_val(x) { x }

fn join_after_call(x: u64, flag: u64) -> u64
    requires x <= 50, flag <= 1
    returns same_val(x)
    trace depends on x, flag
    stack 64
{
    let orig := x
    var r: u64 := 0
    if flag == 0 {
        let z := clobber_all(0, 0, 0, 0, 0, 0)
        r := x + z
    } else {
        let z := clobber_all(0, 0, 0, 0, 0, 0)
        r := x + z
    }
    join maintains r == orig, orig == x
    return r
}
"""
        for tgt, cs in (("x86_64", set(X86_CALLEE_SAVED)), ("arm64", set(ARM_CALLEE_SAVED))):
            with self.subTest(target=tgt):
                reg = _var_reg(src, "join_after_call", "orig", target=tgt)
                self.assertTrue(_survives_clobber_all(src, "join_after_call", reg, tgt), f"`orig` in join maintains must survive clobbering call on {tgt}, got {reg}")
                res = _pack(src, "join_after_call", target=tgt)
                self.assertEqual(res["verdict"], "shown")

        # Auto-carried `writes` on a later `join` after a call must also keep its local alive across the call.
        src_carried_join = CLOBBER_HELPER_SRC + """\
def z4(k) { [ 0 for j in 0..4 ] }

fn carried_join(out: 4 bytes, base: u64, flag: u64) -> u64
    requires base <= 10, flag <= 1
    returns base
    trace depends on base, flag
    stack 64
{
    let w_tag := base
    for i in 0..4
        writes out[.. i] = z4(w_tag)
    {
        out[i] := 0
    }
    var r: u64 := 0
    if flag == 0 {
        let z := clobber_all(0, 0, 0, 0, 0, 0)
        r := base + z
    } else {
        let z := clobber_all(0, 0, 0, 0, 0, 0)
        r := base + z
    }
    join maintains r == base
    return r
}
"""
        reg_cj = _var_reg(src_carried_join, "carried_join", "w_tag", target="x86_64")
        self.assertIn(reg_cj, set(X86_CALLEE_SAVED), f"`w_tag` in carried join writes must survive call, got {reg_cj}")

    def test_04_pre_loop_call_and_decreases_local_survive_call(self):
        src = CLOBBER_HELPER_SRC + """\
def rem(p, lim, acc) { if p >= lim then acc else rem(p + 1, lim, acc + 1) }

fn pre_call_while(pos: u64, lim: u64) -> u64
    requires pos <= lim, lim <= 10
    returns rem(pos, lim, 0)
    trace depends on pos, lim
    stack 64
{
    let start := pos
    let bound := lim
    let z := clobber_all(0, 0, 0, 0, 0, 0)
    var p := pos + z
    var acc: u64 := 0
    while p < lim
        maintains start <= p, p <= lim, acc <= p - start, rem(p, lim, acc) == rem(start, lim, 0)
        decreases bound - p
    {
        let z2 := clobber_all(0, 0, 0, 0, 0, 0)
        acc := acc + 1 + z2
        p := p + 1
    }
    return acc
}
"""
        for tgt, cs in (("x86_64", set(X86_CALLEE_SAVED)), ("arm64", set(ARM_CALLEE_SAVED))):
            with self.subTest(target=tgt):
                reg_s = _var_reg(src, "pre_call_while", "start", target=tgt)
                reg_b = _var_reg(src, "pre_call_while", "bound", target=tgt)
                self.assertIn(reg_s, cs, f"`start` must survive pre-loop clobbering call on {tgt}, got {reg_s}")
                self.assertIn(reg_b, cs, f"`bound` in decreases must survive loop clobbering call on {tgt}, got {reg_b}")
                res = _pack(src, "pre_call_while", target=tgt)
                self.assertEqual(res["verdict"], "shown")

    def test_05_read_only_param_in_maintains_not_forced_callee_saved_while_mutated_param_is(self):
        # `tag_only` is read-only and appears ONLY in `maintains` (Core.lean binds it to entry symbol);
        # it must NOT consume a callee-saved register across clobber_all.
        # Meanwhile `p` is mutated and appears in `maintains`; it MUST stay in a callee-saved reg.
        src = CLOBBER_HELPER_SRC + """\
def count_up(k, lim, acc) { if k >= lim then acc else count_up(k + 1, lim, acc + 1) }

fn param_test(p: u64, lim: u64, tag_only: u64) -> u64
    requires p <= lim, lim <= 10, tag_only == p
    returns count_up(tag_only, lim, 0)
    trace depends on p, lim, tag_only
    stack 64
{
    var acc: u64 := 0
    while p < lim
        maintains tag_only <= p, p <= lim, acc <= p - tag_only, count_up(p, lim, acc) == count_up(tag_only, lim, 0)
        decreases lim - p
    {
        let z := clobber_all(0, 0, 0, 0, 0, 0)
        acc := acc + 1 + z
        p := p + 1
    }
    return acc
}
"""
        # On x86_64, `tag_only` arrives in rdx (caller-saved) and is never read by runtime code;
        # it must NOT be copied into a callee-saved reg.
        reg_ro = _var_reg(src, "param_test", "tag_only", target="x86_64")
        self.assertEqual(reg_ro, "rdx", f"read-only param only in maintains should stay in entry reg rdx, got {reg_ro}")
        reg_mut = _var_reg(src, "param_test", "p", target="x86_64")
        self.assertIn(reg_mut, set(X86_CALLEE_SAVED), f"mutated param `p` must be in callee-saved reg, got {reg_mut}")
        res = _pack(src, "param_test", target="x86_64")
        self.assertEqual(res["verdict"], "shown")

    def test_06_mutated_param_only_in_maintains_survives_call(self):
        # `m` is a parameter that is mutated before the loop (`m := m + 1`) and then referenced
        # ONLY in the `while` `maintains` clause (not in the loop body or return).
        # Because `m` is written, `place` emits its register rather than its entry symbol,
        # so `m` MUST survive `clobber_all` inside the loop!
        src = CLOBBER_HELPER_SRC + """\
def count_down(k, acc) { if k == 0 then acc else count_down(k - 1, acc + 1) }

fn mut_param_only_clause(m: u64, n: u64) -> u64
    requires m <= 10, n <= 10, m == n
    returns count_down(n, 0)
    trace depends on m, n
    stack 64
{
    m := m + 1
    var k := n
    var acc: u64 := 0
    while k > 0
        maintains k <= m, k <= n, acc <= n - k, count_down(k, acc) == count_down(n, 0)
        decreases k
    {
        let z := clobber_all(0, 0, 0, 0, 0, 0)
        acc := acc + 1 + z
        k := k - 1
    }
    return acc
}
"""
        for tgt, cs in (("x86_64", set(X86_CALLEE_SAVED)), ("arm64", set(ARM_CALLEE_SAVED))):
            with self.subTest(target=tgt):
                reg = _var_reg(src, "mut_param_only_clause", "m", target=tgt)
                self.assertTrue(_survives_clobber_all(src, "mut_param_only_clause", reg, tgt), f"mutated param `m` in maintains must survive call on {tgt}, got {reg}")
                res = _pack(src, "mut_param_only_clause", target=tgt)
                self.assertEqual(res["verdict"], "shown")

    def test_07_check_stmt_local_survives_call(self):
        # `inline fn` with `requires` lowers to a `CheckStmt`; a local used ONLY in that
        # `requires` (via `check`) after a clobbering call must survive the call!
        src = CLOBBER_HELPER_SRC + """\
inline fn req_eq(v: u64, expected: u64) -> u64
    requires v == expected
{
    return v
}

fn check_after_call(x: u64) -> u64
    requires x <= 50
    returns x
    trace depends on x
    stack 64
{
    let expected_copy := x
    let z := clobber_all(0, 0, 0, 0, 0, 0)
    let r := req_eq(x + z, expected_copy)
    return r
}
"""
        for tgt, cs in (("x86_64", set(X86_CALLEE_SAVED)), ("arm64", set(ARM_CALLEE_SAVED))):
            with self.subTest(target=tgt):
                reg = _var_reg(src, "check_after_call", "expected_copy", target=tgt)
                self.assertTrue(_survives_clobber_all(src, "check_after_call", reg, tgt), f"`expected_copy` in CheckStmt must survive call on {tgt}, got {reg}")
                res = _pack(src, "check_after_call", target=tgt)
                self.assertEqual(res["verdict"], "shown")

    def test_08_carried_writes_strip_retry_recomputes_call_liveness(self):
        # Six values (a, b, c, d, e, x) are live across the call in the second loop (taking all 6
        # x86_64 callee-saved regs) AND live throughout the first loop. `base` is live in the first
        # loop and ONLY carried into the second loop by `_auto_carried_writes`. When tight-register
        # retry strips the carried `writes`, `_analyze_calls_and_vars` must be recomputed so `base`
        # drops out of `var_crossed_calls` and takes a caller-saved register instead of failing!
        src2 = CLOBBER_HELPER_SRC + """\
def z4(k) { [ 0 for j in 0..4 ] }

fn tight_retry(out: 4 bytes, a: u64, b: u64, c: u64, d: u64, e: u64) -> u64
    requires a <= 10, b <= 10, c <= 10, d <= 10, e <= 10
    returns a + b + c + d + e + a + b
    trace depends on a, b, c, d, e
    stack 64
{
    let x := a + b
    let base := a
    for i in 0..4
        writes out[.. i] = z4(base)
    {
        out[i] := 0
    }
    let z := clobber_all(0, 0, 0, 0, 0, 0)
    var r := a + b + c + d + e + x + z
    join maintains r == a + b + c + d + e + x
    return r
}
"""
        u = ode_unified.parse_unified(src2, "t.ode", c_abi_fn="tight_retry")
        f = next(x for x in u["fns"] if x["name"] == "tight_retry")
        self.assertIn("hl_meta", f["impls"]["x86_64"])
        reg_base = _var_reg(src2, "tight_retry", "base", target="x86_64")
        self.assertNotIn(reg_base, set(X86_CALLEE_SAVED))


if __name__ == "__main__":
    unittest.main()
