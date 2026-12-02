#!/usr/bin/env python3
"""Causal tests for Commit 27:
1. Preserve pure local helper `fn` `returns` & `below` contracts across `place` (`inline fn`, `join`, loops).
2. Do not emit auto-`JoinStmt` for `inline fn` inside non-linear branch guards (`||`, `!= K`, `else` of `== K`).
3. Six targeted live diagnostics:
   (3a) call-site compound `returns` wrapping `def` calls inside arithmetic (`+`, `*`, `%`),
   (3b) translate internal helper symbols (`h0`, `h1`, ...) back to source `fn` names in refusals,
   (3c) pinpoint `returns ... below K` postcondition mismatch at `ret` / tail-call,
   (3d) name the heaviest callee in stack-budget breakdown (`callees N B (via `fn`: N B)`),
   (3e) name the matching `maintains` clause on loop back-edge `need entail` off-by-one,
   (3f) advise a separate helper `fn` for runtime `scalar *` rather than nested ladders.
"""
import os
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "lang"))
sys.path.insert(0, os.path.join(ROOT, "proof-core"))

import ode_audit
import ode_hl
import ode_tool
import ode_unified


def _pack_source(src_text, fn_name, target="arm64", effort="fast"):
    """Run `ode pack` in a temp directory and return `(returncode, combined_output)`."""
    with tempfile.TemporaryDirectory(prefix="c27_") as td:
        src = os.path.join(td, "prog.ode")
        with open(src, "w", encoding="utf-8") as f:
            f.write(src_text)
        out_o = os.path.join(td, "out.o")
        out_p = os.path.join(td, "out.proof")
        env = dict(os.environ)
        env["ODE_PROVE_EFFORT"] = effort
        p = subprocess.run(
            [
                sys.executable, os.path.join(ROOT, "lang", "ode_tool.py"),
                "pack", src, "--target", target, "--fn", fn_name,
                "--out", out_o, "--proof", out_p, "--effort", effort,
            ],
            cwd=ROOT, env=env, capture_output=True, text=True,
        )
        return p.returncode, (p.stdout or "") + (p.stderr or "")


class TestWirthC27(unittest.TestCase):

    def test_1_helper_returns_preserved_across_inline_auto_join(self):
        """A helper `fn` result (`let f := tag_of(w)`) survives an `inline fn` auto-join."""
        src = """
def tag(w) {
    if w == 7 then 1
    else if w == 13 then 2
    else if w == 29 then 3
    else 0
}

def reg(r) {
    if r <= 3 then r
    else if r < 8 then 8
    else if r <= 11 then r - 4
    else 8
}

def pick(w) {
    if 1 <= tag(w) && tag(w) <= 2 then reg(w % 32) else 0
}

inline fn reg_of(r: u64) -> u64
    requires r < 32
    returns reg(r) below 9
{
    return select(r <= 3, r, select(r < 8, 8, select(r <= 11, r -% 4, 8)))
}

fn tag_of(w: u64) -> u64
    requires w < 4294967296
    returns tag(w) below 4
    trace depends on w
{
    if w == 7 { return 1 }
    if w == 13 { return 2 }
    if w == 29 { return 3 }
    return 0
}

fn pick_of(w: u64) -> u64
    requires w < 4294967296
    returns pick(w) below 9
    trace depends on w
    stack 64
{
    let f := tag_of(w)
    var d: u64 := 0
    if 1 <= f && f <= 2 {
        d := reg_of(w & 31)
    }
    join maintains d == pick(w), d <= 8
    return d
}
"""
        rc, out = _pack_source(src, "pick_of", target="arm64")
        self.assertEqual(rc, 0, f"expected pick_of to prove (got rc={rc}):\n{out}")

    def test_2_inline_under_nonlinear_or_guard_preserves_branch_condition(self):
        """An `inline fn` called inside `else if f == 1 || f == 3` must not wipe `f == 1 || f == 3`."""
        src = """
def tag(w) {
    if w == 7 then 1
    else if w == 13 then 2
    else if w == 29 then 3
    else 0
}

def reg(r) {
    if r <= 3 then r
    else if r < 8 then 8
    else if r <= 11 then r - 4
    else 8
}

def check_ok(w) {
    if tag(w) == 2 then 1
    else if tag(w) == 1 || tag(w) == 3 then (if reg(w % 32) < 8 then 1 else 0)
    else 0
}

inline fn reg_of(r: u64) -> u64
    requires r < 32
    returns reg(r) below 9
{
    return select(r <= 3, r, select(r < 8, 8, select(r <= 11, r -% 4, 8)))
}

fn tag_of(w: u64) -> u64
    requires w < 4294967296
    returns tag(w) below 4
    trace depends on w
{
    if w == 7 { return 1 }
    if w == 13 { return 2 }
    if w == 29 { return 3 }
    return 0
}

fn check_ok_fn(w: u64) -> u64
    requires w < 4294967296
    returns check_ok(w) below 2
    trace depends on w
    stack 64
{
    let f := tag_of(w)
    var ok: u64 := 0
    if f == 2 {
        ok := 1
    } else if f == 1 || f == 3 {
        let d := reg_of(w & 31)
        if d < 8 { ok := 1 }
    }
    join maintains ok == check_ok(w), ok <= 1
    return ok
}
"""
        rc, out = _pack_source(src, "check_ok_fn", target="arm64")
        self.assertEqual(rc, 0, f"expected check_ok_fn to prove (got rc={rc}):\n{out}")

    def test_3a_compound_returns_call_site_hint(self):
        """Calling a helper whose `returns` combines def calls inside arithmetic gives a direct hint."""
        src = """
def f1(w) { if w == 7 then 2 else 0 }
def f2(w) { if w == 7 then 3 else 0 }
def comb(w) { f1(w) + 4294967296 * f2(w) }

fn packed_pair(w: u64) -> u64
    requires w < 100
    returns f1(w) + 4294967296 * f2(w)
    trace depends on w
{
    if w == 7 { return 2 + 4294967296 * 3 }
    return 0
}

fn caller_fn(w: u64) -> u64
    requires w < 100
    returns comb(w)
    trace depends on w
    stack 64
{
    let p := packed_pair(w)
    return p
}
"""
        rc, out = _pack_source(src, "caller_fn", target="arm64")
        self.assertNotEqual(rc, 0, "expected compound returns call site to refuse")
        self.assertIn("packed_pair", out)
        self.assertIn("compound `returns`", out)
        self.assertIn("one bare", out)

    def test_3b_internal_helper_symbol_translated_in_disjoint_refusal(self):
        """Refusals naming internal canonical helper symbols (`h0`, `h1`, ...) show the source `fn` name."""
        src = """
def copy_id(a) { [a[i] for i in 0..8] }

fn write_chunk(dst: 8 bytes, src: n bytes, n: number)
    requires n >= 8, n <= 8
    ensures dst = copy_id(src)
    trace depends on n
{
    for i in 0..8 unroll {
        dst[i] := src[i]
    }
}

fn top_copy(dst: 8 bytes, src: n bytes, n: number)
    requires disjoint(dst, src, 1)
    requires n >= 8, n <= 8
    ensures dst = copy_id(src)
    trace depends on n
    stack 64
{
    write_chunk(dst, src, n)
}
"""
        rc, out = _pack_source(src, "top_copy", target="x86_64")
        self.assertNotEqual(rc, 0, "expected missing disjoint on helper to refuse")
        self.assertIn("write_chunk", out, f"expected source fn name `write_chunk`, got:\n{out}")
        self.assertNotRegex(out, r"contract of h\d+\b", f"leaked internal helper symbol:\n{out}")

    def test_3c_returns_below_mismatch_hint(self):
        """Tight `returns ... below K` failing at tail call names the function's `below` clause."""
        src = """
def reg(r) {
    if r <= 3 then r
    else if r < 8 then 8
    else if r <= 11 then r - 4
    else 8
}

def ok(w) { if reg(w % 32) < 8 then 1 else 0 }
def out_reg(w) { if ok(w) == 0 then 0 else reg(w % 32) }

fn reg_of(r: u64) -> u64
    requires r < 32
    returns reg(r) below 9
    trace depends on r
{
    if r <= 3 { return r }
    if r < 8 { return 8 }
    if r <= 11 { return r - 4 }
    return 8
}

fn ok_of(w: u64) -> u64
    requires w < 4294967296
    returns ok(w) below 2
    trace depends on w
{
    if reg_of(w & 31) < 8 { return 1 }
    return 0
}

fn out_reg_of(w: u64) -> u64
    requires w < 4294967296
    returns out_reg(w) below 8
    trace depends on w
    stack 64
{
    let o := ok_of(w)
    if o == 0 { return 0 }
    return reg_of(w & 31)
}
"""
        rc, out = _pack_source(src, "out_reg_of", target="arm64")
        self.assertNotEqual(rc, 0, "expected tight below 8 to fail against reg_of below 9")
        self.assertIn("below 8", out, f"expected hint naming `below 8`, got:\n{out}")
        self.assertIn("below 9", out, f"expected hint naming callee `below 9`, got:\n{out}")

    def test_3d_stack_budget_names_heaviest_callee(self):
        """Stack budget error names the heaviest callee contributing to `callees N B`."""
        src = """
def id_val(x) { x }

fn heavy_leaf(x: u64) -> u64
    returns id_val(x)
    trace depends on x
{
    buf tmp[128]
    tmp.u64(0) := x
    return tmp.u64(0)
}

fn entry_small_stack(x: u64) -> u64
    returns id_val(x)
    trace depends on x
    stack 64
{
    let y := heavy_leaf(x)
    let z := heavy_leaf(y)
    return z
}
"""
        with tempfile.TemporaryDirectory(prefix="c27_stk_") as td:
            p = os.path.join(td, "stk.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src)
            parsed = ode_unified.parse_unified(src, p, c_abi_fn="entry_small_stack")
            imp = parsed["fns_by_name"]["entry_small_stack"]["impls"]["x86_64"]
            err = imp.get("hl_err") or ""
            self.assertIn("heavy_leaf", err, f"expected heaviest callee `heavy_leaf` in stack error:\n{err}")

    def test_3e_loop_backedge_names_matching_maintains_clause(self):
        """Loop back-edge off-by-one `need entail` identifies the matching `maintains` clause."""
        src = """
def count_down(k) {
    if k == 0 then 0 else count_down(k - 1)
}

fn bad_bound(fuel: u64) -> u64
    requires fuel < 100
    returns count_down(fuel)
    trace depends on fuel
    stack 64
{
    var pc: u64 := 0
    var rem: u64 := fuel
    while rem != 0
        maintains pc < 100
        maintains count_down(fuel) == count_down(rem)
        decreases rem
    {
        if pc >= 100 { return 0 }
        pc := pc + 1
        rem := rem - 1
    }
    return 0
}
"""
        rc, out = _pack_source(src, "bad_bound", target="arm64")
        self.assertNotEqual(rc, 0, "expected off-by-one pc < 100 to refuse")
        self.assertIn("matching maintains clause", out, f"expected matching maintains clause note:\n{out}")
        self.assertIn("pc < 100", out, f"expected `pc < 100` in matching maintains clause:\n{out}")

    def test_3f_scalar_mul_advises_helper_fn(self):
        """Runtime `scalar *` error advises a small helper `fn` rather than nested ladders."""
        src = """
def mul_spec(a, b) { a * b }
fn f(a: u64, b: u64) -> u64
    returns mul_spec(a, b)
    trace depends on a, b
{
    return a * b
}
"""
        with tempfile.TemporaryDirectory(prefix="c27_mul_") as td:
            p = os.path.join(td, "m.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src)
            parsed = ode_unified.parse_unified(src, p, c_abi_fn="f")
            err = parsed["fns_by_name"]["f"]["impls"]["x86_64"].get("hl_err") or ""
            self.assertIn("helper `fn", err, f"expected helper `fn` advice in scalar * error:\n{err}")


if __name__ == "__main__":
    unittest.main()
