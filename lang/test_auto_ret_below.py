"""Tests for conservative auto-derived `returns ... below N` on private HL helpers."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ODE_TOOL = ROOT / "lang" / "ode_tool.py"
sys.path.insert(0, str(ROOT / "lang"))
import ode_unified  # noqa: E402


def _pack(src_text, entry_fn, target, verifier="odeverify"):
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "prog.ode"
        p.write_text(src_text, encoding="utf-8")
        cmd = [
            sys.executable, str(ODE_TOOL), "pack", str(p),
            "--fn", entry_fn, "--target", target, "--c-abi",
            "--verifier", verifier,
            "--out", str(Path(td) / "a.o"),
            "--proof", str(Path(td) / "a.proof"),
        ]
        return subprocess.run(cmd, capture_output=True, text=True)


PROG_VAL_LEN_AND_MASK = """
def val_len(buf, n, pos) {
    if pos + 3 > n then 0
    else if buf[pos] < 128 then buf[pos]
    else 256 * buf[pos + 1] + buf[pos + 2]
}

def scale32(x, w) { (x * 3 + w) % 4294967296 }

fn get_vlen(buf: n bytes, n: u64) -> u64
    requires n <= 65536
    returns val_len(buf, n, 0)
    trace depends on buf, n
{
    if 3 > n { return 0 }
    let b0 := buf[0]
    if b0 < 128 { return b0 }
    let b1 := buf[1]
    let b2 := buf[2]
    return 256 * b1 + b2
}

fn get_scale(x: u64, w: u64) -> u64
    requires x < 65536, w < 65536
    returns scale32(x, w)
    trace depends on x, w
{
    return (x * 3 + w) & 4294967295
}

fn entry(buf: n bytes, n: u64, x: u64, w: u64) -> u64
    requires n <= 65536, x < 65536, w < 65536
    returns val_len(buf, n, 0) + scale32(x, w) + scale32(w, x)
    trace depends on buf, n, x, w
{
    let v := get_vlen(buf, n)
    let a := get_scale(x, w)
    let b := get_scale(w, x)
    return v + a + b
}
"""

PROG_REG_OF_SELECT = """
def reg_spec(r) {
    if r <= 3 then r
    else if r < 8 then 8
    else if r <= 11 then r - 4
    else 8
}

fn reg_of(r: u64) -> u64
    returns reg_spec(r)
    trace depends on r
{
    return select(r <= 3, r,
        select(r < 8, 8,
            select(r <= 11, r -% 4, 8)))
}

fn pack_regs(a: u64, b: u64) -> u64
    returns 4294967296 * reg_spec(a) + 1099511627776 * reg_spec(b)
    trace depends on a, b
{
    let ra := reg_of(a)
    let rb := reg_of(b)
    return 4294967296 * ra + 1099511627776 * rb
}
"""

PROG_EXPLICIT_BELOW = """
def bit_spec(x) { if x == 0 then 0 else 1 }

fn helper_explicit(x: u64) -> u64
    returns bit_spec(x) below 256
    trace depends on x
{
    if x == 0 { return 0 }
    return 1
}

fn entry(x: u64) -> u64
    returns bit_spec(x)
    trace depends on x
{
    return helper_explicit(x)
}
"""

PROG_CONSERVATIVE_LOOP_AND_MASK = """
def scan_flag(buf, i, n, f) {
    if i >= n then f
    else if buf[i] == 0 then scan_flag(buf, i + 1, n, 0)
    else scan_flag(buf, i + 1, n, 1)
}

fn scan_loop(buf: n bytes, n: u64) -> u64
    requires n <= 64
    returns scan_flag(buf, 0, n, 1)
    trace depends on buf, n
{
    var i: u64 := 0
    var f: u64 := 1
    while i < n
        maintains i <= n
        maintains scan_flag(buf, i, n, f) == scan_flag(buf, 0, n, 1)
        decreases n - i
    {
        if buf[i] == 0 { f := 0 } else { f := 1 }
        i := i + 1
    }
    return f
}

fn entry(buf: n bytes, n: u64) -> u64
    requires n <= 64
    returns scan_flag(buf, 0, n, 1)
    trace depends on buf, n
{
    return scan_loop(buf, n)
}
"""

PROG_NONCONTIG_MASK = """
fn noncontig(x: u64) -> u64
    returns x & 85
    trace depends on x
{
    return x & 85
}

fn entry(x: u64) -> u64
    returns x & 85
    trace depends on x
{
    return noncontig(x)
}
"""


class AutoRetBelowTests(unittest.TestCase):
    def test_01_auto_below_prevents_caller_overflow_both_arches(self):
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                p = _pack(PROG_VAL_LEN_AND_MASK, "entry", arch)
                self.assertEqual(p.returncode, 0, f"{arch} failed:\n{p.stdout}\n{p.stderr}")

    def test_02_select_guard_and_wrapping_sub_reg_of(self):
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                p = _pack(PROG_REG_OF_SELECT, "pack_regs", arch)
                self.assertEqual(p.returncode, 0, f"{arch} failed:\n{p.stdout}\n{p.stderr}")

    def test_03_never_overrides_explicit_below_or_entry(self):
        u = ode_unified.parse_unified(PROG_EXPLICIT_BELOW, "explicit.ode", c_abi_fn="entry")
        by_name = {f["name"]: f["clauses_text"] for f in u["fns"]}
        self.assertRegex(by_name["helper_explicit"], r"\bbelow 256\b")
        self.assertNotRegex(by_name["helper_explicit"], r"\bbelow 2\b")
        self.assertNotIn("below", by_name["entry"])

    def test_04_conservative_on_loop_mutated_var_and_noncontiguous_mask(self):
        # Loop-mutated `var f` without `maintains f <= 1` must NOT get an unprovable auto `below 2`.
        for arch in ("x86_64", "arm64"):
            with self.subTest(case="loop_var", arch=arch):
                p = _pack(PROG_CONSERVATIVE_LOOP_AND_MASK, "entry", arch)
                self.assertEqual(p.returncode, 0, f"loop_var {arch} failed:\n{p.stdout}\n{p.stderr}")
        # Non-contiguous bitmask `0x55 = 85` must NOT get an unprovable auto `below 86`.
        u = ode_unified.parse_unified(PROG_NONCONTIG_MASK, "mask.ode", c_abi_fn="entry")
        by_name = {f["name"]: f["clauses_text"] for f in u["fns"]}
        self.assertNotIn("below", by_name["noncontig"])

    def test_05_op_bounds_and_join_reset(self):
        # Exercises `requires`, `u8`/`u32` params, `>>`, `/`, `%`, `-`, `<<`, `|`,
        # early-exit guard, non-loop `mut_ub`, callee propagation, and `join` reset.
        src = """
def id(x) { x }

fn h_ops(a: u8, b: u32, c: u64) -> u64
    requires c <= 100
    returns id(a)
    trace depends on a, b, c
{
    let m1 := c % 16
    let m2 := b >> 24
    let m3 := c / 4
    let m4 := (m1 << 2) | m2
    let m5 := m4 - m3
    var flag: u64 := 0
    if c > 50 {
        return m5
    }
    if c == 10 {
        flag := 1
    }
    return flag + c
}

fn h_calls_h(a: u8, b: u32, c: u64) -> u64
    requires c <= 100
    returns id(a)
    trace depends on a, b, c
{
    return h_ops(a, b, c) + 1
}

fn h_join(x: u64) -> u64
    returns id(x)
    trace depends on x
{
    var y: u64 := 1
    if x == 0 { y := 2 }
    join maintains y <= 2
    return y
}

fn h_early(x: u64) -> u64
    returns id(x)
    trace depends on x
{
    if x > 50 { return 0 }
    return x
}

fn h_sub8(r: u64) -> u64
    returns id(r)
    trace depends on r
{
    return select(r < 8, 8, select(r <= 11, r -% 8, 8))
}

fn entry(a: u8, b: u32, c: u64) -> u64
    requires c <= 100
    returns id(a)
    trace depends on a, b, c
{
    let r1 := h_calls_h(a, b, c)
    let r2 := h_join(c)
    let r3 := h_early(c)
    let r4 := h_sub8(c)
    return r1 + r2 + r3 + r4
}
"""
        u = ode_unified.parse_unified(src, "ops.ode", c_abi_fn="entry")
        by_name = {f["name"]: f["clauses_text"] for f in u["fns"]}
        # `h_ops`: m4 <= 255 (orBound), m5 <= 255, flag + c <= 1 + 50 = 51 -> below 256
        self.assertRegex(by_name["h_ops"], r"\bbelow 256\b")
        # `h_calls_h`: h_ops (< 256 -> <= 255) + 1 <= 256 -> below 257
        self.assertRegex(by_name["h_calls_h"], r"\bbelow 257\b")
        # `h_join`: after `join`, unstated local `y` is reset -> no auto `below`
        self.assertNotIn("below", by_name["h_join"])
        # `h_early`: early-exit `if x > 50 { return 0 }` proves `x <= 50` -> below 51
        self.assertRegex(by_name["h_early"], r"\bbelow 51\b")
        # `h_sub8`: negated `r < 8` gives `r >= 8`, proving `r -% 8 <= 3` -> below 9
        self.assertRegex(by_name["h_sub8"], r"\bbelow 9\b")
        # Entry function is never touched
        self.assertNotIn("below", by_name["entry"])


if __name__ == "__main__":
    unittest.main()
