#!/usr/bin/env pypy3
"""Causal regression tests for 3 toolchain bugs found while building Stage 6:
  1. `proof-core/prove.py`: `need spec` fast-stepper solving Goal 1 (`r >= 0`) of a
     wrapping `+%`/`-%` instruction without tracking `last_entail_pc`, preventing
     `solve()` from unwinding to `t wrap` on Goal 2 (`r <= 2^64 - 1`).
  2. `lang/hl_alloc.py`: `allocate_vars` setting `has_calls = True` only when a
     callee argument register was *newly* added to `callee_saved`, omitting the
     call stack slot (x86-64) and `x30` save (arm64) when a caller already held
     callee-saved locals and lowered `return wide_callee(...)` to a non-tail call.
  3. `lang/refute_conc.py`: `refute_function` blindly indexing C-ABI `arg_regs[idx]`,
     raising `IndexError` on private Ode helpers with >6 (x86-64) or >8 (arm64)
     parameters instead of reading `contract["calling"]` or skipping cleanly.
"""
import os
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
for _d in (str(HERE), str(ROOT / "proof-core"), str(ROOT / "core"),
           str(ROOT / "kcheck"), str(ROOT / "advice")):
    if _d not in sys.path:
        sys.path.insert(0, _d)

import estimate
import ode_audit
import ode_tool
import ode_unified
import prove
import refute_conc

HAVE_LEAN = os.path.isfile(prove.EXE)
HAVE_VERIFY2 = os.path.isfile(str(ROOT / "proof-core" / "verify2-rs" / "target" / "release" / "ode-verify2"))
STD_STORES = (str(ROOT / "std"),)


def _pack(src, fn_name, target, verifier=None):
    v = verifier or ("both" if HAVE_VERIFY2 else "odeverify")
    with tempfile.TemporaryDirectory(prefix="ode_cw_") as td:
        d = Path(td)
        sp = d / "t.ode"
        sp.write_text(src, encoding="utf-8")
        return ode_audit.pack_verified(
            str(sp), None, str(d / "o.o"), str(d / "o.proof"),
            fn_name=fn_name, target=target, c_abi=True,
            stores=STD_STORES, verifier=v,
        )


class TestHLCallsAndWrap(unittest.TestCase):
    @unittest.skipUnless(HAVE_LEAN, "requires built proof-core odeverify")
    def test_01_wrap_add_inside_spec_stepper_both_arches(self):
        """A wrapping `+%` reached inside `prove.py`'s `need spec` fast-stepper must
        break out before Goal 1 so `solve()` unwinds to `t wrap` on both arches."""
        src = """\
def cmp_gomory(p, n, d, k) {
    if k != 0 then
        if p == n then 1 else 0
    else if p < n then 0
    else if p >= n + d then 0
    else 1
}

def outer_gomory(p, n, o, o_sg, d, k) {
    if o_sg == 0 then cmp_gomory(p, n + o, d, k)
    else cmp_gomory(p + o, n, d, k)
}

fn check_gomory_wrap(
    p_lo: number, p_hi: number,
    n_lo: number, n_hi: number,
    o_lo: number, o_hi: number,
    o_sg: number, d: number, k: number
) -> u64
    requires p_hi < 4294967296, n_hi < 4294967296, o_hi < 2147483648
    requires o_sg <= 1, 1 <= d, d < 9223372036854775808, k < 32
    returns outer_gomory(
        p_lo + 18446744073709551616 * p_hi,
        n_lo + 18446744073709551616 * n_hi,
        o_lo + 18446744073709551616 * o_hi,
        o_sg, d, k) below 2
    trace depends on p_lo, p_hi, n_lo, n_hi, o_lo, o_hi, o_sg, d, k
{
    var fp_lo: u64 := p_lo
    var fp_hi: u64 := p_hi
    var fn_lo: u64 := n_lo
    var fn_hi: u64 := n_hi
    if o_sg == 0 {
        let s1: u64 := fn_lo +% o_lo
        if s1 < fn_lo { fn_hi := fn_hi + 1 }
        fn_lo := s1
        fn_hi := fn_hi + o_hi
    } else {
        let s2: u64 := fp_lo +% o_lo
        if s2 < fp_lo { fp_hi := fp_hi + 1 }
        fp_lo := s2
        fp_hi := fp_hi + o_hi
    }
    if k != 0 {
        if fp_hi < fn_hi { return 0 }
        if fp_hi > fn_hi { return 0 }
        if fp_lo < fn_lo { return 0 }
        if fp_lo > fn_lo { return 0 }
        return 1
    }
    if fp_hi < fn_hi { return 0 }
    if fp_hi == fn_hi {
        if fp_lo < fn_lo { return 0 }
    }
    let nd_lo: u64 := fn_lo +% d
    var nd_hi: u64 := fn_hi
    if nd_lo < fn_lo {
        nd_hi := fn_hi + 1
    }
    if fp_hi > nd_hi { return 0 }
    if fp_hi == nd_hi {
        if fp_lo >= nd_lo { return 0 }
    }
    return 1
}

fn entry_wrap(p_lo: number, n_lo: number, o_lo: number, o_sg: number, d: number, k: number) -> u64
    requires o_sg <= 1, 1 <= d, d < 9223372036854775808, k < 32
    returns outer_gomory(p_lo, n_lo, o_lo, o_sg, d, k) below 2
    trace depends on p_lo, n_lo, o_lo, o_sg, d, k
    stack 256
{
    return check_gomory_wrap(p_lo, 0, n_lo, 0, o_lo, 0, o_sg, d, k)
}
"""
        for arch in ("x86_64", "arm64"):
            res = _pack(src, "entry_wrap", arch)
            self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")

        # Negative control: dropping the carry (`nd_hi := fn_hi + 1`) must be refused
        bad = src.replace("nd_hi := fn_hi + 1", "nd_hi := fn_hi")
        with self.assertRaises(ode_audit.PackProofError):
            _pack(bad, "entry_wrap", "arm64", verifier="odeverify")

    @unittest.skipUnless(HAVE_LEAN, "requires built proof-core odeverify")
    def test_02_wide_callee_tail_call_auto_stack_both_arches(self):
        """A private helper holding callee-saved locals that returns a call to a 9-param
        private callee (omitting `stack`) must reserve the call slot (x86-64) and save
        `x30` (arm64) because the return lowers to a non-tail `call`/`bl`."""
        src = """\
def u32_le(buf, o) {
    buf[o] + 256 * buf[o + 1] + 65536 * buf[o + 2] + 16777216 * buf[o + 3]
}

def wide9_spec(a_lo, a_hi, wa, rows, stp, cur, meta) {
    (a_lo + a_hi + wa + rows[0] + stp[0] + cur + meta) % 4294967296
}

def mid_spec(rows, stp, cur, k) {
    if u32_le(stp, 0) >= cur then 0
    else if u32_le(stp, 8) < 1 then 0
    else if u32_le(rows, u32_le(stp, 0) * 64 + k * 16 + 8) >= 1000
         || u32_le(rows, u32_le(stp, 0) * 64 + k * 16 + 12) > 1 then 0
    else wide9_spec(
        u32_le(rows, u32_le(stp, 0) * 64 + k * 16),
        u32_le(rows, u32_le(stp, 0) * 64 + k * 16 + 8),
        u32_le(stp, 8), rows, stp, cur,
        k * 2 + u32_le(rows, u32_le(stp, 0) * 64 + k * 16 + 12))
}

fn wide9_leaf(
    a_lo: number, a_hi: number, wa: number,
    rows: n bytes, n: number,
    stp: sn bytes, sn: number,
    cur: number, meta: number
) -> u64
    requires n <= 65536, sn == 32, cur * 64 + 64 <= n, meta < 64
    requires a_lo < 4294967296, a_hi < 1000, wa < 4294967296
    returns wide9_spec(a_lo, a_hi, wa, rows, stp, cur, meta)
    trace depends on a_lo, a_hi, wa, rows, n, stp, sn, cur, meta
{
    return (a_lo + a_hi + wa + rows[0] + stp[0] + cur + meta) & 4294967295
}

fn mid_caller(
    rows: n bytes, n: number,
    stp: sn bytes, sn: number,
    cur: number, k: number
) -> u64
    requires n <= 65536, sn == 32, cur * 64 + 64 <= n, k < 4
    returns mid_spec(rows, stp, cur, k)
    trace depends on rows, n, stp, sn, cur, k
{
    let a_idx: u64 := stp.u32(0)
    if a_idx >= cur { return 0 }
    let wa: u64 := stp.u32(8)
    if wa < 1 { return 0 }
    let ab: u64 := (a_idx << 6) + (k << 4)
    let a_lo: u64 := rows.u32(ab)
    let a_hi: u64 := rows.u32(ab + 8)
    let a_sg: u64 := rows.u32(ab + 12)
    if a_hi >= 1000 { return 0 }
    if a_sg > 1 { return 0 }
    let meta1: u64 := (k << 1) + a_sg
    return wide9_leaf(a_lo, a_hi, wa, rows, n, stp, sn, cur, meta1)
}

fn entry_wide(
    rows: n bytes, n: number,
    stp: sn bytes, sn: number,
    cur: number, k: number
) -> u64
    requires n <= 65536, sn == 32, cur * 64 + 64 <= n, k < 4
    returns mid_spec(rows, stp, cur, k)
    trace depends on rows, n, stp, sn, cur, k
    stack 256
{
    return mid_caller(rows, n, stp, sn, cur, k)
}
"""
        for arch in ("x86_64", "arm64"):
            res = _pack(src, "entry_wide", arch)
            self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")

        # Negative control: off-by-1 in `wide9_leaf` must be refused
        bad = src.replace("+ meta) & 4294967295", "+ meta + 1) & 4294967295")
        with self.assertRaises(ode_audit.PackProofError):
            _pack(bad, "entry_wide", "x86_64", verifier="odeverify")

    def test_03_refute_conc_wide_calling_no_index_error(self):
        """`refute_conc.refute_function` must use `contract['calling']` for >6/8-param
        private helpers (finding concrete counterexamples without `IndexError`) and skip
        cleanly if a contract without a calling block exceeds C-ABI arg registers."""
        src_buggy = """\
def sum9(a0, a1, a2, a3, a4, a5, a6, a7, a8) {
    a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8
}

fn wide9_buggy(
    a0: u8, a1: u8, a2: u8, a3: u8, a4: u8, a5: u8, a6: u8, a7: u8, a8: u8
) -> u64
    returns sum9(a0, a1, a2, a3, a4, a5, a6, a7, a8)
    trace depends on a0, a1, a2, a3, a4, a5, a6, a7, a8
{
    return a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + 1
}

fn entry_buggy(x: u8) -> u64
    returns sum9(x, 1, 2, 3, 4, 5, 6, 7, 8)
    trace depends on x
    stack 256
{
    return wide9_buggy(x, 1, 2, 3, 4, 5, 6, 7, 8)
}
"""
        for arch in ("x86_64", "arm64"):
            with tempfile.TemporaryDirectory(prefix="ode_rc9_") as td:
                sp = Path(td) / "b.ode"
                sp.write_text(src_buggy, encoding="utf-8")
                parsed = ode_unified.parse_unified(src_buggy, str(sp), c_abi_fn="entry_buggy")
                _, compiled = ode_tool.compile_source(str(sp), target=arch, parsed=parsed)
                spec_txt, _ = ode_unified.extract_spec(
                    parsed, target_key=arch, include_calling=True, src=str(sp)
                )
                progs = {}
                sym9 = None
                for idx, rec in enumerate(compiled):
                    op = Path(td) / f"f{idx}.o"
                    op.write_bytes(rec["elf"])
                    _, dec = estimate.decode_object(str(op), rec["symbol"], arch)
                    progs[rec["symbol"]] = dec
                    if rec["symbol"] == "wide9_buggy":
                        sym9 = rec["symbol"]
                self.assertIsNotNone(sym9)

                ref = refute_conc.refute_function(progs, sym9, spec_txt, arch, cases=8)
                self.assertEqual(ref["status"], "FALSE", f"{arch}: {ref}")

                # Contract without a calling block exceeding C-ABI arg regs must skip cleanly
                import re
                spec_no_cc = re.sub(r"calling\s*\{[^}]*\}", "", spec_txt)
                ref_skip = refute_conc.refute_function(progs, sym9, spec_no_cc, arch, cases=4)
                self.assertEqual(ref_skip["status"], "skipped", f"{arch}: {ref_skip}")


if __name__ == "__main__":
    unittest.main()
