#!/usr/bin/env python3
"""Causal dual-ISA tests for M2=0 prover fixes (`need compare` return split & `opened == 0` `t same`)."""
import os
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
for d in ("lang", "proof-core", "core", "arm64", "kcheck"):
    p = str(ROOT / d)
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit

VERIFY2_BIN = ROOT / "proof-core" / "verify2-rs" / "target" / "release" / "ode-verify2"


def _vmode():
    return "both" if VERIFY2_BIN.exists() else "odeverify"


class TestProverM2ZeroFixes(unittest.TestCase):
    def test_01_need_compare_return_split_branchless_select_both_isas(self):
        """Branchless `select(f == 3, 4, f)` proves against chained `if f == 0 ...` equality
        dispatch via proof-only `t split` (M2 = 0) on both x86-64 and AArch64, including when
        `f` is kept out of the trace (zero machine branches)."""
        src = """\
spec fn did_size(f: nat) -> nat {
    if f == 0 {
        0
    } else if f == 1 {
        1
    } else if f == 2 {
        2
    } else {
        4
    }
}

extern "C" fn dictionary_size(f: u64<0..4>) -> u64
    ensures result == did_size(f)
    stack(0)
{
    return select(f == 3, 4, f)
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_cmp_split_") as td:
            sp = os.path.join(td, "did_size.ode")
            with open(sp, "w", encoding="utf-8") as f:
                f.write(src)
            for arch in ("x86_64", "arm64"):
                op = os.path.join(td, f"did_size_{arch}.o")
                res = ode_audit.pack_verified(
                    sp, op, fn_name="dictionary_size", target=arch,
                    c_abi=True, verifier=_vmode(),
                )
                self.assertEqual(res["verdict"], "shown", (arch, res))

    def test_02_need_compare_upper_bounded_flag_both_isas(self):
        """Upper-bounded `c == 1` (`c: u64<0..2>`, kept out of trace) settles via single
        half-bounded `t split` (`d_le0`) on both x86-64 and AArch64."""
        src = """\
spec fn pick_one(c: nat, a: nat, b: nat) -> nat {
    if c == 1 { a } else { b }
}

extern "C" fn pick(c: u64<0..2>, a: u64, b: u64) -> u64
    ensures result == pick_one(c, a, b)
    stack(0)
{
    return select(c == 1, a, b)
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_cmp_flag_") as td:
            sp = os.path.join(td, "pick.ode")
            with open(sp, "w", encoding="utf-8") as f:
                f.write(src)
            for arch in ("x86_64", "arm64"):
                op = os.path.join(td, f"pick_{arch}.o")
                res = ode_audit.pack_verified(
                    sp, op, fn_name="pick", target=arch,
                    c_abi=True, verifier=_vmode(),
                )
                self.assertEqual(res["verdict"], "shown", (arch, res))

    def test_03_multi_field_struct_opened0_same_pairs_both_isas(self):
        """Multi-field struct `ensures` whose first field (`o.w0`) leaves a `same_pairs` match
        for a recursive spec call still runs deterministic `opened == 0` wrapper collapse for
        subsequent fields (`o.w1`, `o.w2`, `o.w3`) instead of unrolling recursion."""
        src = """\
struct Quad {
    w0: u64,
    w1: u64,
    w2: u64,
    w3: u64,
}

spec fn rec_mix(x: nat, c: nat, steps: nat, w: nat) -> nat
    decreases steps
{
    if steps == 0 {
        (x + c + w) % 18446744073709551616
    } else {
        rec_mix((x + c + 1) % 18446744073709551616, c, steps - 1, w)
    }
}

spec fn wrap_call(x: nat, c: &Quad, steps: nat, w: nat) -> nat {
    rec_mix(x, c.w0, steps, w)
}

spec fn fixed_mix(x: nat, w: nat) -> nat {
    rec_mix(x, 121665, 17, w)
}

fn set_quad(o: &out Quad, a: u64, b: u64, c: u64, d: u64)
    ensures o.w0 == a, o.w1 == b, o.w2 == c, o.w3 == d
    stack(0)
{
    o.w0 := a
    o.w1 := b
    o.w2 := c
    o.w3 := d
}

fn step_helper(x: u64, c: &Quad, steps: trace u64<0..18>, w: trace u64<0..4>) -> u64
    ensures result == wrap_call(x, c, steps, w)
    stack(0)
{
    let cv = c.w0
    var acc: u64 := x
    for i in 0..steps
        invariant rec_mix(x, cv, steps, w) == rec_mix(acc, cv, steps - i, w)
    {
        acc := acc +% cv +% 1
    }
    return acc +% cv +% w
}

extern "C" fn small_quad(o: &out Quad, x: u64)
    ensures o.w0 == fixed_mix(x, 0),
            o.w1 == fixed_mix(x, 1),
            o.w2 == fixed_mix(x, 2),
            o.w3 == fixed_mix(x, 3)
    stack(128)
{
    frame var c: Quad
    set_quad(&out c, 121665, 0, 0, 0)
    let t0 = step_helper(x, &c, 17, 0)
    o.w0 := t0
    let t1 = step_helper(x, &c, 17, 1)
    o.w1 := t1
    let t2 = step_helper(x, &c, 17, 2)
    o.w2 := t2
    let t3 = step_helper(x, &c, 17, 3)
    o.w3 := t3
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_same_quad_") as td:
            sp = os.path.join(td, "small_quad.ode")
            with open(sp, "w", encoding="utf-8") as f:
                f.write(src)
            for arch in ("x86_64", "arm64"):
                op = os.path.join(td, f"small_quad_{arch}.o")
                res = ode_audit.pack_verified(
                    sp, op, fn_name="small_quad", target=arch,
                    c_abi=True, verifier=_vmode(),
                )
                self.assertEqual(res["verdict"], "shown", (arch, res))


if __name__ == "__main__":
    unittest.main()
