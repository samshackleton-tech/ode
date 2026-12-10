#!/usr/bin/env python3
"""Causal tests for facts-aware `wroteAtWith` in `written` and `filled`."""
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for p in (os.path.join(ROOT, "lang"), HERE, os.path.join(ROOT, "core"), os.path.join(ROOT, "arm64")):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit

ARCHES = ("x86_64", "arm64")
VERIFY2_BIN = os.path.join(HERE, "verify2-rs", "target", "release", "ode-verify2")
VERIFIER = "both" if os.path.exists(VERIFY2_BIN) else "odeverify"


def _pack(src, fn_name, target="x86_64"):
    with tempfile.TemporaryDirectory() as td:
        src_p = os.path.join(td, "t.ode")
        with open(src_p, "w", encoding="utf-8") as f:
            f.write(src)
        res = ode_audit.pack_verified(
            src_p,
            out_obj=os.path.join(td, "t.o"),
            out_proof=os.path.join(td, "t.proof"),
            fn_name=fn_name,
            target=target,
            c_abi=True,
            verifier=VERIFIER,
        )
        if res.get("verdict") != "shown":
            raise RuntimeError(f"verdict={res.get('verdict')} verifiers={res.get('verifiers')}")
        if VERIFIER == "both":
            for v in ("odeverify", "verify2"):
                if not res.get("verifiers", {}).get(v, {}).get("ok"):
                    raise RuntimeError(f"{v} failed: {res.get('verifiers')}")
        return res


def _pack_refused(src, fn_name, target="x86_64"):
    try:
        _pack(src, fn_name, target=target)
    except (RuntimeError, SystemExit, ValueError) as exc:
        return str(exc)
    raise AssertionError(f"{fn_name} ({target}) unexpectedly proved")


# Positive 1 (`filled`): first `for` exits with symbolic `rg.lo == 12`, followed by
# constant stores `dst[12..17)`, then a second `for` checking `writes dst[.. 16 + w]`.
BRIDGE_POS = """
def pat(i) { if i % 16 < 12 then (i % 16) else 0 }
def tbl() { [pat(i) for i in 0..32] }

fn fill_planes(dst: 32 bytes)
    ensures dst = tbl()
    trace depends on
{
    unroll plane in 0..2 {
        dst[plane * 16] := 0
        for w in 1..12
            writes dst[.. plane * 16 + w] = tbl()
        {
            dst[plane * 16 + w] := w
        }
        dst[plane * 16 + 12] := 0
        dst[plane * 16 + 13] := 0
        dst[plane * 16 + 14] := 0
        dst[plane * 16 + 15] := 0
    }
}
"""

# Negative 1: omit `dst[plane * 16 + 14]` so byte 14 is missing across the bridge.
BRIDGE_MISSING = BRIDGE_POS.replace("        dst[plane * 16 + 14] := 0\n", "")

# Negative 2: wrong byte value at `dst[plane * 16 + 14]`.
BRIDGE_WRONG = BRIDGE_POS.replace("        dst[plane * 16 + 14] := 0\n", "        dst[plane * 16 + 14] := 7\n")

# Negative 3: store byte 12 to a second output run `other` instead of `dst`.
BRIDGE_OTHER_RUN = """
def pat(i) { if i % 16 < 12 then (i % 16) else 0 }
def tbl() { [pat(i) for i in 0..32] }

fn fill_other(dst: 32 bytes, other: 32 bytes)
    requires disjoint(dst, other, 1)
    ensures dst = tbl()
    trace depends on
{
    unroll plane in 0..2 {
        dst[plane * 16] := 0
        for w in 1..12
            writes dst[.. plane * 16 + w] = tbl()
        {
            dst[plane * 16 + w] := w
        }
        other[plane * 16 + 12] := 0
        dst[plane * 16 + 13] := 0
        dst[plane * 16 + 14] := 0
        dst[plane * 16 + 15] := 0
    }
}
"""

# Positive 2 (`written`): explicit list `ensures` matching a symbolic store offset proved == 0.
WRITTEN_POS = """
fn pair_at(dst: 2 bytes, k: number)
    requires k == 0
    ensures dst = [7, 8]
    trace depends on k
{
    dst[k] := 7
    dst[k + 1] := 8
}
"""

# Negative 4: symbolic offset `k <= 1` is NOT proved equal to 0.
WRITTEN_UNPROVED = """
fn pair_bad(dst: 2 bytes, k: number)
    requires k == 0 || k == 1
    ensures dst = [7, 8]
    trace depends on k
{
    if k == 0 {
        dst[0] := 7
        dst[1] := 8
    } else {
        dst[k] := 7
        dst[0] := 8
    }
}
"""


class TestWroteAtFacts(unittest.TestCase):
    def test_filled_symbolic_bridge_positive_both_arches(self):
        for arch in ARCHES:
            with self.subTest(arch=arch):
                res = _pack(BRIDGE_POS, "fill_planes", target=arch)
                self.assertEqual(res["verdict"], "shown")

    def test_written_symbolic_offset_positive_both_arches(self):
        for arch in ARCHES:
            with self.subTest(arch=arch):
                res = _pack(WRITTEN_POS, "pair_at", target=arch)
                self.assertEqual(res["verdict"], "shown")

    def test_filled_bridge_negatives_refused_both_arches(self):
        for arch in ARCHES:
            for label, src, fn in (
                ("missing_byte", BRIDGE_MISSING, "fill_planes"),
                ("wrong_value", BRIDGE_WRONG, "fill_planes"),
                ("other_run", BRIDGE_OTHER_RUN, "fill_other"),
                ("unproved_offset", WRITTEN_UNPROVED, "pair_bad"),
            ):
                with self.subTest(arch=arch, case=label):
                    msg = _pack_refused(src, fn, target=arch)
                    self.assertTrue(msg, f"expected refusal message for {label}/{arch}")


if __name__ == "__main__":
    unittest.main()
