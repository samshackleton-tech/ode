#!/usr/bin/env python3
"""Causal tests for forwarding byte-list definitions (`isEachDef` + `resolveEachCall`)."""
import os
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
    except ode_audit.PackProofError as exc:
        msg = str(exc)
        if "refused" not in msg and "no proof found" not in msg and "could not" not in msg:
            raise AssertionError(f"{fn_name} ({target}) failed for non-proof reason: {msg}") from exc
        return msg
    raise AssertionError(f"{fn_name} ({target}) unexpectedly proved")


# 1. Explicit-store (`symEnsureFilled`) with 1-hop & 2-hop forwarding wrappers and arg transform.
FILLED_FWD = """
def inner(k) { [(k + i) % 256 for i in 0..4] }
def hop1(a) { inner(a + 1) }
def hop2(x) { hop1(x) }

fn fill_fwd(dst: 4 bytes, x: number)
    requires x >= 0
    requires x < 200
    ensures dst = hop2(x)
    trace depends on
{
    dst[0] := x + 1
    dst[1] := x + 2
    dst[2] := x + 3
    dst[3] := x + 4
}
"""

# 2. Loop prefix `writes` with forwarding wrapper + mixed spelling (`writes hop2`, `ensures inner`).
LOOP_PREFIX_MIXED = """
def inner(k) { [(k + i) % 256 for i in 0..8] }
def hop1(a) { inner(a + 2) }
def hop2(x) { hop1(x) }

fn loop_prefix_mixed(dst: 8 bytes, x: number)
    requires x >= 0
    requires x < 200
    ensures dst = inner(x + 2)
    trace depends on
{
    for i in 0..8
        writes dst[.. i] = hop2(x)
    {
        dst[i] := x + 2 + i
    }
}
"""

# 3. Reverse mixed spelling (`writes inner`, `ensures hop2`) + suffix `writes`.
LOOP_SUFFIX_MIXED = """
def inner(k) { [(k + i) % 256 for i in 0..8] }
def hop1(a) { inner(a) }
def hop2(x) { hop1(x) }

fn loop_suffix_mixed(dst: 8 bytes, x: number)
    requires x >= 0
    requires x < 200
    ensures dst = hop2(x)
    trace depends on
{
    var i: u64 := 8
    while i > 0
        maintains i <= 8
        writes dst[i ..] = inner(x)
        decreases i
    {
        i := i - 1
        dst[i] := x + i
    }
}
"""

# 4. Non-`each` literal-list forwarding wrapper regression (falls through to `symEnsureList`/`slist`).
LITERAL_LIST_FWD = """
def lit_inner(x) { [x % 256, (x + 1) % 256] }
def lit_wrap(x) { lit_inner(x + 3) }

fn fill_lit(dst: 2 bytes, x: number)
    requires x >= 0
    requires x < 200
    ensures dst = lit_wrap(x)
    trace depends on
{
    dst[0] := x + 3
    dst[1] := x + 4
}
"""

# Negatives
WRONG_ELEM = FILLED_FWD.replace("    dst[2] := x + 3\n", "    dst[2] := x + 9\n")

CYCLIC_FWD = """
def cyc_a(x) { cyc_b(x) }
def cyc_b(x) { cyc_a(x) }

fn fill_cyc(dst: 2 bytes, x: number)
    requires x >= 0
    requires x < 200
    ensures dst = cyc_a(x)
    trace depends on
{
    dst[0] := x
    dst[1] := x
}
"""

SCALAR_FWD = """
def scal_inner(x) { x + 1 }
def scal_wrap(x) { scal_inner(x) }

fn fill_scal(dst: 2 bytes, x: number)
    requires x >= 0
    requires x < 200
    ensures dst = scal_wrap(x)
    trace depends on
{
    dst[0] := x + 1
    dst[1] := x + 1
}
"""

BAD_ARITY_HOP1 = """
def inner(k, m) { [(k + m + i) % 256 for i in 0..2] }
def bad_hop(x) { inner(x) }

fn fill_arity(dst: 2 bytes, x: number)
    requires x >= 0
    requires x < 200
    ensures dst = bad_hop(x)
    trace depends on
{
    dst[0] := x
    dst[1] := x + 1
}
"""

DEEP_CHAIN_9 = """
def d0(x) { [(x + i) % 256 for i in 0..2] }
def d1(x) { d0(x) }
def d2(x) { d1(x) }
def d3(x) { d2(x) }
def d4(x) { d3(x) }
def d5(x) { d4(x) }
def d6(x) { d5(x) }
def d7(x) { d6(x) }
def d8(x) { d7(x) }

fn fill_deep(dst: 2 bytes, x: number)
    requires x >= 0
    requires x < 200
    ensures dst = d8(x)
    trace depends on
{
    dst[0] := x
    dst[1] := x + 1
}
"""

MIXED_ARG_MISMATCH = LOOP_PREFIX_MIXED.replace(
    "    ensures dst = inner(x + 2)\n",
    "    ensures dst = inner(x + 3)\n",
)


class TestForwardingEach(unittest.TestCase):
    def test_filled_two_hop_forwarding_both_arches(self):
        for arch in ARCHES:
            with self.subTest(arch=arch):
                res = _pack(FILLED_FWD, "fill_fwd", target=arch)
                self.assertEqual(res["verdict"], "shown")

    def test_loop_prefix_and_suffix_mixed_spelling_both_arches(self):
        for arch in ARCHES:
            for label, src, fn in (
                ("prefix_mixed", LOOP_PREFIX_MIXED, "loop_prefix_mixed"),
                ("suffix_mixed", LOOP_SUFFIX_MIXED, "loop_suffix_mixed"),
            ):
                with self.subTest(arch=arch, case=label):
                    res = _pack(src, fn, target=arch)
                    self.assertEqual(res["verdict"], "shown")

    def test_literal_list_forwarding_regression_both_arches(self):
        for arch in ARCHES:
            with self.subTest(arch=arch):
                res = _pack(LITERAL_LIST_FWD, "fill_lit", target=arch)
                self.assertEqual(res["verdict"], "shown")

    def test_negatives_refused_both_arches(self):
        for arch in ARCHES:
            for label, src, fn in (
                ("wrong_elem", WRONG_ELEM, "fill_fwd"),
                ("cyclic", CYCLIC_FWD, "fill_cyc"),
                ("scalar", SCALAR_FWD, "fill_scal"),
                ("bad_arity_hop1", BAD_ARITY_HOP1, "fill_arity"),
                ("mixed_arg_mismatch", MIXED_ARG_MISMATCH, "loop_prefix_mixed"),
            ):
                with self.subTest(arch=arch, case=label):
                    _pack_refused(src, fn, target=arch)

    def test_deep_chain_9_exceeds_fuel_both_arches(self):
        # d8 -> d7 -> ... -> d0 is 9 calls total (> DEEP = 8); both verifiers
        # cleanly refuse or fall back via slist (which also bounds def depth at DEEP = 8).
        for arch in ARCHES:
            with self.subTest(arch=arch):
                _pack_refused(DEEP_CHAIN_9, "fill_deep", target=arch)


if __name__ == "__main__":
    unittest.main()

