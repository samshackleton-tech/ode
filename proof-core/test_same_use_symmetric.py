#!/usr/bin/env python3
"""Causal tests for symmetric `sameUse` (`bestSamePair`) and state-safe multi-`held` search."""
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
    except (ode_audit.PackProofError, SystemExit, RuntimeError) as exc:
        msg = str(exc)
        if "refused" not in msg and "no proof found" not in msg and "no proof of" not in msg and "disagrees" not in msg:
            raise AssertionError(f"{fn_name} ({target}) failed for non-proof reason: {msg}") from exc
        return msg
    raise AssertionError(f"{fn_name} ({target}) unexpectedly proved")


# Positive 1: Symmetric `sameUse` + newest-first `held` across nested counting loops
# (direct minimal distillation of `make_ranks` from `zstd_huffman_literals`).
# Outer loop steps `i` by 2 (`2, 4`) with `w := i >> 1`, so `rank_of(src, (i + 2) / 2)`
# unfolds to `cnt_w(src, (i + 2) / 2 - 1, 0, 0)` — syntactically distinct from the inner loop's
# held `cnt_w(src, w, 4, acc) == acc` (linked via `SFact.same` to `cnt_w(src, w, 0, 0)`).
# Only symmetric `bestSamePair` across `reach(c')` can match `(i + 2) / 2 - 1 == w` and `0 == 0`!
NESTED_RANKS_POS = """
def cnt_w(src, w, s, acc) {
    if s >= 4 then acc
    else cnt_w(src, w, s + 1, acc + (if src[s] == w then 1 else 0))
}

def rank_of(src, k) {
    if k <= 1 then 0
    else rank_of(src, k - 1) + cnt_w(src, k - 1, 0, 0)
}

fn fill_ranks(src: 4 bytes) -> u64
    returns rank_of(src, 3)
    trace depends on
{
    var r: u64 := 0
    var i: u64 := 2
    while i < 6
        maintains i >= 2
        maintains i <= 6
        maintains i % 2 == 0
        maintains r == rank_of(src, i / 2)
        maintains r <= 4 * (i / 2)
        decreases 6 - i
    {
        let w: u64 := i >> 1
        var acc: u64 := 0
        for s in 0..4
            maintains acc <= s
            maintains cnt_w(src, w, s, acc) == cnt_w(src, w, 0, 0)
        {
            let b := src[s]
            let hit := select(b == w, 1, 0)
            acc := acc + hit
        }
        r := r + acc
        i := i + 2
    }
    return r
}
"""

# Negative 1: Wrong `w` argument in inner loop (`src[s] == w + 1` instead of `w`).
NESTED_RANKS_BAD_W = NESTED_RANKS_POS.replace(
    "let hit := select(b == w, 1, 0)",
    "let hit := select(b == w + 1, 1, 0)",
)

# Negative 2: Inner loop only scans 3 elements (`0..3`), missing byte 3.
NESTED_RANKS_SHORT = NESTED_RANKS_POS.replace(
    "for s in 0..4",
    "for s in 0..3",
)

# Positive 2: Multi-`held` where two distinct calls to `step_fn` are held in scope
# (old `v0` from loop entry and updated `v1` after body), and the back-edge requires
# trying the second held match (`v1`).
MULTI_HELD_POS = """
def acc_k(src, k, j, total) {
    if j >= 4 then total
    else acc_k(src, k, j + 1, total + (if src[j] == k then 1 else 0))
}

def prefix_acc(src, n) {
    if n <= 0 then 0
    else prefix_acc(src, n - 1) + acc_k(src, n - 1, 0, 0)
}

fn sum_two_weights(src: 4 bytes) -> u64
    returns prefix_acc(src, 3)
    trace depends on
{
    var total: u64 := 0
    for k in 0..3
        maintains total == prefix_acc(src, k)
        maintains total <= 4 * k
    {
        var c: u64 := 0
        for j in 0..4
            maintains c <= j
            maintains acc_k(src, k, j, c) == acc_k(src, k, 0, 0)
        {
            let v := src[j]
            let inc := select(v == k, 1, 0)
            c := c + inc
        }
        total := total + c
    }
    return total
}
"""

MULTI_HELD_BAD = MULTI_HELD_POS.replace("total := total + c", "total := total + c + 1")


class TestSameUseSymmetric(unittest.TestCase):
    def test_nested_ranks_positive_both_arches(self):
        for arch in ARCHES:
            with self.subTest(arch=arch):
                res = _pack(NESTED_RANKS_POS, "fill_ranks", target=arch)
                self.assertEqual(res["verdict"], "shown")

    def test_multi_held_positive_both_arches(self):
        for arch in ARCHES:
            with self.subTest(arch=arch):
                res = _pack(MULTI_HELD_POS, "sum_two_weights", target=arch)
                self.assertEqual(res["verdict"], "shown")

    def test_negatives_refused_both_arches(self):
        for arch in ARCHES:
            for label, src, fn in (
                ("bad_w", NESTED_RANKS_BAD_W, "fill_ranks"),
                ("short_inner", NESTED_RANKS_SHORT, "fill_ranks"),
                ("bad_total", MULTI_HELD_BAD, "sum_two_weights"),
            ):
                with self.subTest(arch=arch, case=label):
                    _pack_refused(src, fn, target=arch)


if __name__ == "__main__":
    unittest.main()
