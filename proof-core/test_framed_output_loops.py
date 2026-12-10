#!/usr/bin/env python3
"""Causal tests for flag-free framed output preservation across loops & joins without `writes`."""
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
ODEVERIFY_BIN = os.path.join(HERE, ".lake", "build", "bin", "odeverify")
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


class TestFramedOutputLoops(unittest.TestCase):
    def test_01_read_only_inner_loop_preserves_outer_range(self):
        src = """
def acc_double(src, i, k, acc) {
  if k == 2 then acc else acc_double(src, i, k + 1, (acc + src[i]) % 256)
}

def dbl_bytes(src) { [acc_double(src, i, 0, 0) for i in 0..8] }

fn dbl_copy(dst: 8 bytes, src: 8 bytes)
  requires disjoint(dst, src, 1)
  ensures dst = dbl_bytes(src)
  trace depends on src
{
  for i in 0..8
    writes dst[.. i] = dbl_bytes(src)
  {
    let b: u64 := src[i]
    var acc: u64 := 0
    for k in 0..2
      maintains i < 8, b == src[i], b <= 255, acc <= 255
      maintains acc_double(src, i, k, acc) == acc_double(src, i, 0, 0)
    {
      acc := (acc + b) & 255
    }
    dst[i] := acc
  }
}
"""
        for arch in ARCHES:
            with self.subTest(arch=arch):
                _pack(src, "dbl_copy", target=arch)

    def test_02_read_only_loop_preserves_explicit_wrote_byte(self):
        src = """
def sum4_step(src, k, acc) {
  if k >= 4 then acc else sum4_step(src, k + 1, (acc + src[k]) % 256)
}

def hdr_and_sum(src) { [42, sum4_step(src, 0, 0)] }

fn write_hdr_sum(dst: 2 bytes, src: 4 bytes)
  requires disjoint(dst, src, 1)
  ensures dst = hdr_and_sum(src)
  trace depends on src
{
  dst[0] := 42
  var acc: u64 := 0
  for k in 0..4
    maintains acc <= 255
    maintains sum4_step(src, k, acc) == sum4_step(src, 0, 0)
  {
    let b: u64 := src[k]
    acc := (acc + b) & 255
  }
  dst[1] := acc
}
"""
        for arch in ARCHES:
            with self.subTest(arch=arch):
                _pack(src, "write_hdr_sum", target=arch)

    def test_03_post_branch_store_then_readonly_inner_loop_preserves_both_range_and_wrote(self):
        """Outer loop writes `dst[i]` inside an `if/else`, then runs a read-only inner loop
        BEFORE advancing `i`: BOTH `s.range` (`dst[.. i]`) AND `s.wrote` (`dst[i]`) survive!"""
        src = """
def add_k(b, k) { if k >= 2 then b else add_k((b + 1) % 256, k + 1) }
def pick_row(src, flag) {
  [if flag != 0 then src[i] else (src[i] + 1) % 256 for i in 0..8]
}

fn store_branch_then_loop(dst: 8 bytes, src: 8 bytes, flag: u64) -> u64
  requires disjoint(dst, src, 1)
  ensures dst = pick_row(src, flag)
  returns add_k(0, 0)
  trace depends on src, flag
{
  var r: u64 := 2
  for i in 0..8
    maintains r == add_k(0, 0), r <= 255
    writes dst[.. i] = pick_row(src, flag)
  {
    let b: u64 := src[i]
    if flag != 0 {
      dst[i] := b
    } else {
      dst[i] := (b + 1) & 255
    }
    var acc: u64 := 0
    for k in 0..2
      maintains acc <= 255
      maintains add_k(acc, k) == add_k(0, 0)
    {
      acc := (acc + 1) & 255
    }
    r := acc
  }
  return r
}
"""
        for arch in ARCHES:
            with self.subTest(arch=arch):
                _pack(src, "store_branch_then_loop", target=arch)

    def test_04_read_only_join_inside_writes_loop_preserves_range_and_asymmetric_join_works(self):
        src = """
def masked_el(src, i, flag) { if flag != 0 then src[i] else 0 }
def masked_bytes(src, flag) { [masked_el(src, i, flag) for i in 0..8] }
def pair_1_5() { [1, 5] }

fn masked_copy(dst: 8 bytes, src: 8 bytes, flag: u64)
  requires disjoint(dst, src, 1)
  ensures dst = masked_bytes(src, flag)
  trace depends on src, flag
{
  for i in 0..8
    writes dst[.. i] = masked_bytes(src, flag)
  {
    var b: u64 := 0
    if flag != 0 {
      b := src[i]
    } else {
      b := 0
    }
    join maintains i < 8, b == masked_el(src, i, flag), b <= 255
    dst[i] := b
  }
}

fn write_after_asymmetric_join(dst: 2 bytes, flag: u64)
  ensures dst = pair_1_5()
  trace depends on flag
{
  if flag != 0 {
    dst[1] := 10
  } else {
    dst[1] := 20
  }
  join maintains flag == flag
  dst[0] := 1
  dst[1] := 5
}
"""
        for arch in ARCHES:
            for fn in ("masked_copy", "write_after_asymmetric_join"):
                with self.subTest(arch=arch, fn=fn):
                    _pack(src, fn, target=arch)

    def test_05_negative_loop_without_writes_clobbering_wrote_refused_by_both_verifiers(self):
        src = """
def pair_42_7() { [42, 7] }

fn bad_clobber_wrote(dst: 2 bytes)
  ensures dst = pair_42_7()
{
  dst[0] := 42
  for k in 0..2 {
    dst[0] := 0
  }
  dst[1] := 7
}
"""
        for arch in ARCHES:
            with self.subTest(arch=arch):
                msg = _pack_refused(src, "bad_clobber_wrote", target=arch)
                self.assertTrue(
                    "modified" in msg or "refused" in msg or "disagrees" in msg,
                    f"expected refusal, got: {msg}",
                )

    def test_06_negative_inner_loop_without_writes_clobbering_outer_range_refused(self):
        src = """
def id_bytes(src) { [src[i] for i in 0..8] }

fn bad_clobber_range(dst: 8 bytes, src: 8 bytes)
  requires disjoint(dst, src, 1)
  ensures dst = id_bytes(src)
  trace depends on src
{
  for i in 0..8
    writes dst[.. i] = id_bytes(src)
  {
    for k in 0..2 {
      dst[0] := 0
    }
    let b: u64 := src[i]
    dst[i] := b
  }
}
"""
        for arch in ARCHES:
            with self.subTest(arch=arch):
                msg = _pack_refused(src, "bad_clobber_range", target=arch)
                self.assertTrue(
                    "modified" in msg or "refused" in msg or "disagrees" in msg,
                    f"expected refusal, got: {msg}",
                )

    def test_07_direct_verifier_parity_lean_and_rust(self):
        """Pack with `both` and independently audit with `odeverify` and `verify2`
        on both x86-64 and arm64."""
        src = """
def sum2(src, k, acc) {
  if k >= 2 then acc else sum2(src, k + 1, (acc + src[k]) % 256)
}
def hdr_sum2(src) { [99, sum2(src, 0, 0)] }

fn hdr_and_loop(dst: 2 bytes, src: 2 bytes)
  requires disjoint(dst, src, 1)
  ensures dst = hdr_sum2(src)
  trace depends on src
{
  dst[0] := 99
  var acc: u64 := 0
  for k in 0..2
    maintains acc <= 255
    maintains sum2(src, k, acc) == sum2(src, 0, 0)
  {
    let b: u64 := src[k]
    acc := (acc + b) & 255
  }
  dst[1] := acc
}
"""
        for arch in ARCHES:
            with self.subTest(arch=arch):
                with tempfile.TemporaryDirectory() as td:
                    src_p = os.path.join(td, "t.ode")
                    obj_p = os.path.join(td, "t.o")
                    prf_p = os.path.join(td, "t.proof")
                    with open(src_p, "w", encoding="utf-8") as f:
                        f.write(src)
                    ode_audit.pack_verified(
                        src_p, out_obj=obj_p, out_proof=prf_p,
                        fn_name="hdr_and_loop", target=arch, c_abi=True, verifier=VERIFIER,
                    )
                    for v in (("odeverify", "verify2") if os.path.exists(VERIFY2_BIN) else ("odeverify",)):
                        aud = ode_audit.audit_binary(obj_p, prf_p, verifier=v)
                        self.assertEqual(aud["verdict"], "shown", f"{v}/{arch}: {aud}")

    def test_08_odeverify_alone_refuses_clobbered_wrote(self):
        """Ensure Lean `odeverify` itself (without relying on `ode-verify2` or concrete
        preflight) refuses a loop without `writes` that conditionally clobbers `dst[0]`."""
        src = """
def pair_42_7() { [42, 7] }

fn sneaky_clobber_wrote(dst: 2 bytes, x: u64)
  ensures dst = pair_42_7()
  trace depends on x
{
  dst[0] := 42
  for k in 0..2 {
    if x == 123456789 {
      dst[0] := 0
    }
  }
  dst[1] := 7
}
"""
        for arch in ARCHES:
            with self.subTest(arch=arch):
                with tempfile.TemporaryDirectory() as td:
                    src_p = os.path.join(td, "t.ode")
                    with open(src_p, "w", encoding="utf-8") as f:
                        f.write(src)
                    with self.assertRaises((RuntimeError, SystemExit, ValueError)) as ctx:
                        ode_audit.pack_verified(
                            src_p,
                            out_obj=os.path.join(td, "t.o"),
                            out_proof=os.path.join(td, "t.proof"),
                            fn_name="sneaky_clobber_wrote",
                            target=arch,
                            c_abi=True,
                            verifier="odeverify",
                        )
                    self.assertIn("output byte written before", str(ctx.exception))

    def test_09_second_output_explicit_bytes_not_blocked_by_first_output_same_leaf_range(self):
        """A completed loop range on output `a` with leaf `leaf` must NOT block `ensures b = wrap()`
        (forwarding to `leaf`) when `b` was filled via explicit byte stores."""
        src = """
def leaf(v) { [v for i in 0..2] }
def wrap(v) { leaf(v) }

fn two_outs(a: 2 bytes, b: 2 bytes, v: u8)
  requires disjoint(a, b, 1)
  ensures a = leaf(v)
  ensures b = wrap(v)
  trace depends on v
{
  for i in 0..2
    writes a[.. i] = leaf(v)
  {
    a[i] := v
  }
  b[0] := v
  b[1] := v
}
"""
        for arch in ARCHES:
            with self.subTest(arch=arch):
                _pack(src, "two_outs", target=arch)

    def test_10_inner_loop_keeps_outer_invariant_reg(self):
        """An inner read-only loop inheriting `fact r == ...` from an enclosing loop
        must still `keep` the read-only outer cursor `r` (fixes `ode_hl.py` loop-invariant `keep` drop)."""
        src = """
def sum4(src, k, acc) {
  if k >= 4 then acc
  else sum4(src, k + 1, (acc + src[k]) & 255)
}
def tbl(src) {
  [(sum4(src, 0, 0) + i / 2) & 255 for i in 0..8]
}

fn fill_counts(dst: 8 bytes, src: 4 bytes)
  requires disjoint(dst, src, 1)
  ensures dst = tbl(src)
  trace depends on src
{
  var w: u64 := 0
  for j in 0..8 step 2
    maintains w <= 4, j == w * 2
    writes dst[.. j] = tbl(src)
  {
    var acc: u64 := 0
    for k in 0..4
      maintains acc <= 255, sum4(src, k, acc) == sum4(src, 0, 0)
    {
      let b: u64 := src[k]
      acc := (acc + b) & 255
    }
    let v: u64 := (acc + w) & 255
    dst[j] := v
    dst[j + 1] := v
    w += 1
  }
}
"""
        for arch in ARCHES:
            with self.subTest(arch=arch):
                _pack(src, "fill_counts", target=arch)

    def test_11_pre_join_wrote_and_range_preserved_and_asymmetric_missing_write_refused(self):
        """Regularization 2: pre-join byte stores and completed loop ranges survive a top-level
        `join`, while an asymmetric branch missing a required write is refused by both verifiers."""
        src_ok = """
def byte_val(flag, i) { if i == 0 then 42 else if flag != 0 then 7 else 9 }
def out2(flag) { [byte_val(flag, i) for i in 0..2] }
def last_byte(flag) { if flag != 0 then 1 else 2 }
def out5(v, flag) { [if i < 4 then v else last_byte(flag) for i in 0..5] }

fn store_then_join(dst: 2 bytes, flag: u64)
  ensures dst = out2(flag)
  trace depends on flag
{
  dst[0] := 42
  var b: u64 := 0
  if flag != 0 {
    b := 7
  } else {
    b := 9
  }
  join maintains b == byte_val(flag, 1), b <= 255
  dst[1] := b
}

fn loop_then_join(dst: 5 bytes, v: u64, flag: u64)
  requires v <= 255
  ensures dst = out5(v, flag)
  trace depends on v, flag
{
  for i in 0..4
    writes dst[.. i] = out5(v, flag)
  {
    dst[i] := v
  }
  var last: u64 := 0
  if flag != 0 {
    last := 1
  } else {
    last := 2
  }
  join maintains last == last_byte(flag), last <= 255
  dst[4] := last
}
"""
        src_bad = """
def pair_42_7() { [42, 7] }

fn bad_one_branch_writes(dst: 2 bytes, flag: u64)
  ensures dst = pair_42_7()
  trace depends on flag
{
  if flag != 0 {
    dst[0] := 42
  } else {
    dst[0] := 99
  }
  join maintains flag == flag
  dst[1] := 7
}
"""
        for arch in ARCHES:
            for fn in ("store_then_join", "loop_then_join"):
                with self.subTest(arch=arch, fn=fn):
                    _pack(src_ok, fn, target=arch)
            with self.subTest(arch=arch, fn="bad_one_branch_writes"):
                msg = _pack_refused(src_bad, "bad_one_branch_writes", target=arch)
                self.assertTrue(
                    "not known written" in msg or "was modified" in msg or "no proof" in msg or "refused" in msg,
                    msg,
                )


if __name__ == "__main__":
    unittest.main()
