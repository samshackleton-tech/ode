#!/usr/bin/env python3
"""Unit & differential verification tests for Crucible 34 syntax_variants.py."""
from __future__ import annotations

import ctypes
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TASKS_DIR = HERE / "c34_tasks"
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "lang"))

import ode2_parse
import ode_audit
import syntax_variants as sv

REF_SOLUTIONS = {
    "arena_hist": (
        "arena_hist",
        """use s = "arena_hist_spec.ode"

fn init_hist(h: &out [trace u8; 256])
  ensures h == s.zeros256()
  stack(0)
{
  for i in 0..256
    invariant h[0..i] == [0 for k in 0..i]
    decreases 256 - i
  {
    h[i] := 0
  }
}

fn bump_hist(h: &mut [trace u8; 256], b: trace u64)
  ensures h == s.hist_step(old(h), b)
  stack(0)
{
  let idx = b & 15
  let cur = u64(h[idx])
  h[idx] := u8((cur + 1) & 255)
}

fn fill_hist(h: &mut [trace u8; 256], src: &[trace u8])
  requires src.len <= 256
  ensures h == s.hist_n(src, old(h), src.len)
  stack(128)
{
  let n = src.len
  for i in 0..n
    invariant h == s.hist_n(src, old(h), i)
    decreases n - i
  {
    let b = u64(src[i])
    bump_hist(&mut h, b)
  }
}

extern "C" fn arena_hist(dst: &out [trace u8; 16], src: &[trace u8]) -> trace u64<0..257>
  requires src.len <= 256
  ensures result == src.len, dst == s.hist_out(src, src.len)
  stack(1024)
{
  var hist: [trace u8; 256] align(16)
  init_hist(&out hist)
  fill_hist(&mut hist, src)
  unroll j in 0..16 {
    dst[j] := hist[j]
  }
  return src.len
}
""",
    ),
    "tag_codec": (
        "tag_codec",
        """use s = "tag_codec_spec.ode"

fn write_zeros8(dst: &out [trace u8; 8])
  ensures dst == s.zeros8()
  stack(0)
{
  for i in 0..8
    invariant dst[0..i] == [0 for k in 0..i]
    decreases 8 - i
  {
    dst[i] := 0
  }
}

extern "C" fn tag_codec(dst: &out [trace u8; 8], src: &[trace u8]) -> trace u64<0..5>
  requires src.len <= 64
  ensures result == s.tag_status(src, src.len), dst == s.tag_bytes(src, src.len)
  stack(256)
{
  let n = src.len
  if n == 0 {
    write_zeros8(&out dst)
    return 2
  }
  let tag = u64(src[0])
  match tag {
    0 => {
      write_zeros8(&out dst)
      return 0
    },
    1 | 2 => {
      if n >= 9 {
        let k = src[0]
        for i in 0..8
          invariant dst[0..i] == [src[j + 1] ^ k for j in 0..i]
          decreases 8 - i
        {
          dst[i] := src[i + 1] ^ k
        }
        return 0
      } else {
        write_zeros8(&out dst)
        return 3
      }
    },
    7 => {
      if n >= 9 {
        for i in 0..8
          invariant dst[0..i] == [src[8 - j] for j in 0..i]
          decreases 8 - i
        {
          dst[i] := src[8 - i]
        }
        return 0
      } else {
        write_zeros8(&out dst)
        return 3
      }
    },
    _ => {
      write_zeros8(&out dst)
      return 4
    }
  }
}
""",
    ),
    "ct_limbs": (
        "ct_limbs",
        """use s = "ct_limbs_spec.ode"

struct Limbs4 {
  l0: u64,
  l1: u64,
  l2: u64,
  l3: u64,
}

fn pack_norm(dst: &out Limbs4, a0: u64, a1: u64, a2: u64, a3: u64) -> u64
  ensures dst.l0 == s.norm_l0(a0),
          dst.l1 == s.norm_l1(a0, a1),
          dst.l2 == s.norm_l2(a0, a1, a2),
          dst.l3 == s.norm_l3(a0, a1, a2, a3),
          result == s.norm_top(a0, a1, a2, a3)
  stack(0)
{
  let m: u64 = 4294967295
  let r0 = a0 & m
  let c0 = a0 >> 32
  let t1 = a1 +% c0
  let r1 = t1 & m
  let c1 = t1 >> 32
  let t2 = a2 +% c1
  let r2 = t2 & m
  let c2 = t2 >> 32
  let t3 = a3 +% c2
  let r3 = t3 & m
  let top = t3 >> 32
  dst.l0 := r0
  dst.l1 := r1
  dst.l2 := r2
  dst.l3 := r3
  return top
}

extern "C" fn ct_limbs(dst: &out [u64; 4], src: &[u64; 4]) -> u64
  ensures dst == s.norm_out(src[0], src[1], src[2], src[3]),
          result == s.norm_top(src[0], src[1], src[2], src[3])
  stack(128)
{
  frame(x86_64) var tmp: Limbs4
  let top = pack_norm(&out tmp, src[0], src[1], src[2], src[3])
  dst[0] := tmp.l0
  dst[1] := tmp.l1
  dst[2] := tmp.l2
  dst[3] := tmp.l3
  return top
}
""",
    ),
    "ring_vm": (
        "ring_vm",
        """use s = "ring_vm_spec.ode"

fn exec_op(arena: &mut [trace u8; 4096], op: trace u64, arg: trace u64) -> trace u64<0..2>
  ensures arena == s.vm_step(old(arena), op, arg),
          result == s.is_valid_op(op)
  stack(0)
{
  let idx = arg & 255
  match op {
    0 => {
      arena[idx] := 0
      return 1
    },
    1 => {
      let v = u64(arena[idx])
      arena[idx] := u8((v + 1) & 255)
      return 1
    },
    2 => {
      let v = arena[idx]
      arena[idx] := v ^ 90
      return 1
    },
    3 => {
      let v = arena[idx]
      let nxt = (idx + 1) & 255
      arena[nxt] := v
      return 1
    },
    _ => {
      return 0
    }
  }
}

extern "C" fn ring_vm(arena: &mut [trace u8; 4096], ops: &[trace u8]) -> trace u64<0..33>
  requires ops.len <= 64
  ensures result == s.vm_valid(ops, ops.len / 2),
          arena == s.vm_run(old(arena), ops, ops.len / 2)
  stack(512)
{
  let steps = ops.len >> 1
  var valid: trace u64<0..33> := 0
  for i in 0..steps
    invariant valid <= i,
              valid == s.vm_valid(ops, i),
              arena == s.vm_run(old(arena), ops, i)
    decreases steps - i
  {
    let op = u64(ops[i * 2])
    let arg = u64(ops[i * 2 + 1])
    let ok = exec_op(&mut arena, op, arg)
    valid := valid + ok
  }
  return valid
}
""",
    ),
}


class TestSyntaxVariants(unittest.TestCase):
    def test_roundtrip_all_specs_and_refs(self) -> None:
        for tid, (_entry, src) in REF_SOLUTIONS.items():
            # Spec file round-trip
            sp_src = (TASKS_DIR / f"{tid}_spec.ode").read_text(encoding="utf-8")
            sp_ast = sv.parse_variant(sp_src, "current")
            sp_canon = sv.render_ast(sp_ast, "current")
            for arm in sv.ARMS:
                rend = sv.render_ast(sp_ast, arm)
                rt = sv.to_ode2_source(rend, arm)
                self.assertEqual(
                    sv.render_ast(sv.parse_variant(rt, "current"), "current"),
                    sp_canon,
                    f"spec roundtrip mismatch for {tid}/{arm}",
                )
            # Ref solution round-trip
            ast = sv.parse_variant(src, "current")
            canon = sv.render_ast(ast, "current")
            for arm in sv.ARMS:
                rend = sv.render_ast(ast, arm)
                rt = sv.to_ode2_source(rend, arm)
                self.assertEqual(
                    sv.render_ast(sv.parse_variant(rt, "current"), "current"),
                    canon,
                    f"ref roundtrip mismatch for {tid}/{arm}",
                )

    def test_negative_cross_arm_rejections(self) -> None:
        bad_cases = [
            ("mode", "fn f(a: &mut [u8; 4]) ensures a == old(a) stack(0) { }"),
            ("mode", "struct S { x: u64, }"),
            ("mode", "fn f(x: trace u64<0..5>) -> u64 ensures result == x stack(0) { return x }"),
            ("mode", "fn f(a: [u8; 4]) -> u64 ensures result == 0 stack(0) { return 0 }"),
            ("mode", "fn f(x: trace u64) -> u64 ensures result == 0 stack(0) { match x { 0 => { return 0 }, _ => { return 0 } } }"),
            ("wirth", "use s = \"a.ode\""),
            ("wirth", "fn f(x: u64) -> u64 ensures result == x stack(0) { return x }"),
            ("wirth", "proc f(x: u64): u64 ensures result == x stack(0) { return x }"),
            ("wirth", "proc f(mut a: [4]u8) ensures a == old(a) stack(0) do end"),
            ("wirth", "proc f(x: trace u64<0..3>): u64 ensures result == x stack(0) do return x end"),
        ]
        for arm, bad in bad_cases:
            with self.subTest(arm=arm, bad=bad[:40]):
                with self.assertRaises(ode2_parse.Ode2ParseErr):
                    sv.parse_variant(bad, arm)

    def test_neutralize_diag(self) -> None:
        m = "cannot pass `&mut [trace u8; 64]` to `&out [u8; 32]` expecting `u64<0..5>` in `match`"
        self.assertIn("mut [64]trace u8", sv.neutralize_diag(m, "mode"))
        self.assertIn("u64 in 0..5", sv.neutralize_diag(m, "mode"))
        self.assertIn("`case`", sv.neutralize_diag(m, "mode"))
        self.assertIn("mut array[64] trace u8", sv.neutralize_diag(m, "wirth"))
        self.assertIn("out array[32] u8", sv.neutralize_diag(m, "wirth"))
        self.assertIn("u64 in 0..5", sv.neutralize_diag(m, "wirth"))

    @unittest.skipUnless(os.environ.get("C34_VERIFY_REFS") == "1", "set C34_VERIFY_REFS=1 for cold dual-verifier check")
    def test_verify_all_refs_cold_all_arms(self) -> None:
        arch = "arm64" if os.uname().machine in ("arm64", "aarch64") else "x86_64"
        for tid, (entry, src) in REF_SOLUTIONS.items():
            with self.subTest(tid=tid):
                ast = sv.parse_variant(src, "current")
                cids = {}
                for arm in sv.ARMS:
                    rend = sv.render_ast(ast, arm)
                    cur_src = sv.to_ode2_source(rend, arm, src=f"{tid}_{arm}.ode")
                    with tempfile.TemporaryDirectory() as td:
                        tdp = pathlib.Path(td)
                        sp = TASKS_DIR / f"{tid}_spec.ode"
                        (tdp / sp.name).write_text(sp.read_text(encoding="utf-8"), encoding="utf-8")
                        src_f = tdp / f"{tid}.ode"
                        src_f.write_text(cur_src, encoding="utf-8")
                        obj_f = tdp / f"{tid}.o"
                        meta = ode_audit.pack_verified(
                            str(src_f), str(obj_f), fn_name=entry, target=arch, verifier="both",
                        )
                        cid = meta.get("contract_b32")
                        self.assertTrue(cid, f"{tid}/{arm} failed: {meta}")
                        cids[arm] = cid
                self.assertEqual(len(set(cids.values())), 1, f"contract IDs diverged for {tid}: {cids}")
                print(f"[VERIFIED 3/3 arms] {tid}: CID={cids['current']}", flush=True)


if __name__ == "__main__":
    unittest.main()
