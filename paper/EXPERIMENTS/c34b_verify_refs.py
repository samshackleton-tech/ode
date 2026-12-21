#!/usr/bin/env python3
"""Verify all Crucible 34B reference solutions cold across both `current` and `mode`."""
from __future__ import annotations

import json
import os
import pathlib
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TASKS_B = HERE / "c34b_tasks"
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "lang"))

import ode_audit
import syntax_variants as sv

SYM_JOIN_REF = """use s = "sym_join_spec.ode"

fn read_u32(st: &[trace u8; 4096], o: trace u64<0..4093>) -> trace u64<0..4294967296>
  ensures result == s.get_u32(st, o)
  stack(0)
{
  let b0 = u64(st[o])
  let b1 = u64(st[o + 1])
  let b2 = u64(st[o + 2])
  let b3 = u64(st[o + 3])
  return b0 + b1 * 256 + b2 * 65536 + b3 * 16777216
}

fn write_u32(st: &mut [trace u8; 4096], o: trace u64<0..4093>, v: trace u64)
  ensures st == s.put_u32(old(st), o, v)
  stack(0)
{
  st[o] := u8(v & 255)
  st[o + 1] := u8((v >> 8) & 255)
  st[o + 2] := u8((v >> 16) & 255)
  st[o + 3] := u8((v >> 24) & 255)
}

fn bit_of(r: trace u64<0..16>) -> trace u64<0..65536>
  ensures result == s.reg_bit(r)
  stack(0)
{
  match r {
    0 => { return 1 },
    1 => { return 2 },
    2 => { return 4 },
    3 => { return 8 },
    4 => { return 16 },
    5 => { return 32 },
    6 => { return 64 },
    7 => { return 128 },
    8 => { return 256 },
    9 => { return 512 },
    10 => { return 1024 },
    11 => { return 2048 },
    12 => { return 4096 },
    13 => { return 8192 },
    14 => { return 16384 },
    _ => { return 32768 }
  }
}

fn step_slot(st: &mut [trace u8; 4096], r: trace u64<0..16>)
  ensures st == s.join_slot(old(st), r)
  stack(128)
{
  let oa = 64 + r * 12
  let ob = 256 + r * 12
  frame(x86_64) let ta = read_u32(&st, oa)
  frame(x86_64) let va = read_u32(&st, oa + 4)
  frame(x86_64) let ca = read_u32(&st, oa + 8)
  frame(x86_64) let tb = read_u32(&st, ob)
  frame(x86_64) let vb = read_u32(&st, ob + 4)
  frame(x86_64) let cb = read_u32(&st, ob + 8)
  let cl = ca & cb
  write_u32(&mut st, oa + 8, cl)
  if ta == tb && va == vb {
    return
  }
  let nid = read_u32(&st, 0)
  let msk = read_u32(&st, 4)
  write_u32(&mut st, oa, 1)
  write_u32(&mut st, oa + 4, nid)
  write_u32(&mut st, 0, nid +% 1)
  let bit = bit_of(r)
  write_u32(&mut st, 4, msk | bit)
}

extern "C" fn sym_join(st: &mut [trace u8; 4096]) -> trace u64<0..4294967296>
  ensures st == s.join_n(old(st), 16), result == s.join_mask(old(st))
  stack(512)
{
  write_u32(&mut st, 4, 0)
  for r in 0..16
    invariant st == s.join_n(old(st), r)
    decreases 16 - r
  {
    step_slot(&mut st, r)
  }
  let mask = read_u32(&st, 4)
  return mask
}
"""

SVAL_INTERN_REF = """use s = "sval_intern_spec.ode"

fn read_u32(st: &[trace u8; 4096], o: trace u64<0..4093>) -> trace u64<0..4294967296>
  ensures result == s.get_u32(st, o)
  stack(0)
{
  let b0 = u64(st[o])
  let b1 = u64(st[o + 1])
  let b2 = u64(st[o + 2])
  let b3 = u64(st[o + 3])
  return b0 + b1 * 256 + b2 * 65536 + b3 * 16777216
}

fn write_u32(st: &mut [trace u8; 4096], o: trace u64<0..4093>, v: trace u64)
  ensures st == s.put_u32(old(st), o, v)
  stack(0)
{
  st[o] := u8(v & 255)
  st[o + 1] := u8((v >> 8) & 255)
  st[o + 2] := u8((v >> 16) & 255)
  st[o + 3] := u8((v >> 24) & 255)
}

fn match_slot(
  st: &[trace u8; 4096],
  i: trace u64<0..128>,
  tag: trace u64,
  a: trace u64,
  b: trace u64,
  c: trace u64
) -> trace u64<0..2>
  ensures result == s.node_eq(st, i, tag, a, b, c)
  stack(128)
{
  let o = 64 + i * 16
  let t0 = read_u32(&st, o)
  if t0 != tag { return 0 }
  let a0 = read_u32(&st, o + 4)
  if a0 != a { return 0 }
  let b0 = read_u32(&st, o + 8)
  if b0 != b { return 0 }
  let c0 = read_u32(&st, o + 12)
  if c0 != c { return 0 }
  return 1
}

extern "C" fn sval_intern(
  st: &mut [trace u8; 4096],
  tag: trace u64,
  a: trace u64,
  b: trace u64,
  c: trace u64
) -> trace u64<0..129>
  ensures result == s.intern_id(old(st), tag, a, b, c),
          st == s.intern_arena(old(st), tag, a, b, c)
  stack(512)
{
  frame(x86_64) let n = read_u32(&st, 0)
  if n > 128 {
    return 128
  }
  frame(x86_64) var found: trace u64<0..129> := 128
  for i in 0..n
    invariant st == old(st)
    invariant found == s.find_prefix(old(st), i, tag, a, b, c)
    invariant found <= 128
    decreases n - i
  {
    if found >= 128 {
      let eq = match_slot(&st, i, tag, a, b, c)
      if eq == 1 {
        found := i
      }
    }
  }
  if found < n {
    return found
  }
  if n >= 128 {
    return 128
  }
  let o = 64 + n * 16
  write_u32(&mut st, o, tag)
  write_u32(&mut st, o + 4, a)
  write_u32(&mut st, o + 8, b)
  write_u32(&mut st, o + 12, c)
  write_u32(&mut st, 0, n + 1)
  return n
}
"""


def main() -> int:
    os.environ["ODE_PROOF_CACHE"] = "0"
    arch = "arm64" if os.uname().machine in ("arm64", "aarch64") else "x86_64"
    # 1. Verify the two new Stage 9B tasks cold across both arms
    for tid, spec_name, src in [
        ("sym_join", "sym_join_spec.ode", SYM_JOIN_REF),
        ("sval_intern", "sval_intern_spec.ode", SVAL_INTERN_REF),
    ]:
        sp_txt = (TASKS_B / spec_name).read_text(encoding="utf-8")
        sp_ast = sv.parse_variant(sp_txt, "current")
        sp_m = sv.render_ast(sp_ast, "mode")
        assert sv.render_ast(sv.parse_variant(sv.to_ode2_source(sp_m, "mode"), "current"), "current") == sv.render_ast(sp_ast, "current")
        ast = sv.parse_variant(src, "current")
        cids = {}
        for arm in ("current", "mode"):
            rend = sv.render_ast(ast, arm)
            cur = sv.to_ode2_source(rend, arm, src=f"{tid}_{arm}.ode")
            with tempfile.TemporaryDirectory() as td:
                tdp = pathlib.Path(td)
                (tdp / spec_name).write_text(sp_txt, encoding="utf-8")
                sf = tdp / f"{tid}.ode"
                sf.write_text(cur, encoding="utf-8")
                of = tdp / f"{tid}.o"
                res = ode_audit.pack_verified(str(sf), str(of), fn_name=tid, target=arch, verifier="both")
                cids[arm] = res["contract_b32"]
                print(f"[NEW OK] {tid:14s} {arm:7s} CID={cids[arm]}", flush=True)
        assert cids["current"] == cids["mode"], cids

    # 2. Round-trip check existing 4 hard tasks
    for tid in ("ustar_file", "zstd_frame_decode", "x25519", "zstd_huffman_literals"):
        j = json.loads((ROOT / f"paper/EXPERIMENTS/tasks/{tid}.json").read_text(encoding="utf-8"))
        ref = ROOT / j["reference_solution"]
        ast = sv.parse_variant(ref.read_text(encoding="utf-8"), "current", src=str(ref))
        m_txt = sv.render_ast(ast, "mode")
        rt_txt = sv.to_ode2_source(m_txt, "mode", src=str(ref))
        assert sv.render_ast(sv.parse_variant(rt_txt, "current"), "current") == sv.render_ast(ast, "current"), tid
        ec = j["expected_contract_id"]
        print(f"[EXIST RT OK] {tid:22s} expect_cid={ec[:16]}... ref_lines={len(ref.read_text().splitlines())}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
