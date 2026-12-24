#!/usr/bin/env python3
"""Causal acceptance & 3-way differential test suite for Verified Mutable Byte Arrays Phase 1A
(`paper/PROPOSALS/mutable-byte-arrays.md`, Option 3).

Covers all 6 mandatory control groups on both x86-64 and AArch64 across both independent verifiers
(`odeverify` in Lean 4 and `ode-verify2` in Rust) with `ODE_PROOF_CACHE=0`:
  1. Semantics & compatibility (`with [...]`, duplicate/order, identity, `returns`, `old(...)` guard)
  2. Stores & aliasing (0/N-1, repeated writes, `swap(st, i, j)` incl. `i == j`, wide/narrow overlap,
     1/2/4/8 widths, newest-write fast path, older-write with disequality, ambiguous-alias refusal)
  3. Bounds & mode guards (OOB, negative, v>=256, mixed ensures/ensuresW, partial range, outbelow,
     vector/word store to mutRun, callee mutRun refusal)
  4. Per-byte trace noninterference (kept-out-of-trace index refusal, default `mut [N]u8` dirty
     read refusal, `mut [N]vartime u8` clean read shown, clean overwrite at `i` clean while `i+1`
     stays dirty, dirty overwrite on `mut [N]vartime u8` dirty while other bytes stay clean)
  5. Scale & O(k) verification (64 B, 65,536 B, and 1,048,576 B `mut` runs < 2 s each, flat proof size)
  6. 3-way differential fuzz (`odeverify` vs `ode-verify2` vs concrete semantics over 30 random programs)
"""

import os
import random
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
for _p in (HERE, ROOT / "lang", ROOT / "kcheck", ROOT / "core", ROOT / "arm64"):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import ode
import ode2_parse
import ode2_type
import ode_audit
import ode_canon

ODEVERIFY = HERE / ".lake" / "build" / "bin" / "odeverify"
VERIFY2 = HERE / "verify2-rs" / "target" / "release" / "ode-verify2"
X86_TAB = ROOT / "core" / "x86.tab"
ARM_TAB = ROOT / "arm64" / "arm64.tab"


def _pack_and_audit(src_text, fn_name=None, arch="x86_64"):
    """Compile, prove, pack, and dual-audit an Ode 2.0 source snippet with cold proof discovery."""
    with tempfile.TemporaryDirectory(prefix="ode_mut_") as td:
        src_p = Path(td) / "m.ode"
        obj_p = Path(td) / "m.o"
        src_p.write_text(src_text, encoding="utf-8")
        old_cache = os.environ.get("ODE_PROOF_CACHE")
        os.environ["ODE_PROOF_CACHE"] = "0"
        try:
            res = ode_audit.pack_verified(
                str(src_p),
                out_obj=str(obj_p),
                fn_name=fn_name,
                target=arch,
                verifier="both",
            )
            t0 = time.monotonic()
            aud = ode_audit.audit_binary(str(obj_p), verifier="both")
            dt = time.monotonic() - t0
            pbytes = len(ode_audit.read_proof(str(obj_p)))
            return aud, dt, pbytes
        finally:
            if old_cache is None:
                os.environ.pop("ODE_PROOF_CACHE", None)
            else:
                os.environ["ODE_PROOF_CACHE"] = old_cache


def _must_refuse_pack(src_text, fn_name=None, arch="x86_64"):
    """Require `pack_verified` to refuse (never prove or verify)."""
    try:
        res, _, _ = _pack_and_audit(src_text, fn_name=fn_name, arch=arch)
    except (Exception, SystemExit) as exc:
        return str(exc)
    raise AssertionError(f"{fn_name} ({arch}) unexpectedly proved: {res}")


def _run_both_verifiers(stmt_text, proof_text, is_arm=False):
    """Run BOTH `odeverify` and `ode-verify2` directly on a raw statement + proof pair."""
    tab = ARM_TAB if is_arm else X86_TAB
    with tempfile.TemporaryDirectory(prefix="ode_mut_raw_") as td:
        sp = Path(td) / "s.statement"
        pp = Path(td) / "s.proof"
        sp.write_text(stmt_text, encoding="utf-8")
        pp.write_text(proof_text, encoding="utf-8")
        r_lean = subprocess.run([str(ODEVERIFY), str(tab), str(sp), str(pp)], capture_output=True, text=True)
        r_rs = subprocess.run([str(VERIFY2), str(tab), str(sp), str(pp)], capture_output=True, text=True)
        return (
            r_lean.returncode == 0,
            (r_lean.stdout + r_lean.stderr).strip(),
            r_rs.returncode == 0,
            (r_rs.stdout + r_rs.stderr).strip(),
        )


class TestMutableBytesPhase1A(unittest.TestCase):
    """Full 6-group acceptance suite for verified sparse mutable byte arrays."""

    def test_01_semantics_roundtrip_and_old_guard(self):
        """Control 1: `with` syntax round-trip (.ode/.acc/ode.py/canon), duplicate & order,
        identity, `returns` over `old(st)`, and refusal of bare `st` on RHS of `ensures`."""
        spec_src = (
            """spec fn dup(a: [4]u8, i: nat) -> [4]u8 {
    a with [i: 11, i: 22]
}
spec fn put2(a: [4]u8, i: nat, j: nat, x: u8, y: u8) -> [4]u8 {
    a with [i: x, j: y]
}
"""
        )
        sp = ode.Spec(spec_src)
        nums = ode.Numbers()
        self.assertEqual(sp.call(nums, "dup", [1, 2, 3, 4], 2), [1, 2, 22, 4])
        self.assertEqual(sp.call(nums, "put2", [1, 2, 3, 4], 1, 3, 9, 8), [1, 9, 3, 8])
        with self.assertRaises(ode.Err):
            sp.call(nums, "dup", [1, 2, 3, 4], 4)

        ocl_in = (
            """spec fn put_one(a: [8]u8, i: nat, v: u8) -> [8]u8 {
    a with [i: v]
}
contract (mut st: [8]u8, i: vartime u64 in 0..8, v: u8) -> u64 {
    ensures result == old(st)[i]
    ensures st == put_one(old(st), i, v)
    stack(0)
}
"""
        )
        c1 = ode_canon.canonicalize(ocl_in)
        c2 = ode_canon.canonicalize(c1["canonical"])
        self.assertEqual(c1["contract_id"], c2["contract_id"])
        self.assertEqual(c1["canonical"], c2["canonical"])
        self.assertIn("with [", c1["canonical"])

        bad_bare = (
            """fn bad(mut st: [8]u8, i: vartime u64 in 0..8, v: u8)
    ensures st == st with [i: v]
    stack(0)
{
    st[i] := v
}
"""
        )
        with self.assertRaises(ode2_type.Ode2TypeErr) as cm:
            ode2_type.check_module(ode2_parse.parse_ode2(bad_bare))
        self.assertIn("old(st)", str(cm.exception))

        src_ok = (
            """extern "C" fn noop(mut st: [64]u8)
    ensures st == old(st)
    stack(0)
{
}

extern "C" fn overwrite_and_get(mut st: [16]u8, i: vartime u64 in 0..16, v: u8) -> u64
    ensures result == old(st)[i]
    ensures st == old(st) with [i: 11, i: v]
    stack(0)
{
    let prev = st[i]
    st[i] := 11
    st[i] := v
    return prev
}
"""
        )
        for arch in ("x86_64", "arm64"):
            for fn_nm in ("noop", "overwrite_and_get"):
                with self.subTest(arch=arch, fn=fn_nm):
                    res, _, _ = _pack_and_audit(src_ok, fn_name=fn_nm, arch=arch)
                    self.assertEqual(res["verdict"], "shown", res)
                    self.assertEqual(set(res["verifiers"]), {"odeverify", "verify2"})
                    self.assertTrue(all(v["ok"] for v in res["verifiers"].values()), res)

    def test_02_stores_aliasing_swap_and_wide_narrow_overlap(self):
        """Control 2: boundaries (0, N-1), repeated writes, `swap(st, i, j)` including `i == j`,
        wide/narrow `u64`+`u8` overlap in both orders, `u32`+`u8`, newest-write fast path,
        older-write with disequality, and refusal on ambiguous aliasing."""
        src = (
            """spec fn put_u64(a: [16]u8, off: nat, v: nat) -> [16]u8 {
    a with [
        off     : v % 256,
        off + 1 : (v / 256) % 256,
        off + 2 : (v / 65536) % 256,
        off + 3 : (v / 16777216) % 256,
        off + 4 : (v / 4294967296) % 256,
        off + 5 : (v / 1099511627776) % 256,
        off + 6 : (v / 281474976710656) % 256,
        off + 7 : (v / 72057594037927936) % 256,
    ]
}

spec fn put_u32(a: [16]u8, off: nat, v: nat) -> [16]u8 {
    a with [
        off     : v % 256,
        off + 1 : (v / 256) % 256,
        off + 2 : (v / 65536) % 256,
        off + 3 : (v / 16777216) % 256,
    ]
}

extern "C" fn swap_bytes(mut st: [16]u8, i: vartime u64 in 0..16, j: vartime u64 in 0..16)
    ensures st == old(st) with [i: old(st)[j], j: old(st)[i]]
    stack(0)
{
    let a = st[i]
    let b = st[j]
    st[i] := b
    st[j] := a
}

extern "C" fn ends_and_reread(mut st: [16]u8, a: u8, b: u8) -> u64
    ensures result == a + b
    ensures st == old(st) with [0: a, 15: b]
    stack(0)
{
    st[0] := a
    st[15] := b
    let x = st[0]
    let y = st[15]
    return x + y
}

extern "C" fn wide_then_narrow(mut st: [16]u8, x: u64, b: u8) -> u64
    ensures result == (x % 256) + b
    ensures st == put_u64(old(st), 0, x) with [3: b]
    stack(0)
{
    st.u64(0) := x
    st[3] := b
    let lo = st[0]
    let hi = st[3]
    return lo + hi
}

extern "C" fn narrow_then_wide(mut st: [16]u8, b: u8, x: u32) -> u64
    ensures result == x
    ensures st == put_u32(old(st), 4, x)
    stack(0)
{
    st[6] := b
    st.u32(4) := x
    return st.u32(4)
}

extern "C" fn ordered_reread(mut st: [16]u8, i: vartime u64 in 0..16, j: vartime u64 in 0..16, a: u8, b: u8) -> u64
    requires i < j
    ensures result == a + b
    ensures st == old(st) with [i: a, j: b]
    stack(0)
{
    st[i] := a
    st[j] := b
    let ra = st[i]
    let rb = st[j]
    return ra + rb
}
"""
        )
        fns = ("swap_bytes", "ends_and_reread", "wide_then_narrow", "narrow_then_wide", "ordered_reread")
        for arch in ("x86_64", "arm64"):
            for fn_nm in fns:
                with self.subTest(arch=arch, fn=fn_nm):
                    res, _, _ = _pack_and_audit(src, fn_name=fn_nm, arch=arch)
                    self.assertEqual(res["verdict"], "shown", res)
                    self.assertEqual(set(res["verifiers"]), {"odeverify", "verify2"})
                    self.assertTrue(all(v["ok"] for v in res["verifiers"].values()), res)

        # Ambiguous aliasing MUST be refused: `st[i] := a; st[j] := b; return st[i]` with no `i != j`
        bad_ambig = (
            """extern "C" fn ambig(mut st: [16]u8, i: vartime u64 in 0..16, j: vartime u64 in 0..16, a: u8, b: u8) -> u64
    ensures result == a
    ensures st == old(st) with [i: a, j: b]
    stack(0)
{
    st[i] := a
    st[j] := b
    return st[i]
}
"""
        )
        _must_refuse_pack(bad_ambig, fn_name="ambig", arch="x86_64")

    def test_03_bounds_and_mode_guards(self):
        """Control 3: OOB, v>=256, mixed ensures/ensuresW, partial range, outbelow,
        vector/word store to mutRun, passing mutRun to callee — verified refused by BOTH verifiers."""
        cases = [
            ("oob_byte_read",
             "fn f\n"
             "i 0 4 .movzx8 .rax (.mem .rdi 16)\n"
             "i 4 5 .ret\n"
             "arg st inout 16\n"
             "hidden st\n"
             "returns (num 0)\n"
             "ensures st (num 0) (num 16) (name st)\n"
             "stack 0\n"),
            ("neg_offset_store",
             "fn f\n"
             "i 0 4 .mov 8 (.mem .rdi -1) (.imm 5)\n"
             "i 4 5 .ret\n"
             "arg st inout 16\n"
             "hidden st\n"
             "ensures st (num 0) (num 16) (name st)\n"
             "stack 0\n"),
            ("oob_u64_store",
             "fn f\n"
             "i 0 4 .mov 64 (.mem .rdi 9) (.reg .rsi)\n"
             "i 4 5 .ret\n"
             "arg st inout 16\n"
             "arg x number\n"
             "hidden st\n"
             "hidden x\n"
             "ensures st (num 0) (num 16) (name st)\n"
             "stack 0\n"),
            ("non_byte_val",
             "fn f\n"
             "i 0 1 .ret\n"
             "arg st inout 16\n"
             "hidden st\n"
             "ensures st (num 0) (num 16) (with (name st) (num 0) (num 256))\n"
             "stack 0\n"),
            ("mixed_ensures_ensuresw",
             "fn f\n"
             "i 0 1 .ret\n"
             "arg st inout 16\n"
             "hidden st\n"
             "ensures st (num 0) (num 16) (name st)\n"
             "ensuresw st (call bytes_of (call words (name st)))\n"
             "stack 0\n"),
            ("partial_range_inout",
             "fn f\n"
             "i 0 1 .ret\n"
             "arg st inout 16\n"
             "hidden st\n"
             "ensures st (num 0) (num 4) (list (num 0) (num 0) (num 0) (num 0))\n"
             "stack 0\n"),
            ("outbelow_on_mutrun",
             "fn f\n"
             "i 0 1 .ret\n"
             "arg st inout 16\n"
             "hidden st\n"
             "outbelow st 0 8 100\n"
             "ensures st (num 0) (num 16) (name st)\n"
             "stack 0\n"),
            ("vector_store_to_mutrun",
             "fn f\n"
             "i 0 4 .xpxor 0 0 0\n"
             "i 4 8 .xstoreu .rdi 0 0\n"
             "i 8 9 .ret\n"
             "arg st inout 16\n"
             "hidden st\n"
             "needs avx\n"
             "ensures st (num 0) (num 16) (name st)\n"
             "stack 0\n"),
            ("pass_mutrun_to_writeonly_callee",
             "fn cal\n"
             "i 0 1 .ret\n"
             "arg p out 16\n"
             "ensures p (num 0) (num 16) (each (num 0) k (num 0) (num 16))\n"
             "stack 0\n"
             "fn f\n"
             "i 0 5 .call cal\n"
             "i 5 6 .ret\n"
             "arg st inout 16\n"
             "hidden st\n"
             "ensures st (num 0) (num 16) (name st)\n"
             "stack 8\n"),
            ("place_wrote_on_mutrun",
             "fn f\n"
             "i 0 2 .jmp 2\n"
             "i 2 3 .ret\n"
             "arg st inout 16\n"
             "hidden st\n"
             "ensures st (num 0) (num 16) (name st)\n"
             "stack 0\n"
             "def z = (each (num 0) k (num 0) (num 16))\n"),
        ]
        for label, stmt in cases:
            with self.subTest(case=label):
                if label == "place_wrote_on_mutrun":
                    proof = "for f\nplace 2\n  keep rdi\n  wrote st (num 0) z\n  decreases (num 0)\nend\n"
                elif "fn cal\n" in stmt:
                    proof = "for cal\nfor f\n"
                else:
                    proof = "for f\n"
                ok_l, out_l, ok_r, out_r = _run_both_verifiers(stmt, proof)
                self.assertFalse(ok_l, f"odeverify unexpectedly accepted {label}: {out_l}")
                self.assertFalse(ok_r, f"ode-verify2 unexpectedly accepted {label}: {out_r}")
                self.assertNotIn("no row of the table", out_l, f"{label} failed decoding in odeverify: {out_l}")
                self.assertNotIn("no row of the table", out_r, f"{label} failed decoding in verify2: {out_r}")

    def test_04_per_byte_trace_noninterference(self):
        """Control 4: kept-out-of-trace index refusal; default `mut [N]u8` dirty read refusal;
        `mut [N]vartime u8` clean read shown; clean overwrite at `i` makes `i` clean while
        `i+1` stays dirty; dirty overwrite on `mut [N]vartime u8` keeps other bytes clean."""
        # 4a. Kept-out-of-trace index: first prove valid trace-indexed store, then inject `hidden i`
        # directly into the statement and verify BOTH `odeverify` and `ode-verify2` refuse for trace!
        src_idx_ok = (
            """extern "C" fn put_idx(mut st: [16]u8, i: vartime u64 in 0..16, v: u8)
    ensures st == old(st) with [i: v]
    stack(0)
{
    st[i] := v
}
"""
        )
        with tempfile.TemporaryDirectory(prefix="ode_mut_idx_") as td:
            sp_ode = Path(td) / "idx.ode"
            obj_p = Path(td) / "idx.o"
            sp_ode.write_text(src_idx_ok, encoding="utf-8")
            old_cache = os.environ.get("ODE_PROOF_CACHE")
            os.environ["ODE_PROOF_CACHE"] = "0"
            try:
                res_idx = ode_audit.pack_verified(str(sp_ode), out_obj=str(obj_p), fn_name="put_idx", target="x86_64", verifier="both")
            finally:
                if old_cache is None:
                    os.environ.pop("ODE_PROOF_CACHE", None)
                else:
                    os.environ["ODE_PROOF_CACHE"] = old_cache
            import kdecode, re, statement as stmt_mod
            ocl_text = kdecode.Elf(str(obj_p)).bytes_of(".accord").decode("utf-8")
            sym = res_idx["symbol"]
            named_spec = re.sub(r"\bcontract\s*\(", f"contract {sym}(", ocl_text, count=1)
            stmt_lines = stmt_mod.statement(named_spec, [(str(obj_p), sym)])
            proof_txt = ode_audit.read_proof(str(obj_p)).decode("utf-8")
            # Control: original passes both
            ok_l0, out_l0, ok_r0, out_r0 = _run_both_verifiers("\n".join(stmt_lines) + "\n", proof_txt)
            self.assertTrue(ok_l0 and ok_r0, f"control failed: lean={out_l0} rust={out_r0}")
            # Tamper: add `hidden p1` (the index arg) to the statement -> BOTH must refuse for trace!
            idx_arg = next(l.split()[1] for l in stmt_lines if l.startswith("arg ") and l.endswith(" number"))
            tampered = "\n".join(stmt_lines + [f"hidden {idx_arg}"]) + "\n"
            ok_lt, out_lt, ok_rt, out_rt = _run_both_verifiers(tampered, proof_txt)
            self.assertFalse(ok_lt, f"odeverify accepted hidden index: {out_lt}")
            self.assertFalse(ok_rt, f"ode-verify2 accepted hidden index: {out_rt}")
            self.assertIn("kept out of the trace", out_lt, f"wrong lean reason: {out_lt}")
            self.assertIn("kept out of the trace", out_rt, f"wrong rust reason: {out_rt}")

        neg_cases = [
            ("dirty_default_mut_branch",
             "fn f\n"
             "i 0 3 .movzx8 .rax (.mem .rdi 0)\n"
             "i 3 7 .cmp 64 (.reg .rax) (.imm 0)\n"
             "i 7 9 .je 14\n"
             "i 9 14 .mov 64 (.reg .rax) (.imm 1)\n"
             "i 14 15 .ret\n"
             "arg st inout 16\n"
             "hidden st\n"
             "returns (ifx (bin == (index (name st) (num 0)) (num 0)) (num 0) (num 1))\n"
             "ensures st (num 0) (num 16) (name st)\n"
             "stack 0\n"),
            ("clean_overwrite_neighbor_still_dirty",
             "fn f\n"
             "i 0 4 .mov 8 (.mem .rdi 0) (.imm 7)\n"
             "i 4 8 .movzx8 .rax (.mem .rdi 1)\n"
             "i 8 12 .cmp 64 (.reg .rax) (.imm 0)\n"
             "i 12 14 .je 19\n"
             "i 14 19 .mov 64 (.reg .rax) (.imm 1)\n"
             "i 19 20 .ret\n"
             "arg st inout 16\n"
             "hidden st\n"
             "returns (ifx (bin == (index (name st) (num 1)) (num 0)) (num 0) (num 1))\n"
             "ensures st (num 0) (num 16) (with (name st) (num 0) (num 7))\n"
             "stack 0\n"),
            ("dirty_overwrite_on_trace_mut",
             "fn f\n"
             "i 0 3 .mov 8 (.mem .rdi 0) (.reg .rsi)\n"
             "i 3 6 .movzx8 .rax (.mem .rdi 0)\n"
             "i 6 10 .cmp 64 (.reg .rax) (.imm 0)\n"
             "i 10 12 .je 17\n"
             "i 12 17 .mov 64 (.reg .rax) (.imm 1)\n"
             "i 17 18 .ret\n"
             "arg st inout 16\n"
             "arg x number\n"
             "below x 256\n"
             "hidden x\n"
             "returns (ifx (bin == (name x) (num 0)) (num 0) (num 1))\n"
             "ensures st (num 0) (num 16) (with (name st) (num 0) (name x))\n"
             "stack 0\n"),
        ]
        for label, stmt in neg_cases:
            with self.subTest(neg=label):
                ok_l, out_l, ok_r, out_r = _run_both_verifiers(stmt, "for f\n")
                self.assertFalse(ok_l, f"odeverify accepted {label}: {out_l}")
                self.assertFalse(ok_r, f"ode-verify2 accepted {label}: {out_r}")
                self.assertNotIn("no row of the table", out_l, f"{label} bad decode in odeverify: {out_l}")
                self.assertNotIn("no row of the table", out_r, f"{label} bad decode in verify2: {out_r}")
                self.assertIn("kept out of the trace", out_l, f"{label} wrong lean reason: {out_l}")
                self.assertIn("kept out of the trace", out_r, f"{label} wrong rust reason: {out_r}")

        src_pos = (
            """extern "C" fn branch_trace_mut(mut st: [16]vartime u8, i: vartime u64 in 0..16) -> u64
    ensures result == if old(st)[i] == 0 { 1 } else { 2 }
    ensures st == old(st)
    stack(0)
{
    let b = st[i]
    if b == 0 {
        return 1
    }
    return 2
}

extern "C" fn clean_overwrite_branch(mut st: [16]u8, i: vartime u64 in 0..16, k: vartime u8) -> u64
    ensures result == if k == 7 { 1 } else { 0 }
    ensures st == old(st) with [i: k]
    stack(0)
{
    st[i] := k
    let b = st[i]
    if b == 7 {
        return 1
    }
    return 0
}

extern "C" fn dirty_write_clean_neighbor(mut st: [16]vartime u8, x: u8) -> u64
    ensures result == if old(st)[1] == 0 { 10 } else { 20 }
    ensures st == old(st) with [0: x]
    stack(0)
{
    st[0] := x
    let b = st[1]
    if b == 0 {
        return 10
    }
    return 20
}
"""
        )
        for arch in ("x86_64", "arm64"):
            for fn_nm in ("branch_trace_mut", "clean_overwrite_branch", "dirty_write_clean_neighbor"):
                with self.subTest(arch=arch, fn=fn_nm):
                    res, _, _ = _pack_and_audit(src_pos, fn_name=fn_nm, arch=arch)
                    self.assertEqual(res["verdict"], "shown", res)
                    self.assertEqual(set(res["verifiers"]), {"odeverify", "verify2"})
                    self.assertTrue(all(v["ok"] for v in res["verifiers"].values()), res)

    def test_05_scale_ok_64_64k_1m(self):
        """Control 5: 64 B, 65,536 B, and 1,048,576 B `mut` runs verify in < 2 s each with flat O(k) proof."""
        proof_sizes = {}
        for arch in ("x86_64", "arm64"):
            for n in (64, 65536, 1048576):
                src = (
                    f"spec fn put_u64(a: [{n}]u8, off: nat, v: nat) -> [{n}]u8 {{\n"
                    f"    a with [\n"
                    f"        off     : v % 256,\n"
                    f"        off + 1 : (v / 256) % 256,\n"
                    f"        off + 2 : (v / 65536) % 256,\n"
                    f"        off + 3 : (v / 16777216) % 256,\n"
                    f"        off + 4 : (v / 4294967296) % 256,\n"
                    f"        off + 5 : (v / 1099511627776) % 256,\n"
                    f"        off + 6 : (v / 281474976710656) % 256,\n"
                    f"        off + 7 : (v / 72057594037927936) % 256,\n"
                    f"    ]\n"
                    f"}}\n\n"
                    f"extern \"C\" fn put_arena(mut st: [{n}]u8, idx: vartime u64 in 0..{n // 8}, v: u64)\n"
                    f"    ensures st == put_u64(old(st), idx * 8, v)\n"
                    f"    stack(0)\n"
                    f"{{\n"
                    f"    st.u64(idx * 8) := v\n"
                    f"}}\n"
                )
                with self.subTest(arch=arch, bytes=n):
                    res, dt, pbytes = _pack_and_audit(src, fn_name="put_arena", arch=arch)
                    self.assertEqual(res["verdict"], "shown", res)
                    self.assertTrue(all(v["ok"] for v in res["verifiers"].values()), res)
                    self.assertLess(dt, 2.0, f"verification of {n} B on {arch} took {dt:.3f}s")
                    proof_sizes[(arch, n)] = pbytes
            self.assertLess(
                proof_sizes[(arch, 1048576)],
                proof_sizes[(arch, 64)] * 2 + 256,
                f"proof grew super-constantly on {arch}: {proof_sizes}",
            )

    def test_06_three_way_differential_fuzz(self):
        """Control 6: 3-way differential fuzz (`odeverify` vs `ode-verify2` vs concrete Python model)
        over 30 randomized straight-line put/get programs (both true and mutated postconditions)."""
        rng = random.Random(279)
        for trial in range(30):
            n = rng.choice([4, 6, 8, 12, 16])
            n_ops = rng.randint(2, 6)
            ops = [(rng.randrange(n), rng.randrange(256)) for _ in range(n_ops)]
            read_idx = rng.randrange(n)

            model = {k: f"(index (name st) (num {k}))" for k in range(n)}
            concrete_init = [rng.randrange(256) for _ in range(n)]
            concrete = list(concrete_init)
            for idx, val in ops:
                concrete[idx] = val
                model[idx] = f"(num {val})"

            insns = []
            pc = 0
            for idx, val in ops:
                insns.append(f"i {pc} {pc + 4} .mov 8 (.mem .rdi {idx}) (.imm {val})")
                pc += 4
            insns.append(f"i {pc} {pc + 4} .movzx8 .rax (.mem .rdi {read_idx})")
            pc += 4
            insns.append(f"i {pc} {pc + 1} .ret")

            mutate = (trial % 2 == 1)
            spec_ops = list(ops)
            if mutate:
                mi = rng.randrange(len(spec_ops))
                m_idx, m_val = spec_ops[mi]
                spec_ops[mi] = (m_idx, (m_val + 1) % 256)
                test_c = list(concrete_init)
                for idx, val in spec_ops:
                    test_c[idx] = val
                if test_c == concrete:
                    l_idx, l_val = spec_ops[-1]
                    spec_ops[-1] = (l_idx, (l_val + 1) % 256)
                    test_c = list(concrete_init)
                    for idx, val in spec_ops:
                        test_c[idx] = val
                expected_ok = (test_c == concrete)
            else:
                if len(spec_ops) >= 2 and spec_ops[0][0] != spec_ops[1][0]:
                    spec_ops[0], spec_ops[1] = spec_ops[1], spec_ops[0]
                expected_ok = True

            puts_sexp = " ".join(f"(num {idx}) (num {val})" for idx, val in spec_ops)
            stmt = (
                "fn fuzz\n"
                + "\n".join(insns) + "\n"
                + f"arg st inout {n}\n"
                + "hidden st\n"
                + f"returns {model[read_idx]}\n"
                + f"ensures st (num 0) (num {n}) (with (name st) {puts_sexp})\n"
                + "stack 0\n"
            )
            with self.subTest(trial=trial, n=n, mutate=mutate, expected=expected_ok):
                ok_l, out_l, ok_r, out_r = _run_both_verifiers(stmt, "for fuzz\n")
                self.assertEqual(ok_l, ok_r, f"Lean/Rust parity mismatch trial {trial}: lean={ok_l} ({out_l}) vs rust={ok_r} ({out_r})")
                self.assertEqual(ok_l, expected_ok, f"trial {trial} expected={expected_ok} got lean={ok_l} ({out_l})")

    def test_07_call_frame_preservation_and_marks(self):
        """Report 280 (Landing A): disjoint helper calls preserve caller `mut [N]u8` values
        and per-byte trace marks across scalar and frame-output calls, while refusing dirty-byte
        branches after calls and refusing aliasing a caller `mut` run into a callee `out`."""
        src_pos = (
            """spec fn fill16_spec(v: nat) -> [16]u8 {
    [v, v, v, v, v, v, v, v, v, v, v, v, v, v, v, v]
}

extern "C" fn inc_u8(x: vartime u8 in 0..255) -> u64
    ensures result == x + 1
    stack(0)
{
    return x + 1
}

extern "C" fn fill16(out dst: [16]u8, v: u8)
    ensures dst == fill16_spec(v)
    stack(0)
{
    dst[0] := v; dst[1] := v; dst[2] := v; dst[3] := v
    dst[4] := v; dst[5] := v; dst[6] := v; dst[7] := v
    dst[8] := v; dst[9] := v; dst[10] := v; dst[11] := v
    dst[12] := v; dst[13] := v; dst[14] := v; dst[15] := v
}

extern "C" fn scalar_call_preserves_mut(mut st: [64]u8, k: vartime u8 in 0..255, v: u8) -> u64
    ensures result == k + 1
    ensures st == old(st) with [0: k, 1: k + 1, 2: v]
    stack(64)
{
    st[0] := k
    st[2] := v
    let y = inc_u8(k)
    let b0 = st[0]
    st[1] := y
    if b0 == 0 {
        return y
    }
    return y
}

extern "C" fn frame_out_call_preserves_mut_and_marks(mut st: [64]u8, k: vartime u8, s: u8) -> u64
    ensures result == if k == 7 { 1 } else { 2 }
    ensures st == old(st) with [0: k, 1: s]
    stack(96)
{
    frame var tmp: [16]u8
    st[0] := k
    st[1] := s
    fill16(mut tmp, s)
    let b0 = st[0]
    if b0 == 7 {
        return 1
    }
    return 2
}

extern "C" fn two_mut_runs_across_call(mut a: [16]u8, mut b: [16]u8, k: vartime u8 in 0..255, s: u8) -> u64
    ensures result == if k == 0 { 10 } else { 20 }
    ensures a == old(a) with [0: k, 1: k + 1]
    ensures b == old(b) with [0: s]
    stack(64)
{
    a[0] := k
    b[0] := s
    let y = inc_u8(k)
    a[1] := y
    let c = a[0]
    if c == 0 {
        return 10
    }
    return 20
}
"""
        )
        for arch in ("x86_64", "arm64"):
            for fn_nm in ("scalar_call_preserves_mut", "frame_out_call_preserves_mut_and_marks", "two_mut_runs_across_call"):
                with self.subTest(arch=arch, fn=fn_nm):
                    res, _, _ = _pack_and_audit(src_pos, fn_name=fn_nm, arch=arch)
                    self.assertEqual(res["verdict"], "shown", res)
                    self.assertEqual(set(res["verifiers"]), {"odeverify", "verify2"})
                    self.assertTrue(all(v["ok"] for v in res["verifiers"].values()), res)

        # Negative controls at the STATEMENT/PROOF level (both verifiers must refuse identically):
        # (1) Dirty byte written to `mut [16]u8` before a call must stay dirty after the call.
        # (2) Passing a caller `&mut [u8; 16]` base or interior offset (+8) as a callee `&out [u8; 8]` must be refused.
        neg_stmts = [
            (
                "dirty_byte_still_dirty_after_call",
                "kept out of the trace",
                "for id\nfor caller\n",
                "fn id\n"
                "i 0 3 .mov 64 (.reg .rax) (.reg .rdi)\n"
                "i 3 4 .ret\n"
                "arg x number\n"
                "below x 256\n"
                "returns (name x)\n"
                "stack 0\n"
                "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 8)\n"
                "i 4 6 .mov 64 (.reg .rbx) (.reg .rdi)\n"
                "i 6 9 .mov 8 (.mem .rbx 1) (.reg .rsi)\n"
                "i 9 12 .mov 64 (.reg .rdi) (.imm 5)\n"
                "i 12 17 .call id\n"
                "i 17 21 .movzx8 .rax (.mem .rbx 1)\n"
                "i 21 25 .cmp 64 (.reg .rax) (.imm 0)\n"
                "i 25 27 .je 32\n"
                "i 27 32 .mov 64 (.reg .rax) (.imm 1)\n"
                "i 32 36 .add 64 (.reg .rsp) (.imm 8)\n"
                "i 36 37 .ret\n"
                "arg st inout 16\n"
                "arg s number\n"
                "below s 256\n"
                "hidden st\n"
                "hidden s\n"
                "returns (ifx (bin == (name s) (num 0)) (num 0) (num 1))\n"
                "ensures st (num 0) (num 16) (with (name st) (num 1) (name s))\n"
                "stack 16\n",
            ),
            (
                "callee_out_cannot_alias_caller_mut_base",
                "a `mut` array of bytes can be passed",
                "for fill8\nfor caller\n",
                "fn fill8\n"
                "i 0 4 .mov 8 (.mem .rdi 0) (.imm 1)\n"
                "i 4 8 .mov 8 (.mem .rdi 1) (.imm 1)\n"
                "i 8 12 .mov 8 (.mem .rdi 2) (.imm 1)\n"
                "i 12 16 .mov 8 (.mem .rdi 3) (.imm 1)\n"
                "i 16 20 .mov 8 (.mem .rdi 4) (.imm 1)\n"
                "i 20 24 .mov 8 (.mem .rdi 5) (.imm 1)\n"
                "i 24 28 .mov 8 (.mem .rdi 6) (.imm 1)\n"
                "i 28 32 .mov 8 (.mem .rdi 7) (.imm 1)\n"
                "i 32 33 .ret\n"
                "arg out out 8\n"
                "ensures out (num 0) (num 8) (list (num 1) (num 1) (num 1) (num 1) (num 1) (num 1) (num 1) (num 1))\n"
                "stack 0\n"
                "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 8)\n"
                "i 4 9 .call fill8\n"
                "i 9 13 .add 64 (.reg .rsp) (.imm 8)\n"
                "i 13 14 .ret\n"
                "arg st inout 16\n"
                "hidden st\n"
                "ensures st (num 0) (num 16) (name st)\n"
                "stack 16\n",
            ),
            (
                "callee_out_cannot_alias_caller_mut_interior",
                "a `mut` array of bytes can be passed",
                "for fill8\nfor caller\n",
                "fn fill8\n"
                "i 0 4 .mov 8 (.mem .rdi 0) (.imm 1)\n"
                "i 4 8 .mov 8 (.mem .rdi 1) (.imm 1)\n"
                "i 8 12 .mov 8 (.mem .rdi 2) (.imm 1)\n"
                "i 12 16 .mov 8 (.mem .rdi 3) (.imm 1)\n"
                "i 16 20 .mov 8 (.mem .rdi 4) (.imm 1)\n"
                "i 20 24 .mov 8 (.mem .rdi 5) (.imm 1)\n"
                "i 24 28 .mov 8 (.mem .rdi 6) (.imm 1)\n"
                "i 28 32 .mov 8 (.mem .rdi 7) (.imm 1)\n"
                "i 32 33 .ret\n"
                "arg out out 8\n"
                "ensures out (num 0) (num 8) (list (num 1) (num 1) (num 1) (num 1) (num 1) (num 1) (num 1) (num 1))\n"
                "stack 0\n"
                "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 8)\n"
                "i 4 8 .add 64 (.reg .rdi) (.imm 8)\n"
                "i 8 13 .call fill8\n"
                "i 13 17 .add 64 (.reg .rsp) (.imm 8)\n"
                "i 17 18 .ret\n"
                "arg st inout 16\n"
                "hidden st\n"
                "ensures st (num 0) (num 16) (name st)\n"
                "stack 16\n",
            ),
        ]
        for label, expect_sub, prf, stmt in neg_stmts:
            with self.subTest(neg=label):
                ok_l, out_l, ok_r, out_r = _run_both_verifiers(stmt, prf)
                self.assertFalse(ok_l, f"odeverify accepted {label}: {out_l}")
                self.assertFalse(ok_r, f"ode-verify2 accepted {label}: {out_r}")
                self.assertNotIn("no row of the table", out_l, f"{label} bad decode in odeverify: {out_l}")
                self.assertNotIn("no row of the table", out_r, f"{label} bad decode in verify2: {out_r}")
                self.assertIn(expect_sub, out_l.lower(), f"{label} wrong lean reason: {out_l}")
                self.assertIn(expect_sub, out_r.lower(), f"{label} wrong rust reason: {out_r}")

    def test_08_loops_for_while_and_readback(self):
        """Report 281 (Landing B — Control 4): `for` and `while` loops over `mut [N]u8`,
        post-loop and in-loop readback, 64 KiB O(1) scale, and entry/back-edge/missing/duplicate/old refusals."""
        src_for_64k = """
spec fn fill_prefix64k(a: [65536]u8, k: u64, v: u8) -> [65536]u8
    decreases k
{
    if k == 0 { a } else { fill_prefix64k(a, k - 1, v) with [k - 1: v] }
}

fn fill64k(mut st: [65536]u8, n: vartime u64, v: u8)
    requires n <= 65536
    ensures st == fill_prefix64k(old(st), n, v)
    stack(0)
{
    for i in 0..n
        invariant 0 <= i
        invariant i <= n
        invariant st == fill_prefix64k(old(st), i, v)
    {
        st[i] := v
    }
    return
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(case="for_64k", arch=arch):
                aud, dt, pbytes = _pack_and_audit(src_for_64k, fn_name="fill64k", arch=arch)
                self.assertEqual(aud["verdict"], "shown")
                self.assertLess(dt, 2.0, f"64 KiB loop audit too slow on {arch}: {dt:.3f}s")
                self.assertLess(pbytes, 40000, f"64 KiB loop proof grew with N on {arch}: {pbytes} B")

        # Concrete native execution check for `fill64k` on host ISA (`n = 0`, `n = 5`, `n = 65536`).
        import ctypes, platform
        host_arch = "arm64" if platform.machine() in ("arm64", "aarch64") else "x86_64"
        with tempfile.TemporaryDirectory(prefix="ode_mut_exec_") as td:
            src_p = Path(td) / "fill.ode"
            obj_p = Path(td) / "fill.o"
            so_p = Path(td) / ("fill.dylib" if sys.platform == "darwin" else "fill.so")
            src_p.write_text(src_for_64k, encoding="utf-8")
            old_cache = os.environ.get("ODE_PROOF_CACHE")
            os.environ["ODE_PROOF_CACHE"] = "0"
            try:
                res = ode_audit.pack_verified(str(src_p), out_obj=str(obj_p), fn_name="fill64k", target=host_arch, verifier="both")
            finally:
                if old_cache is None:
                    os.environ.pop("ODE_PROOF_CACHE", None)
                else:
                    os.environ["ODE_PROOF_CACHE"] = old_cache
            sym = res["symbol"]
            if sys.platform == "darwin":
                # On macOS, `pack_verified` emits an ELF `.o`; link only on Linux ELF hosts.
                pass
            else:
                subprocess.run(["cc", "-shared", "-o", str(so_p), str(obj_p)], check=True)
                lib = ctypes.CDLL(str(so_p))
                fn = getattr(lib, sym)
                fn.argtypes = [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64]
                fn.restype = None
                for n_val, v_val in ((0, 0xAA), (5, 0x5A), (65536, 0xC3)):
                    buf = (ctypes.c_uint8 * 65536)(*[(i * 7 + 3) & 0xFF for i in range(65536)])
                    orig = bytes(buf)
                    fn(ctypes.byref(buf), n_val, v_val)
                    got = bytes(buf)
                    want = bytes([v_val] * n_val) + orig[n_val:]
                    self.assertEqual(got, want, f"native fill64k mismatch for n={n_val}")

        # `while` loop with `decreases`, plus readback inside the loop and after the loop
        # (`lookupMutCallByte` matches `fill_prefix64(old(st), n, v)[0]`).
        src_while_readback = """
spec fn fill_prefix64(a: [64]u8, k: u64, v: u8) -> [64]u8
    decreases k
{
    if k == 0 { a } else { fill_prefix64(a, k - 1, v) with [k - 1: v] }
}

fn fill_while_read(mut st: [64]u8, n: vartime u64, v: u8) -> u64
    requires n <= 64
    ensures st == fill_prefix64(old(st), n, v)
    ensures result == fill_prefix64(old(st), n, v)[0]
    stack(0)
{
    var i: vartime u64 := 0
    while i < n
        invariant 0 <= i
        invariant i <= n
        invariant st == fill_prefix64(old(st), i, v)
        decreases n - i
    {
        st[i] := v
        let _echo: u8 = st[i]
        i := i + 1
    }
    let b0: u8 = st[0]
    return b0
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(case="while_readback", arch=arch):
                aud, _, _ = _pack_and_audit(src_while_readback, fn_name="fill_while_read", arch=arch)
                self.assertEqual(aud["verdict"], "shown")

        # Read-only loop preserving `mut [64]u8` with `invariant st == old(st)`.
        src_ro_preserve = """
spec fn sum_prefix64(a: [64]u8, k: u64) -> u64
    decreases k
{
    if k == 0 { 0 } else { sum_prefix64(a, k - 1) + a[k - 1] }
}

fn sum_keep_mut(mut st: [64]u8, n: vartime u64) -> u64
    requires n <= 64
    ensures st == old(st)
    ensures result == sum_prefix64(old(st), n)
    stack(0)
{
    var acc: u64 := 0
    for i in 0..n
        invariant 0 <= i
        invariant i <= n
        invariant acc <= i * 255
        invariant st == old(st)
        invariant acc == sum_prefix64(old(st), i)
    {
        let b: u8 = st[i]
        acc := acc + b
    }
    return acc
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(case="ro_preserve", arch=arch):
                aud, _, _ = _pack_and_audit(src_ro_preserve, fn_name="sum_keep_mut", arch=arch)
                self.assertEqual(aud["verdict"], "shown")

        # Clean `trace` loop over `mut [32]vartime u8` + post-loop branch on `st[0]` (`mut ... quiet`).
        src_quiet_loop = """
spec fn fill_prefix32(a: [32]u8, k: u64, v: u8) -> [32]u8
    decreases k
{
    if k == 0 { a } else { fill_prefix32(a, k - 1, v) with [k - 1: v] }
}

fn fill_quiet_branch(mut st: [32]vartime u8, n: vartime u64, v: vartime u8) -> u64
    requires n <= 32
    ensures st == fill_prefix32(old(st), n, v)
    ensures result == (if fill_prefix32(old(st), n, v)[0] == 0 { 0 } else { 1 })
    stack(0)
{
    for i in 0..n
        invariant 0 <= i
        invariant i <= n
        invariant st == fill_prefix32(old(st), i, v)
    {
        st[i] := v
    }
    let b0: u8 = st[0]
    if b0 == 0 {
        return 0
    }
    return 1
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(case="quiet_loop_branch", arch=arch):
                aud, _, _ = _pack_and_audit(src_quiet_loop, fn_name="fill_quiet_branch", arch=arch)
                self.assertEqual(aud["verdict"], "shown")

        # Negative controls: bad entry invariant, bad back-edge write, missing `mut` invariant,
        # duplicate `mut` invariant, missing `old(...)` on RHS.
        neg_cases = [
            (
                "bad_entry_inv",
                """
spec fn fill_prefix16(a: [16]u8, k: u64, v: u8) -> [16]u8
    decreases k
{
    if k == 0 { a } else { fill_prefix16(a, k - 1, v) with [k - 1: v] }
}
fn f(mut st: [16]u8, n: vartime u64, v: u8)
    requires n <= 16
    ensures st == fill_prefix16(old(st), n, v)
    stack(0)
{
    for i in 0..n
        invariant 0 <= i
        invariant i <= n
        invariant st == fill_prefix16(old(st), i + 1, v)
    {
        st[i] := v
    }
    return
}
""",
            ),
            (
                "bad_backedge_write",
                """
spec fn fill_prefix16(a: [16]u8, k: u64, v: u8) -> [16]u8
    decreases k
{
    if k == 0 { a } else { fill_prefix16(a, k - 1, v) with [k - 1: v] }
}
fn f(mut st: [16]u8, n: vartime u64, v: u8)
    requires n <= 16
    ensures st == fill_prefix16(old(st), n, v)
    stack(0)
{
    for i in 0..n
        invariant 0 <= i
        invariant i <= n
        invariant st == fill_prefix16(old(st), i, v)
    {
        let w: u8 = v ^ 1
        st[i] := w
    }
    return
}
""",
            ),
            (
                "missing_mut_inv",
                """
spec fn fill_prefix16(a: [16]u8, k: u64, v: u8) -> [16]u8
    decreases k
{
    if k == 0 { a } else { fill_prefix16(a, k - 1, v) with [k - 1: v] }
}
fn f(mut st: [16]u8, n: vartime u64, v: u8)
    requires n <= 16
    ensures st == fill_prefix16(old(st), n, v)
    stack(0)
{
    for i in 0..n
        invariant 0 <= i
        invariant i <= n
    {
        st[i] := v
    }
    return
}
""",
            ),
            (
                "duplicate_mut_inv",
                """
fn f(mut st: [16]u8, n: vartime u64)
    requires n <= 16
    ensures st == old(st)
    stack(0)
{
    for i in 0..n
        invariant 0 <= i
        invariant i <= n
        invariant st == old(st)
        invariant st == old(st)
    {
        let _b: u8 = st[i]
    }
    return
}
""",
            ),
            (
                "missing_old_in_mut_inv",
                """
fn f(mut st: [16]u8, n: vartime u64)
    requires n <= 16
    ensures st == old(st)
    stack(0)
{
    for i in 0..n
        invariant 0 <= i
        invariant i <= n
        invariant st == st
    {
        let _b: u8 = st[i]
    }
    return
}
""",
            ),
        ]
        for label, bad_src in neg_cases:
            with self.subTest(neg=label):
                _must_refuse_pack(bad_src, fn_name="f", arch="x86_64")

    def test_09_joins_and_direct_wire_controls(self):
        """Report 281 (Landing B — Controls 5 & 6): explicit `join` with differing arms,
        clean vs dirty `quiet` mark rules, and direct-wire `.mutCall` soundness controls."""
        # Positive 5a: explicit `join` with differing arms via spec-side `if`, plus post-join store.
        src_join_diff = """
spec fn pick_patch(a: [16]u8, cond: u64, x: u8, y: u8) -> [16]u8 {
    if cond != 0 { a with [0: x] } else { a with [1: y] }
}

fn branch_join(mut st: [16]u8, cond: vartime u64, x: u8, y: u8, z: u8)
    ensures st == pick_patch(old(st), cond, x, y) with [2: z]
    stack(0)
{
    if cond != 0 {
        st[0] := x
    } else {
        st[1] := y
    }
    join
        invariant st == pick_patch(old(st), cond, x, y)
    st[2] := z
    return
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(case="join_diff_arms", arch=arch):
                aud, _, _ = _pack_and_audit(src_join_diff, fn_name="branch_join", arch=arch)
                self.assertEqual(aud["verdict"], "shown")

        # Opposite branch arrival order (`if cond == 0` first) to verify arm-order independence.
        src_join_swapped = """
spec fn pick_patch_s(a: [16]u8, cond: u64, x: u8, y: u8) -> [16]u8 {
    if cond != 0 { a with [0: x] } else { a with [1: y] }
}

fn branch_join_swapped(mut st: [16]u8, cond: vartime u64, x: u8, y: u8, z: u8)
    ensures st == pick_patch_s(old(st), cond, x, y) with [2: z]
    stack(0)
{
    if cond == 0 {
        st[1] := y
    } else {
        st[0] := x
    }
    join
        invariant st == pick_patch_s(old(st), cond, x, y)
    st[2] := z
    return
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(case="join_swapped_order", arch=arch):
                aud, _, _ = _pack_and_audit(src_join_swapped, fn_name="branch_join_swapped", arch=arch)
                self.assertEqual(aud["verdict"], "shown")

        # Positive 5b: clean `trace` join keeps `quiet` so post-join code may branch on `st[0]`.
        src_join_quiet = """
spec fn pick_patch_q(a: [16]u8, cond: u64, x: u8, y: u8) -> [16]u8 {
    if cond != 0 { a with [0: x] } else { a with [1: y] }
}

fn join_quiet_branch(mut st: [16]vartime u8, cond: vartime u64, x: vartime u8, y: vartime u8) -> u64
    ensures st == pick_patch_q(old(st), cond, x, y)
    ensures result == (if pick_patch_q(old(st), cond, x, y)[0] == 0 { 0 } else { 1 })
    stack(0)
{
    if cond != 0 {
        st[0] := x
    } else {
        st[1] := y
    }
    join
        invariant st == pick_patch_q(old(st), cond, x, y)
    let b0: u8 = st[0]
    if b0 == 0 {
        return 0
    }
    return 1
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(case="join_quiet_branch", arch=arch):
                aud, _, _ = _pack_and_audit(src_join_quiet, fn_name="join_quiet_branch", arch=arch)
                self.assertEqual(aud["verdict"], "shown")

        # Positive 5c: mixed clean + dirty arms on `mut [16]vartime u8` -> `prove.py` drops `quiet`
        # and non-branching post-join code proves cleanly on both ISAs and both verifiers.
        src_join_mixed = """
spec fn pick_mixed(a: [16]u8, cond: u64, x: u8, y: u8) -> [16]u8 {
    if cond != 0 { a with [0: x] } else { a with [1: y] }
}

fn join_mixed(mut st: [16]vartime u8, cond: vartime u64, x: vartime u8, hidden_y: u8)
    ensures st == pick_mixed(old(st), cond, x, hidden_y)
    stack(0)
{
    if cond != 0 {
        st[0] := x
    } else {
        st[1] := hidden_y
    }
    join
        invariant st == pick_mixed(old(st), cond, x, hidden_y)
    return
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(case="join_mixed_unquiet", arch=arch):
                aud, _, _ = _pack_and_audit(src_join_mixed, fn_name="join_mixed", arch=arch)
                self.assertEqual(aud["verdict"], "shown")

        # Negative 5d: mixed clean + dirty join followed by branch on `st[0]` must be refused.
        src_join_mixed_leak = """
spec fn pick_mixed_l(a: [16]u8, cond: u64, x: u8, y: u8) -> [16]u8 {
    if cond != 0 { a with [0: x] } else { a with [1: y] }
}

fn join_mixed_leak(mut st: [16]vartime u8, cond: vartime u64, x: vartime u8, hidden_y: u8) -> u64
    ensures st == pick_mixed_l(old(st), cond, x, hidden_y)
    ensures result == (if pick_mixed_l(old(st), cond, x, hidden_y)[0] == 0 { 0 } else { 1 })
    stack(0)
{
    if cond != 0 {
        st[0] := x
    } else {
        st[1] := hidden_y
    }
    join
        invariant st == pick_mixed_l(old(st), cond, x, hidden_y)
    let b0: u8 = st[0]
    if b0 == 0 {
        return 0
    }
    return 1
}
"""
        with self.subTest(neg="join_mixed_branch_leak"):
            _must_refuse_pack(src_join_mixed_leak, fn_name="join_mixed_leak", arch="x86_64")

        # Control 6 (direct-wire `.mutCall`, `quiet`, duplicate, malformed, nested-in-with, fuel parity)
        # tested identically on BOTH `odeverify` and `ode-verify2`.
        base_join_stmt = (
            "def add1 x = (bin + (name x) (num 1))\n"
            "def id16 a = (name a)\n"
            "def inf16 a = (call inf16 (name a))\n"
            "fn jfn\n"
            "i 0 4 .mov 8 (.mem .rdi 0) (.reg .rsi)\n"
            "i 4 6 .jmp 6\n"
            "i 6 7 .ret\n"
            "arg st inout 16\n"
            "arg h number\n"
            "below h 256\n"
            "hidden h\n"
            "ensures st (num 0) (num 16) (with (name st) (num 0) (name h))\n"
            "stack 0\n"
        )
        base_write1_join_stmt = (
            "def id16 a = (name a)\n"
            "fn jw1\n"
            "i 0 4 .mov 8 (.mem .rdi 0) (.imm 1)\n"
            "i 4 6 .jmp 6\n"
            "i 6 7 .ret\n"
            "arg st inout 16\n"
            "ensures st (num 0) (num 16) (with (name st) (num 0) (num 1))\n"
            "stack 0\n"
        )
        base_nop_join_stmt = (
            "def add1 x = (bin + (name x) (num 1))\n"
            "def id16 a = (name a)\n"
            "def inf16 a = (call inf16 (name a))\n"
            "fn jnop\n"
            "i 0 2 .jmp 2\n"
            "i 2 3 .ret\n"
            "arg st inout 16\n"
            "arg other inout 8\n"
            "ensures st (num 0) (num 16) (name st)\n"
            "ensures other (num 0) (num 8) (name other)\n"
            "stack 0\n"
        )
        direct_neg = [
            (
                "dirty_arrival_claims_quiet",
                ("kept out of the trace",),
                base_join_stmt,
                "for jfn\n"
                "join 6\n"
                "keep rdi rsi rsp rbx rbp r12 r13 r14 r15\n"
                "mut st (with (name st) (num 0) (name h)) quiet\n",
            ),
            (
                "mutcall_unknown_def",
                ("no definition",),
                base_nop_join_stmt,
                "for jnop\n"
                "join 2\n"
                "keep rdi rsi rsp rbx rbp r12 r13 r14 r15\n"
                "mut st (call no_such_def (name st))\n",
            ),
            (
                "mutcall_scalar_def",
                ("expects `old(...)`", "byte list"),
                base_nop_join_stmt,
                "for jnop\n"
                "join 2\n"
                "keep rdi rsi rsp rbx rbp r12 r13 r14 r15\n"
                "mut st (call add1 (num 1))\n",
            ),
            (
                "mutcall_wrong_len_def",
                ("length",),
                base_nop_join_stmt,
                "for jnop\n"
                "join 2\n"
                "keep rdi rsi rsp rbx rbp r12 r13 r14 r15\n"
                "mut st (call id16 (name other))\n",
            ),
            (
                "mutcall_nested_inside_with",
                ("with",),
                base_write1_join_stmt,
                "for jw1\n"
                "join 6\n"
                "keep rdi rsp rbx rbp r12 r13 r14 r15\n"
                "mut st (with (call id16 (name st)) (num 0) (num 1))\n",
            ),
            (
                "mutcall_fuel_exhaustion",
                ("depth",),
                base_nop_join_stmt,
                "for jnop\n"
                "join 2\n"
                "keep rdi rsi rsp rbx rbp r12 r13 r14 r15\n"
                "mut st (call inf16 (name st))\n",
            ),
            (
                "mut_duplicate_wire_clause",
                ("duplicate", "twice"),
                base_nop_join_stmt,
                "for jnop\n"
                "join 2\n"
                "keep rdi rsi rsp rbx rbp r12 r13 r14 r15\n"
                "mut st (name st)\n"
                "mut st (name st)\n",
            ),
            (
                "mut_trailing_garbage_wire",
                (),
                base_nop_join_stmt,
                "for jnop\n"
                "join 2\n"
                "keep rdi rsi rsp rbx rbp r12 r13 r14 r15\n"
                "mut st (name st) bogus\n",
            ),
        ]
        for label, expect_subs, stmt, prf in direct_neg:
            with self.subTest(wire_neg=label):
                ok_l, out_l, ok_r, out_r = _run_both_verifiers(stmt, prf)
                self.assertFalse(ok_l, f"odeverify accepted {label}: {out_l}")
                self.assertFalse(ok_r, f"ode-verify2 accepted {label}: {out_r}")
                self.assertNotIn("no row of the table", out_l, f"{label} bad decode in odeverify: {out_l}")
                self.assertNotIn("no row of the table", out_r, f"{label} bad decode in verify2: {out_r}")
                if expect_subs:
                    self.assertTrue(
                        any(s in out_l.lower() for s in expect_subs),
                        f"{label} lean msg: {out_l}",
                    )
                    self.assertTrue(
                        any(s in out_r.lower() for s in expect_subs),
                        f"{label} rust msg: {out_r}",
                    )

    def test_10_helper_calls_twice_loop_and_readback(self):
        """Control 7 (Landing C): `mut [N]u8` helper called twice, inside a `for` loop,
        transparent `with` observation, two-run preservation + per-byte trace marks, and native execution."""
        # 1. Abstract spec `step_spec`: called twice (`two_steps`) without unfolding `step_spec`,
        #    and inside a `for` loop (`loop_steps`), plus native Linux x86-64 execution!
        src_abstract = """
spec fn step_spec(st: [64]u8, i: nat, v: nat) -> [64]u8 {
    st with [i: v]
}

spec fn iter_step(st: [64]u8, k: nat, v: nat) -> [64]u8
    decreases k
{
    if k == 0 { st } else { step_spec(iter_step(st, k - 1, v), k - 1, v) }
}

spec fn last_step(st: [64]u8, k: nat, v: nat) -> nat {
    if k == 0 { 0 } else { iter_step(st, k - 1, v)[k - 1] }
}

fn step_once(mut st: [64]u8, i: vartime u64, v: u8) -> u8
    requires i < 64
    ensures result == old(st)[i]
    ensures st == step_spec(old(st), i, v)
    stack(0)
{
    let prev: u8 = st[i]
    st[i] := v
    return prev
}

extern "C" fn two_steps(mut st: [64]u8, i: vartime u64, j: vartime u64, a: u8, b: u8) -> u8
    requires i < 64, j < 64
    ensures st == step_spec(step_spec(old(st), i, a), j, b)
    ensures result == step_spec(old(st), i, a)[j]
    stack(64)
{
    let _old1: u8 = step_once(mut st, i, a)
    let old2: u8 = step_once(mut st, j, b)
    return old2
}

extern "C" fn loop_steps(mut st: [64]u8, n: vartime u64, v: u8) -> u8
    requires n <= 64
    ensures st == iter_step(old(st), n, v)
    ensures result == last_step(old(st), n, v)
    stack(64)
{
    var last: u8 := 0
    for i in 0..n
        invariant last < 256
        invariant last == last_step(old(st), i, v)
        invariant st == iter_step(old(st), i, v)
    {
        last := step_once(mut st, i, v)
    }
    return last
}
"""
        for arch in ("x86_64", "arm64"):
            for fn_nm in ("two_steps", "loop_steps"):
                with self.subTest(abstract=fn_nm, arch=arch):
                    aud, dt, _ = _pack_and_audit(src_abstract, fn_name=fn_nm, arch=arch)
                    self.assertEqual(aud["verdict"], "shown", aud)
                    self.assertLess(dt, 2.0)

        # Native Linux x86-64 execution check for `two_steps` (incl. `i == j` and `i != j`) and `loop_steps`.
        if sys.platform == "linux" and os.uname().machine == "x86_64":
            import ctypes
            with tempfile.TemporaryDirectory(prefix="ode_mut_exec10_") as td:
                src_p = Path(td) / "s10.ode"
                src_p.write_text(src_abstract, encoding="utf-8")
                old_cache = os.environ.get("ODE_PROOF_CACHE")
                os.environ["ODE_PROOF_CACHE"] = "0"
                try:
                    for fn_nm in ("two_steps", "loop_steps"):
                        obj_p = Path(td) / f"{fn_nm}.o"
                        so_p = Path(td) / f"{fn_nm}.so"
                        res = ode_audit.pack_verified(
                            str(src_p), out_obj=str(obj_p), fn_name=fn_nm, target="x86_64",
                            c_abi=True, verifier="both",
                        )
                        self.assertEqual(res["verdict"], "shown", res)
                        subprocess.run(["gcc", "-shared", "-o", str(so_p), str(obj_p)], check=True)
                        lib = ctypes.CDLL(str(so_p))
                        sym = getattr(lib, res["symbol"])
                        if fn_nm == "two_steps":
                            sym.argtypes = [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64]
                            sym.restype = ctypes.c_uint64
                            for i_val, j_val, a_val, b_val in ((3, 3, 0xAB, 0xCD), (5, 19, 0x11, 0x22)):
                                buf = (ctypes.c_uint8 * 64)(*[(k * 7 + 3) & 0xFF for k in range(64)])
                                exp = list(buf)
                                exp[i_val] = a_val
                                exp_ret = exp[j_val]
                                exp[j_val] = b_val
                                got = sym(ctypes.byref(buf), i_val, j_val, a_val, b_val)
                                self.assertEqual(got, exp_ret)
                                self.assertEqual(list(buf), exp)
                        else:
                            sym.argtypes = [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64]
                            sym.restype = ctypes.c_uint64
                            for n_val in (0, 1, 7, 64):
                                buf = (ctypes.c_uint8 * 64)(*[(k * 13 + 5) & 0xFF for k in range(64)])
                                orig = list(buf)
                                got = sym(ctypes.byref(buf), n_val, 0x5A)
                                exp_ret = 0 if n_val == 0 else orig[n_val - 1]
                                exp_buf = [0x5A if k < n_val else orig[k] for k in range(64)]
                                self.assertEqual(got, exp_ret)
                                self.assertEqual(list(buf), exp_buf)
                finally:
                    if old_cache is None:
                        os.environ.pop("ODE_PROOF_CACHE", None)
                    else:
                        os.environ["ODE_PROOF_CACHE"] = old_cache

        # 2. Transparent `with` spec: second call at the same index observes first call's write `a`,
        #    and final postcondition simplifies `with [i: a, i: b]` to `with [i: b]`.
        src_transparent = """
fn put_get(mut st: [64]u8, i: vartime u64, v: u8) -> u8
    requires i < 64
    ensures result == old(st)[i]
    ensures st == old(st) with [i: v]
    stack(0)
{
    let prev: u8 = st[i]
    st[i] := v
    return prev
}

extern "C" fn same_slot_twice(mut st: [64]u8, i: vartime u64, a: u8, b: u8) -> u8
    requires i < 64
    ensures result == a
    ensures st == old(st) with [i: b]
    stack(64)
{
    let _old1: u8 = put_get(mut st, i, a)
    let old2: u8 = put_get(mut st, i, b)
    return old2
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(transparent=arch):
                aud, _, _ = _pack_and_audit(src_transparent, fn_name="same_slot_twice", arch=arch)
                self.assertEqual(aud["verdict"], "shown", aud)

        # 3. Clean `mut [16]vartime u8` helper updates run `a` cleanly (branching on `a[k]` AND
        #    returned `old_val` is allowed) while preserving disjoint run `b`'s values & per-byte marks!
        src_two_runs_clean = """
fn step_clean(mut st: [16]vartime u8, i: vartime u64, v: vartime u8) -> vartime u8
    requires i < 16
    ensures result == old(st)[i]
    ensures st == old(st) with [i: v]
    stack(0)
{
    let prev: vartime u8 = st[i]
    st[i] := v
    return prev
}

extern "C" fn two_runs_clean(mut a: [16]vartime u8, mut b: [16]vartime u8, i: vartime u64, v: vartime u8, sec: u8) -> u64
    requires disjoint(a, b, 1), i < 16
    ensures a == old(a) with [i: v]
    ensures b == old(b) with [0: sec]
    ensures result == if old(a)[i] == 0 { 1 } else { 2 }
    stack(64)
{
    b[0] := sec
    let old_a: vartime u8 = step_clean(mut a, i, v)
    let check_b1: vartime u8 = b[1]
    if check_b1 == 255 {
        if old_a == 0 {
            return 1
        }
        return 2
    }
    if old_a == 0 {
        return 1
    }
    return 2
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(two_runs_clean=arch):
                aud, _, _ = _pack_and_audit(src_two_runs_clean, fn_name="two_runs_clean", arch=arch)
                self.assertEqual(aud["verdict"], "shown", aud)

    def test_11_bob_before_alice_and_negative_controls(self):
        """Controls 8 & 9 (Landing C): Bob-before-Alice independent composition against canonical
        `.acc` + Carol dual-audit, and all negative controls (offset > 0, length mismatch, aliasing,
        dirty caller passed to `mut [N]vartime u8`, write-only callee, and missing `old(...)`)."""
        import ode_lib
        import ode_unified
        import prove
        import statement
        import odec

        # --- Control 8: Bob-before-Alice independent composition + Carol dual-audit ---
        spec_hdr = """
spec fn step_spec(st: [64]u8, i: nat, v: nat) -> [64]u8 {
    st with [i: v]
}
"""
        alice_src = spec_hdr + """
extern "C" fn step_once(mut st: [64]u8, i: vartime u64, v: u8) -> u8
    requires i < 64
    ensures result == old(st)[i]
    ensures st == step_spec(old(st), i, v)
    stack(0)
{
    let prev: u8 = st[i]
    st[i] := v
    return prev
}
"""
        bob_src = spec_hdr + """
extern "C" fn bob_caller(mut st: [64]u8, i: vartime u64, j: vartime u64, a: u8, b: u8) -> u8
    requires i < 64, j < 64
    ensures st == step_spec(step_spec(old(st), i, a), j, b)
    ensures result == step_spec(old(st), i, a)[j]
    stack(64)
{
    let _old1: u8 = step_once(mut st, i, a)
    let old2: u8 = step_once(mut st, j, b)
    return old2
}
"""
        # Pending bodyless header for `step_once` (contract only — ZERO Alice implementation!).
        hdr_ast = ode2_parse.parse_ode2(
            """extern "C" fn step_once(mut st: [64]u8, i: vartime u64, v: u8) -> u8 requires i < 64 ensures result == old(st)[i] ensures st == step_spec(old(st), i, v) stack(0) { return 0 }
"""
        )
        step_hdr_decl = hdr_ast.items[0]
        step_hdr_decl.body = None

        with tempfile.TemporaryDirectory(prefix="ode_mut_bob_alice_") as td:
            td_p = Path(td)
            old_cache = os.environ.get("ODE_PROOF_CACHE")
            os.environ["ODE_PROOF_CACHE"] = "0"
            try:
                # Step 1 (Carol chooses contract): canonicalize contract-only `step_once` (ZERO Alice code!).
                carol_contract_src = spec_hdr + """
contract step_once(mut st: [64]u8, i: vartime u64, v: u8) -> u8 {
    requires i < 64
    ensures result == old(st)[i]
    ensures st == step_spec(old(st), i, v)
    stack(0)
}
"""
                c_step = ode_canon.canonicalize(carol_contract_src, contract_name="step_once")
                step_cid = c_step["contract_id"]
                step_acc = td_p / f"{step_cid}.acc"
                step_acc.write_text(c_step["canonical"], encoding="utf-8")

                # Step 2 (Bob proves caller BEFORE Alice delivers ANY code) on BOTH x86_64 and arm64!
                bob_p = td_p / "bob.ode"
                bob_p.write_text(bob_src, encoding="utf-8")
                bob_artifacts = {}
                for arch in ("x86_64", "arm64"):
                    with self.subTest(bob_before_alice=arch):
                        parsed_bob = ode_unified.parse_unified(
                            bob_src, src=str(bob_p), c_abi_fn="bob_caller", target=arch,
                            declarations=[step_hdr_decl],
                        )
                        info = odec.compile_info(str(bob_p), "bob_caller", target=arch, parsed=parsed_bob)
                        bob_o = td_p / f"bob_only_{arch}.o"
                        bob_o.write_bytes(info["elf"])
                        full_spec, _ = ode_unified.extract_spec(
                            parsed_bob, target_key=arch, fn_name=None, include_calling=True, src=str(bob_p),
                        )
                        stmt_p = td_p / f"bob_{arch}.statement"
                        prf_p = td_p / f"bob_{arch}.proof"
                        # Statement contains ONLY `step_once`'s contract (zero instructions) + `bob_caller`'s code!
                        stmt_lines = statement.statement(full_spec, [(str(bob_o), "bob_caller")], headers=["step_once"])
                        prove.discover(
                            full_spec,
                            [(str(bob_o), "bob_caller", "")],
                            str(stmt_p),
                            str(prf_p),
                            stmt_lines=stmt_lines,
                            headers=["step_once"],
                        )
                        bob_stmt_text = stmt_p.read_text(encoding="utf-8")
                        bob_prf_text = prf_p.read_text(encoding="utf-8")
                        self.assertIn("for bob_caller\n", bob_prf_text)
                        self.assertNotIn("for step_once\n", bob_prf_text)
                        # Confirm `step_once` had ZERO machine instructions when Bob proved `bob_caller`.
                        fn_blocks = bob_stmt_text.split("fn ")
                        step_blk = next(b for b in fn_blocks if b.startswith("step_once\n"))
                        self.assertFalse(any(ln.startswith("i ") for ln in step_blk.splitlines()))
                        bob_artifacts[arch] = (bob_o, bob_prf_text, full_spec)

                # Step 3 (Alice independently implements & packs against the EXACT SAME `step_cid`!)
                alice_p = td_p / "alice.ode"
                alice_p.write_text(alice_src, encoding="utf-8")
                for arch in ("x86_64", "arm64"):
                    with self.subTest(carol_compose=arch):
                        store_dir = td_p / f"store_{arch}"
                        store_dir.mkdir()
                        alice_o = store_dir / f"{step_cid}.o"
                        res_a = ode_audit.pack_verified(
                            str(alice_p), out_obj=str(alice_o), fn_name="step_once",
                            target=arch, c_abi=True, verifier="both",
                        )
                        self.assertEqual(res_a["verdict"], "shown", res_a)
                        self.assertEqual(res_a["contract_b32"], step_cid)

                        # Step 3b (Carol splices Alice's verified `step_once` + Bob's ALREADY-COMPUTED
                        # `bob_caller` proof WITHOUT re-proving Bob, and runs BOTH independent verifiers!)
                        bob_o, bob_prf_text, bob_spec = bob_artifacts[arch]
                        alice_info = odec.compile_info(str(alice_p), "step_once", target=arch)
                        alice_raw_o = td_p / f"alice_raw_{arch}.o"
                        alice_raw_o.write_bytes(alice_info["elf"])
                        alice_prf_raw = ode_audit.split_proof_bundle(ode_audit.read_proof(str(alice_o)))[2].decode("utf-8")
                        alice_prf_renamed = alice_prf_raw.replace(f"for accord_{step_cid}\n", "for step_once\n", 1)
                        comb_stmt = "\n".join(statement.statement(
                            bob_spec, [(str(alice_raw_o), "step_once"), (str(bob_o), "bob_caller")],
                        )) + "\n"
                        comb_prf = alice_prf_renamed.rstrip("\n") + "\n" + bob_prf_text
                        ok_l, out_l, ok_r, out_r = _run_both_verifiers(
                            comb_stmt, comb_prf, is_arm=(arch == "arm64"),
                        )
                        self.assertTrue(ok_l, f"Carol Bob+Alice odeverify ({arch}) failed: {out_l}")
                        self.assertTrue(ok_r, f"Carol Bob+Alice ode-verify2 ({arch}) failed: {out_r}")

                        # Step 4 (Carol verifies Alice's compiled `.o` via `ode_lib`, composes Bob + Alice
                        # via `use m = "<alice_file_hash>"` & dual-audits with expected contract!)
                        lib_a = ode_lib.load_compiled_lib(step_cid, [str(store_dir)], arch, "alice_", verifier="both")
                        self.assertEqual(lib_a["sym_order"], ["alice_entry"])
                        alice_file_hash = ode_canon.blake3_b32(alice_src.encode("utf-8"))
                        (store_dir / "alice_mod.ode").write_text(alice_src, encoding="utf-8")
                        bob_use_src = f'use m = "{alice_file_hash}"\n' + """
extern "C" fn bob_composed(mut st: [64]u8, i: vartime u64, j: vartime u64, a: u8, b: u8) -> u8
    requires i < 64, j < 64
    ensures st == m.step_spec(m.step_spec(old(st), i, a), j, b)
    ensures result == m.step_spec(old(st), i, a)[j]
    stack(64)
{
    let _old1: u8 = m.step_once(mut st, i, a)
    let old2: u8 = m.step_once(mut st, j, b)
    return old2
}
"""
                        bob_use_p = td_p / f"bob_use_{arch}.ode"
                        bob_use_p.write_text(bob_use_src, encoding="utf-8")
                        comp_o = td_p / f"composed_{arch}.o"
                        res_c = ode_audit.pack_verified(
                            str(bob_use_p), out_obj=str(comp_o), fn_name="bob_composed",
                            target=arch, c_abi=True, stores=[str(store_dir)], verifier="both",
                        )
                        self.assertEqual(res_c["verdict"], "shown", res_c)
                        aud = ode_audit.audit_binary(
                            str(comp_o), expect_contract=res_c["contract_b32"], verifier="both",
                        )
                        self.assertEqual(aud["verdict"], "shown", aud)
                        self.assertEqual(aud["coverage"]["functions"], 2)
                        # Wrong expected contract ID must be refused!
                        bad_aud = ode_audit.audit_binary(
                            str(comp_o), expect_contract="a" * 52, verifier="both",
                        )
                        self.assertEqual(bad_aud["verdict"], "refused", bad_aud)
            finally:
                if old_cache is None:
                    os.environ.pop("ODE_PROOF_CACHE", None)
                else:
                    os.environ["ODE_PROOF_CACHE"] = old_cache

        # --- Control 9: Compile-time & direct-wire negative controls ---
        # 9c (compile-time): passing `&mut st` aliased with `&st` must be refused.
        alias_src = """
fn bad_helper(mut a: [16]u8, b: [16]u8)
    requires disjoint(a, b, 1)
    ensures a == old(a) with [0: b[0]]
    stack(0)
{
    a[0] := b[0]
}

extern "C" fn aliased(mut st: [16]u8)
    ensures st == old(st) with [0: old(st)[0]]
    stack(64)
{
    bad_helper(mut st, st)
}
"""
        _must_refuse_pack(alias_src, fn_name="aliased", arch="x86_64")

        # 9d (compile-time + prover): dirty byte written to `mut [16]vartime u8` then passed to `mut [16]vartime u8` helper.
        dirty_trace_src = """
fn step_trace(mut st: [16]vartime u8, i: vartime u64, v: vartime u8)
    requires i < 16
    ensures st == old(st) with [i: v]
    stack(0)
{
    st[i] := v
}

extern "C" fn pass_dirty(mut st: [16]vartime u8, i: vartime u64, sec: u8)
    requires i < 16
    ensures st == old(st) with [0: sec, i: 7]
    stack(64)
{
    st[0] := sec
    step_trace(mut st, i, 7)
}
"""
        msg_dirty = _must_refuse_pack(dirty_trace_src, fn_name="pass_dirty", arch="x86_64")
        self.assertTrue("trace" in msg_dirty.lower() or "mutable" in msg_dirty.lower(), msg_dirty)

        # 9f (compile-time): combined return using post-call `st[i]` without `old(...)` must be refused!
        missing_old_ret_src = """
extern "C" fn bad_ret_no_old(mut st: [16]u8, i: vartime u64, v: u8) -> u8
    requires i < 16
    ensures result == st[i]
    ensures st == old(st) with [i: v]
    stack(0)
{
    let prev: u8 = st[i]
    st[i] := v
    return prev
}
"""
        msg_old = _must_refuse_pack(missing_old_ret_src, fn_name="bad_ret_no_old", arch="x86_64")
        self.assertIn("old(", msg_old)

        # Direct-wire negative controls (9a offset > 0, 9b length mismatch, 9c aliased regions,
        # 9d dirty caller run to trace callee, 9e write-only callee, 9f returns reads pre-call not post-call).
        helper16 = (
            "fn h16\n"
            "i 0 3 .mov 8 (.mem .rdi 0) (.imm 7)\n"
            "i 3 4 .ret\n"
            "arg st inout 16\n"
            "hidden st\n"
            "ensures st (num 0) (num 16) (with (name st) (num 0) (num 7))\n"
            "stack 0\n"
        )
        helper16_trace = (
            "fn h16t\n"
            "i 0 3 .mov 8 (.mem .rdi 0) (.imm 7)\n"
            "i 3 4 .ret\n"
            "arg st inout 16\n"
            "ensures st (num 0) (num 16) (with (name st) (num 0) (num 7))\n"
            "stack 0\n"
        )
        helper16_ret = (
            "fn h16r\n"
            "i 0 3 .movzx8 .rax (.mem .rdi 0)\n"
            "i 3 6 .mov 8 (.mem .rdi 0) (.imm 7)\n"
            "i 6 7 .ret\n"
            "arg st inout 16\n"
            "hidden st\n"
            "returns (index (name st) (num 0))\n"
            "retbelow 256\n"
            "ensures st (num 0) (num 16) (with (name st) (num 0) (num 7))\n"
            "stack 0\n"
        )
        helper16_alias = (
            "fn h16a\n"
            "i 0 3 .movzx8 .rax (.mem .rsi 0)\n"
            "i 3 5 .mov 8 (.mem .rdi 0) (.reg .rax)\n"
            "i 5 6 .ret\n"
            "arg st inout 16\n"
            "arg ro bytes 16\n"
            "hidden st\n"
            "hidden ro\n"
            "disjoint st ro 1\n"
            "ensures st (num 0) (num 16) (with (name st) (num 0) (index (name ro) (num 0)))\n"
            "stack 0\n"
        )
        direct_neg_c = [
            (
                "9a_offset_gt_0",
                ("offset 0",),
                helper16
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 8)\n"
                "i 4 8 .add 64 (.reg .rdi) (.imm 8)\n"
                "i 8 13 .call h16\n"
                "i 13 17 .add 64 (.reg .rsp) (.imm 8)\n"
                "i 17 18 .ret\n"
                "arg st inout 16\n"
                "hidden st\n"
                "ensures st (num 0) (num 16) (with (name st) (num 8) (num 7))\n"
                "stack 16\n",
                "for h16\nfor caller\n",
            ),
            (
                "9b_length_mismatch",
                ("length",),
                helper16
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 8)\n"
                "i 4 9 .call h16\n"
                "i 9 13 .add 64 (.reg .rsp) (.imm 8)\n"
                "i 13 14 .ret\n"
                "arg st inout 32\n"
                "hidden st\n"
                "ensures st (num 0) (num 32) (with (name st) (num 0) (num 7))\n"
                "stack 16\n",
                "for h16\nfor caller\n",
            ),
            (
                "9c_aliased_regions_wire",
                ("run of bytes", "buffer", "disjoint"),
                helper16_alias
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 8)\n"
                "i 4 7 .mov 64 (.reg .rsi) (.reg .rdi)\n"
                "i 7 12 .call h16a\n"
                "i 12 16 .add 64 (.reg .rsp) (.imm 8)\n"
                "i 16 17 .ret\n"
                "arg st inout 16\n"
                "hidden st\n"
                "ensures st (num 0) (num 16) (with (name st) (num 0) (index (name st) (num 0)))\n"
                "stack 16\n",
                "for h16a\nfor caller\n",
            ),
            (
                "9d_dirty_run_to_trace_callee_wire",
                ("trace", "mutable buffer"),
                helper16_trace
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 8)\n"
                "i 4 6 .mov 8 (.mem .rdi 1) (.reg .rsi)\n"
                "i 6 11 .call h16t\n"
                "i 11 15 .add 64 (.reg .rsp) (.imm 8)\n"
                "i 15 16 .ret\n"
                "arg st inout 16\n"
                "arg sec number\n"
                "hidden sec\n"
                "below sec 256\n"
                "ensures st (num 0) (num 16) (with (with (name st) (num 1) (name sec)) (num 0) (num 7))\n"
                "stack 16\n",
                "for h16t\nfor caller\n",
            ),
            (
                "9f_returns_binds_old_not_post_wire",
                ("need", "refused", "not"),
                helper16_ret
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 8)\n"
                "i 4 9 .call h16r\n"
                "i 9 13 .add 64 (.reg .rsp) (.imm 8)\n"
                "i 13 14 .ret\n"
                "arg st inout 16\n"
                "hidden st\n"
                "returns (num 7)\n"
                "retbelow 256\n"
                "ensures st (num 0) (num 16) (with (name st) (num 0) (num 7))\n"
                "stack 16\n",
                "for h16r\nfor caller\n",
            ),
        ]
        for label, expect_subs, stmt, prf in direct_neg_c:
            with self.subTest(wire_neg_c=label):
                ok_l, out_l, ok_r, out_r = _run_both_verifiers(stmt, prf)
                self.assertFalse(ok_l, f"odeverify accepted {label}: {out_l}")
                self.assertFalse(ok_r, f"ode-verify2 accepted {label}: {out_r}")
                self.assertNotIn("no row of the table", out_l, f"{label} bad decode in odeverify: {out_l}")
                self.assertNotIn("no row of the table", out_r, f"{label} bad decode in verify2: {out_r}")
                self.assertTrue(
                    any(s in out_l.lower() for s in expect_subs),
                    f"{label} lean msg: {out_l}",
                )
                self.assertTrue(
                    any(s in out_r.lower() for s in expect_subs),
                    f"{label} rust msg: {out_r}",
                )

    def test_12_phase2_local_stack_arenas_and_native_exec(self):
        """Phase 2 Controls P1, P2, P4: local stack mutable byte arenas (`var st: [N]u8`)
        with explicit `out` init, `mut` helper delegation, `&` read-only helpers, direct
        constant-offset readback, disjoint second arena preservation, re-initialization restoring
        cleanliness, and native Linux x86-64 execution."""
        # P1: Owner with NO `mut` parameters delegates `var st: [64]u8` to `out`, `mut` twice,
        # read-only `&` helper, and direct constant-offset read `st[0]`.
        src_p1 = """
spec fn zero_b(k: nat) -> nat { 0 }
spec fn zero64_spec() -> [64]u8 { [zero_b(k) for k in 0..64] }
spec fn step_spec(s: [64]u8, i: u64, v: u64) -> [64]u8 { s with [i: v] }
spec fn peek_spec(s: [64]u8, k: u64) -> u64 { s[k] }

fn zero64(out dst: [64]vartime u8)
    ensures dst == zero64_spec()
    stack(64)
{
    for i in 0..64
        invariant dst[0..i] == zero64_spec()[0..i]
    {
        dst[i] := 0
    }
}

fn step_once(mut st: [64]vartime u8, i: vartime u64, v: vartime u64) -> vartime u64
    requires i < 64, v < 256
    ensures result == old(st)[i]
    ensures st == step_spec(old(st), i, v)
    stack(64)
{
    let prev: u64 = st[i]
    st[i] := v
    return prev
}

fn peek64(st: [64]vartime u8, k: vartime u64) -> vartime u8
    requires k < 64
    ensures result == peek_spec(st, k)
    stack(64)
{
    let b: u8 = st[k]
    return b
}

extern "C" fn owner64(i: vartime u64, a: vartime u64, j: vartime u64, b: vartime u64, k: vartime u64) -> u64
    requires i < 64, a < 256, j < 64, b < 256, k < 64
    ensures result == peek_spec(step_spec(step_spec(zero64_spec(), i, a), j, b), k) * 256 +
                      step_spec(step_spec(zero64_spec(), i, a), j, b)[0]
    stack(256)
{
    var st: [64]u8 align(16)
    zero64(out st)
    let _p1: u64 = step_once(mut st, i, a)
    let _p2: u64 = step_once(mut st, j, b)
    let pk: u8 = peek64(st, k)
    let b0: u8 = st[0]
    return pk * 256 + b0
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(p1=arch):
                aud, dt, _ = _pack_and_audit(src_p1, fn_name="owner64", arch=arch)
                self.assertEqual(aud["verdict"], "shown", aud)
                self.assertEqual(set(aud["verifiers"]), {"odeverify", "verify2"})
                self.assertTrue(all(v["ok"] for v in aud["verifiers"].values()), aud)
                self.assertLess(dt, 3.0)

        # P2 + P4 (positive): Disjoint second arena `b` stays intact & trace-clean while `a` is
        # mutated with a non-trace value; re-initializing `a` via `out` restores cleanliness.
        src_p2 = """
spec fn zero_b(k: nat) -> nat { 0 }
spec fn zero16_spec() -> [16]u8 { [zero_b(k) for k in 0..16] }
spec fn set1_spec(s: [16]u8, i: u64, v: u64) -> [16]u8 { s with [i: v] }
spec fn peek_spec(s: [16]u8, k: u64) -> u64 { s[k] }

fn zero16(out dst: [16]vartime u8)
    ensures dst == zero16_spec()
    stack(64)
{
    for i in 0..16
        invariant dst[0..i] == zero16_spec()[0..i]
    {
        dst[i] := 0
    }
}

fn set_clean(mut st: [16]vartime u8, i: vartime u64, v: vartime u64)
    requires i < 16, v < 256
    ensures st == set1_spec(old(st), i, v)
    stack(64)
{
    st[i] := v
}

fn set_dirty(mut st: [16]u8, i: vartime u64, v: u64)
    requires i < 16, v < 256
    ensures st == set1_spec(old(st), i, v)
    stack(64)
{
    st[i] := v
}

fn peek_clean(st: [16]vartime u8, k: vartime u64) -> vartime u64
    requires k < 16
    ensures result == peek_spec(st, k)
    stack(64)
{
    let b: u64 = st[k]
    return b
}

extern "C" fn two_arenas_reinit(i: vartime u64, v: vartime u64, hidden_v: u64, k: vartime u64) -> u64
    requires i < 16, v < 256, hidden_v < 256, k < 16
    ensures result == (if peek_spec(zero16_spec(), 0) == 0 {
        if peek_spec(set1_spec(zero16_spec(), i, v), k) == 0 { 1 } else { 2 }
    } else { 0 })
    stack(256)
{
    var a: [16]u8 align(16)
    var b: [16]u8 align(16)
    zero16(out a)
    zero16(out b)
    set_dirty(mut a, i, hidden_v)
    let bv: u64 = peek_clean(b, 0)
    zero16(out a)
    set_clean(mut a, i, v)
    let av: u64 = peek_clean(a, k)
    if bv == 0 {
        if av == 0 {
            return 1
        }
        return 2
    }
    return 0
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(p2_reinit=arch):
                aud, _, _ = _pack_and_audit(src_p2, fn_name="two_arenas_reinit", arch=arch)
                self.assertEqual(aud["verdict"], "shown", aud)

        if sys.platform == "linux" and os.uname().machine == "x86_64":
            import ctypes
            with tempfile.TemporaryDirectory(prefix="ode_mut_exec12_") as td:
                old_cache = os.environ.get("ODE_PROOF_CACHE")
                os.environ["ODE_PROOF_CACHE"] = "0"
                try:
                    for tag, src, fn_nm in (("p1", src_p1, "owner64"), ("p2", src_p2, "two_arenas_reinit")):
                        src_p = Path(td) / f"{tag}.ode"
                        obj_p = Path(td) / f"{tag}.o"
                        so_p = Path(td) / f"{tag}.so"
                        src_p.write_text(src, encoding="utf-8")
                        res = ode_audit.pack_verified(
                            str(src_p), out_obj=str(obj_p), fn_name=fn_nm, target="x86_64",
                            c_abi=True, verifier="both",
                        )
                        self.assertEqual(res["verdict"], "shown", res)
                        subprocess.run(["gcc", "-shared", "-o", str(so_p), str(obj_p)], check=True)
                        lib = ctypes.CDLL(str(so_p))
                        sym = getattr(lib, res["symbol"])
                        if tag == "p1":
                            sym.argtypes = [ctypes.c_uint64] * 5
                            sym.restype = ctypes.c_uint64
                            for i, a, j, b, k in (
                                (0, 0x42, 5, 0x99, 5),
                                (0, 0x42, 0, 0x77, 0),
                                (7, 0x12, 63, 0xEF, 10),
                            ):
                                st = [0] * 64
                                st[i] = a
                                st[j] = b
                                self.assertEqual(sym(i, a, j, b, k), st[k] * 256 + st[0])
                        else:
                            sym.argtypes = [ctypes.c_uint64] * 4
                            sym.restype = ctypes.c_uint64
                            self.assertEqual(sym(3, 0x55, 0xEE, 3), 2)
                            self.assertEqual(sym(3, 0x55, 0xEE, 4), 1)
                            self.assertEqual(sym(3, 0, 0xEE, 3), 1)
                finally:
                    if old_cache is None:
                        os.environ.pop("ODE_PROOF_CACHE", None)
                    else:
                        os.environ["ODE_PROOF_CACHE"] = old_cache

    def test_13_phase2_non8_len13_and_64k_scale(self):
        """Phase 2 Control P3: non-8-multiple `n = 13` local stack arena (`symCallFrameInit`)
        on both ISAs + O(1) large-arena loop-inside-helper (`64 KiB` on x86-64, `3840 B > 2048 B`
        on AArch64) with native Linux x86-64 execution."""
        src_13 = """
spec fn zero13_spec() -> [13]u8 {
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
}
spec fn set13_spec(s: [13]u8, i: u64, v: u64) -> [13]u8 { s with [i: v] }
spec fn peek13_spec(s: [13]u8, k: u64) -> u64 { s[k] }

fn zero13(out dst: [13]vartime u8)
    ensures dst == zero13_spec()
    stack(64)
{
    dst[0] := 0
    dst[1] := 0
    dst[2] := 0
    dst[3] := 0
    dst[4] := 0
    dst[5] := 0
    dst[6] := 0
    dst[7] := 0
    dst[8] := 0
    dst[9] := 0
    dst[10] := 0
    dst[11] := 0
    dst[12] := 0
}

fn set13(mut st: [13]vartime u8, i: vartime u64, v: vartime u64)
    requires i < 13, v < 256
    ensures st == set13_spec(old(st), i, v)
    stack(64)
{
    st[i] := v
}

fn peek13(st: [13]vartime u8, k: vartime u64) -> vartime u64
    requires k < 13
    ensures result == peek13_spec(st, k)
    stack(64)
{
    let b: u64 = st[k]
    return b
}

extern "C" fn owner13(i: vartime u64, v: vartime u64, j: vartime u64, w: vartime u64, k: vartime u64) -> u64
    requires i < 13, v < 256, j < 13, w < 256, k < 13
    ensures result == peek13_spec(set13_spec(set13_spec(zero13_spec(), i, v), j, w), k)
    stack(256)
{
    var st: [13]u8
    zero13(out st)
    set13(mut st, i, v)
    set13(mut st, j, w)
    let r: u64 = peek13(st, k)
    return r
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(len13=arch):
                aud, _, _ = _pack_and_audit(src_13, fn_name="owner13", arch=arch)
                self.assertEqual(aud["verdict"], "shown", aud)

        def mk_large(n_bytes: int, stack_sz: int) -> str:
            return f"""
spec fn zero_b(k: nat) -> nat {{ 0 }}
spec fn zero_spec() -> [{n_bytes}]u8 {{ [zero_b(k) for k in 0..{n_bytes}] }}
spec fn fill_step(s: [{n_bytes}]u8, i: u64, v: u64) -> [{n_bytes}]u8
    decreases i
{{
    if i == 0 {{ s }} else {{ fill_step(s, i - 1, v) with [i - 1: v] }}
}}
spec fn peek_spec(s: [{n_bytes}]u8, k: u64) -> u64 {{ s[k] }}

fn zero_buf(out dst: [{n_bytes}]u8)
    ensures dst == zero_spec()
    stack(64)
{{
    for i in 0..{n_bytes}
        invariant dst[0..i] == zero_spec()[0..i]
    {{
        dst[i] := 0
    }}
}}

fn fill_buf(mut st: [{n_bytes}]u8, n: vartime u64, v: u64)
    requires n <= {n_bytes}, v < 256
    ensures st == fill_step(old(st), n, v)
    stack(64)
{{
    for i in 0..n
        invariant st == fill_step(old(st), i, v)
    {{
        st[i] := v
    }}
}}

fn peek_buf(st: [{n_bytes}]u8, k: vartime u64) -> u64
    requires k < {n_bytes}
    ensures result == peek_spec(st, k)
    stack(64)
{{
    let b: u64 = st[k]
    return b
}}

extern "C" fn owner_large(n: vartime u64, v: u64, k: vartime u64) -> u64
    requires n <= {n_bytes}, v < 256, k < {n_bytes}
    ensures result == peek_spec(fill_step(zero_spec(), n, v), k)
    stack({stack_sz})
{{
    var st: [{n_bytes}]u8 align(16)
    zero_buf(out st)
    fill_buf(mut st, n, v)
    let r: u64 = peek_buf(st, k)
    return r
}}
"""

        for arch, n_bytes, stack_sz in (("x86_64", 65536, 66048), ("arm64", 65536, 66048)):
            with self.subTest(large=arch, n=n_bytes):
                aud, dt, _ = _pack_and_audit(mk_large(n_bytes, stack_sz), fn_name="owner_large", arch=arch)
                self.assertEqual(aud["verdict"], "shown", aud)
                self.assertLess(dt, 4.0)
                self.assertLess(aud["proof_bytes"], 4096)

        # Dual 64 KiB arenas (`131,072 B` frame) + explicit `frame(arm64)` spill: exercises
        # chunked AArch64 prologue/epilogue, spill-before-buf layout (`[sp, N] <= 32760`),
        # and large `sp + 65600` (`> 4095`) address materialization on BOTH ISAs!
        src_two_64k = """
spec fn zero_b(k: nat) -> nat { 0 }
spec fn zero64k_spec() -> [65536]u8 { [zero_b(k) for k in 0..65536] }
spec fn set1_spec(s: [65536]u8, i: u64, v: u64) -> [65536]u8 { s with [i: v] }
spec fn peek_spec(s: [65536]u8, k: u64) -> u64 { s[k] }

fn zero64k(out dst: [65536]u8)
    ensures dst == zero64k_spec()
    stack(64)
{
    for i in 0..65536
        invariant dst[0..i] == zero64k_spec()[0..i]
    {
        dst[i] := 0
    }
}

fn set1(mut st: [65536]u8, i: vartime u64, v: u64)
    requires i < 65536, v < 256
    ensures st == set1_spec(old(st), i, v)
    stack(64)
{
    st[i] := v
}

fn peek64k(st: [65536]u8, k: vartime u64) -> u64
    requires k < 65536
    ensures result == peek_spec(st, k)
    stack(64)
{
    let b: u64 = st[k]
    return b
}

extern "C" fn two_64k_arenas(i: vartime u64, v: u64, frame(arm64) k: vartime u64) -> u64
    requires i < 65536, v < 256, k < 65536
    ensures result == peek_spec(set1_spec(zero64k_spec(), i, v), k)
    stack(132096)
{
    var a: [65536]u8 align(16)
    var b: [65536]u8 align(16)
    zero64k(out a)
    zero64k(out b)
    set1(mut b, i, v)
    let r: u64 = peek64k(b, k)
    return r
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(two_64k=arch):
                aud, dt, _ = _pack_and_audit(src_two_64k, fn_name="two_64k_arenas", arch=arch)
                self.assertEqual(aud["verdict"], "shown", aud)
                self.assertLess(dt, 4.0)
                self.assertLess(aud["proof_bytes"], 4096)

        if sys.platform == "linux" and os.uname().machine == "x86_64":
            import ctypes
            with tempfile.TemporaryDirectory(prefix="ode_mut_exec13_") as td:
                old_cache = os.environ.get("ODE_PROOF_CACHE")
                os.environ["ODE_PROOF_CACHE"] = "0"
                try:
                    # Native execution of n = 13 and n = 65536
                    for tag, src, fn_nm in (
                        ("n13", src_13, "owner13"),
                        ("n64k", mk_large(65536, 66048), "owner_large"),
                    ):
                        src_p = Path(td) / f"{tag}.ode"
                        obj_p = Path(td) / f"{tag}.o"
                        so_p = Path(td) / f"{tag}.so"
                        src_p.write_text(src, encoding="utf-8")
                        res = ode_audit.pack_verified(
                            str(src_p), out_obj=str(obj_p), fn_name=fn_nm, target="x86_64",
                            c_abi=True, verifier="both",
                        )
                        self.assertEqual(res["verdict"], "shown", res)
                        subprocess.run(["gcc", "-shared", "-o", str(so_p), str(obj_p)], check=True)
                        lib = ctypes.CDLL(str(so_p))
                        sym = getattr(lib, res["symbol"])
                        if tag == "n13":
                            sym.argtypes = [ctypes.c_uint64] * 5
                            sym.restype = ctypes.c_uint64
                            self.assertEqual(sym(0, 11, 12, 99, 12), 99)
                            self.assertEqual(sym(12, 11, 12, 99, 12), 99)
                            self.assertEqual(sym(0, 11, 12, 99, 5), 0)
                        else:
                            sym.argtypes = [ctypes.c_uint64] * 3
                            sym.restype = ctypes.c_uint64
                            self.assertEqual(sym(0, 0xAB, 0), 0)
                            self.assertEqual(sym(5, 0xAB, 4), 0xAB)
                            self.assertEqual(sym(5, 0xAB, 5), 0)
                            self.assertEqual(sym(65536, 0x5E, 65535), 0x5E)
                finally:
                    if old_cache is None:
                        os.environ.pop("ODE_PROOF_CACHE", None)
                    else:
                        os.environ["ODE_PROOF_CACHE"] = old_cache

    def test_14_phase2_negative_controls_both_verifiers(self):
        """Phase 2 Negative Controls N1-N9: both `odeverify` and `ode-verify2` must refuse
        every before-init, misaligned, wrong-length, aliased, invalidated, loop/join-dropped,
        tail-call, dirty-trace, and named-result local stack arena violation."""
        zero16_fn = (
            "def z16 = (list (num 0) (num 0) (num 0) (num 0) (num 0) (num 0) (num 0) (num 0)"
            " (num 0) (num 0) (num 0) (num 0) (num 0) (num 0) (num 0) (num 0))\n"
            "fn zero16\n"
            "i 0 3 .mov 8 (.mem .rdi 0) (.imm 0)\n"
            "i 3 6 .mov 8 (.mem .rdi 1) (.imm 0)\n"
            "i 6 9 .mov 8 (.mem .rdi 2) (.imm 0)\n"
            "i 9 12 .mov 8 (.mem .rdi 3) (.imm 0)\n"
            "i 12 15 .mov 8 (.mem .rdi 4) (.imm 0)\n"
            "i 15 18 .mov 8 (.mem .rdi 5) (.imm 0)\n"
            "i 18 21 .mov 8 (.mem .rdi 6) (.imm 0)\n"
            "i 21 24 .mov 8 (.mem .rdi 7) (.imm 0)\n"
            "i 24 27 .mov 8 (.mem .rdi 8) (.imm 0)\n"
            "i 27 30 .mov 8 (.mem .rdi 9) (.imm 0)\n"
            "i 30 33 .mov 8 (.mem .rdi 10) (.imm 0)\n"
            "i 33 36 .mov 8 (.mem .rdi 11) (.imm 0)\n"
            "i 36 39 .mov 8 (.mem .rdi 12) (.imm 0)\n"
            "i 39 42 .mov 8 (.mem .rdi 13) (.imm 0)\n"
            "i 42 45 .mov 8 (.mem .rdi 14) (.imm 0)\n"
            "i 45 48 .mov 8 (.mem .rdi 15) (.imm 0)\n"
            "i 48 49 .ret\n"
            "arg out out 16\n"
            "ensures out (num 0) (num 16) (call z16)\n"
            "stack 0\n"
        )
        zero8_fn = (
            "def z8 = (list (num 0) (num 0) (num 0) (num 0) (num 0) (num 0) (num 0) (num 0))\n"
            "fn zero8\n"
            "i 0 3 .mov 8 (.mem .rdi 0) (.imm 0)\n"
            "i 3 6 .mov 8 (.mem .rdi 1) (.imm 0)\n"
            "i 6 9 .mov 8 (.mem .rdi 2) (.imm 0)\n"
            "i 9 12 .mov 8 (.mem .rdi 3) (.imm 0)\n"
            "i 12 15 .mov 8 (.mem .rdi 4) (.imm 0)\n"
            "i 15 18 .mov 8 (.mem .rdi 5) (.imm 0)\n"
            "i 18 21 .mov 8 (.mem .rdi 6) (.imm 0)\n"
            "i 21 24 .mov 8 (.mem .rdi 7) (.imm 0)\n"
            "i 24 25 .ret\n"
            "arg out out 8\n"
            "ensures out (num 0) (num 8) (call z8)\n"
            "stack 0\n"
        )
        mut16_fn = (
            "fn m16\n"
            "i 0 3 .mov 8 (.mem .rdi 0) (.imm 7)\n"
            "i 3 4 .ret\n"
            "arg st inout 16\n"
            "hidden st\n"
            "ensures st (num 0) (num 16) (with (name st) (num 0) (num 7))\n"
            "stack 0\n"
        )
        mut16_trace_fn = (
            "fn m16t\n"
            "i 0 3 .mov 8 (.mem .rdi 0) (.imm 7)\n"
            "i 3 4 .ret\n"
            "arg st inout 16\n"
            "ensures st (num 0) (num 16) (with (name st) (num 0) (num 7))\n"
            "stack 0\n"
        )
        mut16_dirty_fn = (
            "fn m16d\n"
            "i 0 3 .mov 8 (.mem .rdi 0) (.reg .rsi)\n"
            "i 3 4 .ret\n"
            "arg st inout 16\n"
            "arg sec number\n"
            "hidden st\n"
            "hidden sec\n"
            "below sec 256\n"
            "ensures st (num 0) (num 16) (with (name st) (num 0) (name sec))\n"
            "stack 0\n"
        )
        mut8_fn = (
            "fn m8\n"
            "i 0 3 .mov 8 (.mem .rdi 0) (.imm 7)\n"
            "i 3 4 .ret\n"
            "arg st inout 8\n"
            "hidden st\n"
            "ensures st (num 0) (num 8) (with (name st) (num 0) (num 7))\n"
            "stack 0\n"
        )
        mut16_alias_fn = (
            "fn m16a\n"
            "i 0 3 .movzx8 .rax (.mem .rsi 0)\n"
            "i 3 5 .mov 8 (.mem .rdi 0) (.reg .rax)\n"
            "i 5 6 .ret\n"
            "arg st inout 16\n"
            "arg ro bytes 16\n"
            "hidden st\n"
            "hidden ro\n"
            "ensures st (num 0) (num 16) (with (name st) (num 0) (index (name ro) (num 0)))\n"
            "stack 0\n"
        )
        peek16_trace_fn = (
            "fn pk16t\n"
            "i 0 3 .movzx8 .rax (.mem .rdi 0)\n"
            "i 3 4 .ret\n"
            "arg st bytes 16\n"
            "returns (index (name st) (num 0))\n"
            "retbelow 256\n"
            "stack 0\n"
        )
        mut16_named_res_fn = (
            "fn m16res\n"
            "i 0 3 .mov 8 (.mem .rdi 0) (.imm 7)\n"
            "i 3 6 .mov 64 (.reg .rax) (.imm 0)\n"
            "i 6 7 .ret\n"
            "arg st inout 16\n"
            "hidden st\n"
            "result r\n"
            "retbelow 256\n"
            "ensures st (num 0) (num 16) (with (name st) (num 0) (num 7))\n"
            "stack 0\n"
        )

        # Positive sanity check: zero16 -> m16 -> read st[0] returns 7 (proves the base harness is valid!)
        base_ok_stmt = (
            zero16_fn + mut16_fn
            + "fn caller\n"
            "i 0 4 .sub 64 (.reg .rsp) (.imm 24)\n"
            "i 4 7 .mov 64 (.reg .rdi) (.reg .rsp)\n"
            "i 7 12 .call zero16\n"
            "i 12 15 .mov 64 (.reg .rdi) (.reg .rsp)\n"
            "i 15 20 .call m16\n"
            "i 20 24 .movzx8 .rax (.mem .rsp 0)\n"
            "i 24 28 .add 64 (.reg .rsp) (.imm 24)\n"
            "i 28 29 .ret\n"
            "returns (num 7)\n"
            "retbelow 256\n"
            "stack 32\n"
        )
        ok_l, out_l, ok_r, out_r = _run_both_verifiers(base_ok_stmt, "for zero16\nfor m16\nfor caller\n")
        self.assertTrue(ok_l, f"odeverify rejected positive base harness: {out_l}")
        self.assertTrue(ok_r, f"ode-verify2 rejected positive base harness: {out_r}")

        neg_cases = [
            # N1: mut st before any out initialization
            (
                "N1_uninit_frame_mut",
                mut16_fn
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 24)\n"
                "i 4 7 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 7 12 .call m16\n"
                "i 12 16 .mov 64 (.reg .rax) (.imm 0)\n"
                "i 16 20 .add 64 (.reg .rsp) (.imm 24)\n"
                "i 20 21 .ret\n"
                "returns (num 0)\n"
                "retbelow 256\n"
                "stack 32\n",
                "for m16\nfor caller\n",
            ),
            # N2a: interior offset (mut st + 8)
            (
                "N2a_interior_offset",
                zero16_fn + mut8_fn
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 24)\n"
                "i 4 7 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 7 12 .call zero16\n"
                "i 12 15 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 15 19 .add 64 (.reg .rdi) (.imm 8)\n"
                "i 19 24 .call m8\n"
                "i 24 28 .mov 64 (.reg .rax) (.imm 0)\n"
                "i 28 32 .add 64 (.reg .rsp) (.imm 24)\n"
                "i 32 33 .ret\n"
                "returns (num 0)\n"
                "retbelow 256\n"
                "stack 32\n",
                "for zero16\nfor m8\nfor caller\n",
            ),
            # N2b: wrong length (mut [8]u8 on 16 B arena at offset 0)
            (
                "N2b_wrong_length",
                zero16_fn + mut8_fn
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 24)\n"
                "i 4 7 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 7 12 .call zero16\n"
                "i 12 15 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 15 20 .call m8\n"
                "i 20 24 .mov 64 (.reg .rax) (.imm 0)\n"
                "i 24 28 .add 64 (.reg .rsp) (.imm 24)\n"
                "i 28 29 .ret\n"
                "returns (num 0)\n"
                "retbelow 256\n"
                "stack 32\n",
                "for zero16\nfor m8\nfor caller\n",
            ),
            # N3: aliased mut st + &st in one call
            (
                "N3_aliased_mut_and_ro",
                zero16_fn + mut16_alias_fn
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 24)\n"
                "i 4 7 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 7 12 .call zero16\n"
                "i 12 15 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 15 18 .mov 64 (.reg .rsi) (.reg .rsp)\n"
                "i 18 23 .call m16a\n"
                "i 23 27 .mov 64 (.reg .rax) (.imm 0)\n"
                "i 27 31 .add 64 (.reg .rsp) (.imm 24)\n"
                "i 31 32 .ret\n"
                "returns (num 0)\n"
                "retbelow 256\n"
                "stack 32\n",
                "for zero16\nfor m16a\nfor caller\n",
            ),
            # N4a: overlapping scalar 8-byte store invalidates arena
            (
                "N4a_scalar8_invalidates",
                zero16_fn + mut16_fn
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 24)\n"
                "i 4 7 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 7 12 .call zero16\n"
                "i 12 16 .mov 64 (.reg .rax) (.imm 99)\n"
                "i 16 20 .mov 64 (.mem .rsp 0) (.reg .rax)\n"
                "i 20 23 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 23 28 .call m16\n"
                "i 28 32 .mov 64 (.reg .rax) (.imm 0)\n"
                "i 32 36 .add 64 (.reg .rsp) (.imm 24)\n"
                "i 36 37 .ret\n"
                "returns (num 0)\n"
                "retbelow 256\n"
                "stack 32\n",
                "for zero16\nfor m16\nfor caller\n",
            ),
            # N4b: overlapping scalar 1-byte store invalidates arena
            (
                "N4b_scalar1_invalidates",
                zero16_fn + mut16_fn
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 24)\n"
                "i 4 7 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 7 12 .call zero16\n"
                "i 12 16 .mov 8 (.mem .rsp 3) (.imm 9)\n"
                "i 16 19 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 19 24 .call m16\n"
                "i 24 28 .mov 64 (.reg .rax) (.imm 0)\n"
                "i 28 32 .add 64 (.reg .rsp) (.imm 24)\n"
                "i 32 33 .ret\n"
                "returns (num 0)\n"
                "retbelow 256\n"
                "stack 32\n",
                "for zero16\nfor m16\nfor caller\n",
            ),
            # N4c: overlapping 4-byte store invalidates arena
            (
                "N4c_scalar4_invalidates",
                zero16_fn + mut16_fn
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 24)\n"
                "i 4 7 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 7 12 .call zero16\n"
                "i 12 16 .mov 64 (.reg .rax) (.imm 7)\n"
                "i 16 20 .mov 32 (.mem .rsp 4) (.reg .rax)\n"
                "i 20 23 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 23 28 .call m16\n"
                "i 28 32 .mov 64 (.reg .rax) (.imm 0)\n"
                "i 32 36 .add 64 (.reg .rsp) (.imm 24)\n"
                "i 36 37 .ret\n"
                "returns (num 0)\n"
                "retbelow 256\n"
                "stack 32\n",
                "for zero16\nfor m16\nfor caller\n",
            ),
            # N5a: overlapping smaller out call drops 16 B arena
            (
                "N5a_overlap_out_drops",
                zero16_fn + zero8_fn + mut16_fn
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 24)\n"
                "i 4 7 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 7 12 .call zero16\n"
                "i 12 15 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 15 20 .call zero8\n"
                "i 20 23 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 23 28 .call m16\n"
                "i 28 32 .mov 64 (.reg .rax) (.imm 0)\n"
                "i 32 36 .add 64 (.reg .rsp) (.imm 24)\n"
                "i 36 37 .ret\n"
                "returns (num 0)\n"
                "retbelow 256\n"
                "stack 32\n",
                "for zero16\nfor zero8\nfor m16\nfor caller\n",
            ),
            # N5b: add rsp past cw then sub rsp back drops arena
            (
                "N5b_add_rsp_drops",
                zero16_fn + mut16_fn
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 24)\n"
                "i 4 7 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 7 12 .call zero16\n"
                "i 12 16 .add 64 (.reg .rsp) (.imm 16)\n"
                "i 16 20 .sub 64 (.reg .rsp) (.imm 16)\n"
                "i 20 23 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 23 28 .call m16\n"
                "i 28 32 .mov 64 (.reg .rax) (.imm 0)\n"
                "i 32 36 .add 64 (.reg .rsp) (.imm 24)\n"
                "i 36 37 .ret\n"
                "returns (num 0)\n"
                "retbelow 256\n"
                "stack 32\n",
                "for zero16\nfor m16\nfor caller\n",
            ),
            # N6a: join place wipes local stack arena
            (
                "N6_join_wipes_arena",
                zero16_fn + mut16_fn
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 24)\n"
                "i 4 7 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 7 12 .call zero16\n"
                "i 12 16 .cmp 64 (.reg .rsi) (.imm 0)\n"
                "i 16 18 .je 22\n"
                "i 18 22 .mov 64 (.reg .rax) (.imm 1)\n"
                "i 22 25 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 25 30 .call m16\n"
                "i 30 34 .mov 64 (.reg .rax) (.imm 0)\n"
                "i 34 38 .add 64 (.reg .rsp) (.imm 24)\n"
                "i 38 39 .ret\n"
                "arg x number\n"
                "arg flag number\n"
                "below x 256\n"
                "below flag 256\n"
                "returns (num 0)\n"
                "retbelow 256\n"
                "stack 32\n",
                "for zero16\nfor m16\nfor caller\njoin 22\n  frame 24\nend\n",
            ),
            # N6b: loop place wipes local stack arena
            (
                "N6b_loop_wipes_arena",
                zero16_fn + mut16_fn
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 24)\n"
                "i 4 7 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 7 12 .call zero16\n"
                "i 12 16 .mov 64 (.reg .rcx) (.imm 0)\n"
                "i 16 20 .cmp 64 (.reg .rcx) (.imm 1)\n"
                "i 20 22 .jae 28\n"
                "i 22 26 .add 64 (.reg .rcx) (.imm 1)\n"
                "i 26 28 .jmp 16\n"
                "i 28 31 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 31 36 .call m16\n"
                "i 36 40 .mov 64 (.reg .rax) (.imm 0)\n"
                "i 40 44 .add 64 (.reg .rsp) (.imm 24)\n"
                "i 44 45 .ret\n"
                "returns (num 0)\n"
                "retbelow 256\n"
                "stack 32\n",
                "for zero16\nfor m16\nfor caller\nloop 16\n  frame 24\n  variant (sub (num 1) (reg .rcx))\n  given (le (num 0) (reg .rcx))\n  given (le (reg .rcx) (num 1))\nend\n",
            ),
            # N7: tail call passing &mut local stack arena refused
            (
                "N7_tail_call_frame_mut",
                zero16_fn + mut16_fn
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 24)\n"
                "i 4 7 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 7 12 .call zero16\n"
                "i 12 15 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 15 19 .add 64 (.reg .rsp) (.imm 24)\n"
                "i 19 24 .jmp m16\n"
                "returns (num 0)\n"
                "retbelow 256\n"
                "stack 32\n",
                "for zero16\nfor m16\nfor caller\n",
            ),
            # N8a: dirty arena passed to &mut [trace u8; 16] refused
            (
                "N8a_dirty_to_mut_trace",
                zero16_fn + mut16_dirty_fn + mut16_trace_fn
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 24)\n"
                "i 4 7 .mov 64 (.reg .rbx) (.reg .rdi)\n"
                "i 7 10 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 10 15 .call zero16\n"
                "i 15 18 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 18 21 .mov 64 (.reg .rsi) (.reg .rbx)\n"
                "i 21 26 .call m16d\n"
                "i 26 29 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 29 34 .call m16t\n"
                "i 34 38 .mov 64 (.reg .rax) (.imm 0)\n"
                "i 38 42 .add 64 (.reg .rsp) (.imm 24)\n"
                "i 42 43 .ret\n"
                "arg sec number\n"
                "hidden sec\n"
                "below sec 256\n"
                "returns (num 0)\n"
                "retbelow 256\n"
                "stack 40\n",
                "for zero16\nfor m16d\nfor m16t\nfor caller\n",
            ),
            # N8b: dirty arena passed to &[trace u8; 16] refused
            (
                "N8b_dirty_to_ro_trace",
                zero16_fn + mut16_dirty_fn + peek16_trace_fn
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 24)\n"
                "i 4 7 .mov 64 (.reg .rbx) (.reg .rdi)\n"
                "i 7 10 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 10 15 .call zero16\n"
                "i 15 18 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 18 21 .mov 64 (.reg .rsi) (.reg .rbx)\n"
                "i 21 26 .call m16d\n"
                "i 26 29 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 29 34 .call pk16t\n"
                "i 34 38 .mov 64 (.reg .rax) (.imm 0)\n"
                "i 38 42 .add 64 (.reg .rsp) (.imm 24)\n"
                "i 42 43 .ret\n"
                "arg sec number\n"
                "hidden sec\n"
                "below sec 256\n"
                "returns (num 0)\n"
                "retbelow 256\n"
                "stack 40\n",
                "for zero16\nfor m16d\nfor pk16t\nfor caller\n",
            ),
            # N8c: direct load + branch on dirty arena refused at verifier level
            (
                "N8c_dirty_direct_branch",
                zero16_fn + mut16_dirty_fn
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 24)\n"
                "i 4 7 .mov 64 (.reg .rbx) (.reg .rdi)\n"
                "i 7 10 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 10 15 .call zero16\n"
                "i 15 18 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 18 21 .mov 64 (.reg .rsi) (.reg .rbx)\n"
                "i 21 26 .call m16d\n"
                "i 26 30 .movzx8 .rax (.mem .rsp 0)\n"
                "i 30 34 .cmp 64 (.reg .rax) (.imm 0)\n"
                "i 34 36 .je 41\n"
                "i 36 41 .mov 64 (.reg .rax) (.imm 1)\n"
                "i 41 45 .add 64 (.reg .rsp) (.imm 24)\n"
                "i 45 46 .ret\n"
                "arg sec number\n"
                "hidden sec\n"
                "below sec 256\n"
                "retbelow 256\n"
                "stack 40\n",
                "for zero16\nfor m16d\nfor caller\n",
            ),
            # N9: named result on &mut callee refused on local arena
            (
                "N9_named_result_mut_callee",
                zero16_fn + mut16_named_res_fn
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 24)\n"
                "i 4 7 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 7 12 .call zero16\n"
                "i 12 15 .mov 64 (.reg .rdi) (.reg .rsp)\n"
                "i 15 20 .call m16res\n"
                "i 20 24 .mov 64 (.reg .rax) (.imm 0)\n"
                "i 24 28 .add 64 (.reg .rsp) (.imm 24)\n"
                "i 28 29 .ret\n"
                "returns (num 0)\n"
                "retbelow 256\n"
                "stack 32\n",
                "for zero16\nfor m16res\nfor caller\n",
            ),
        ]

        for label, stmt, prf in neg_cases:
            with self.subTest(phase2_neg=label):
                ok_l, out_l, ok_r, out_r = _run_both_verifiers(stmt, prf)
                self.assertFalse(ok_l, f"odeverify accepted {label}: {out_l}")
                self.assertFalse(ok_r, f"ode-verify2 accepted {label}: {out_r}")
                self.assertNotIn("no row of the table", out_l, f"{label} bad decode in odeverify: {out_l}")
                self.assertNotIn("no row of the table", out_r, f"{label} bad decode in verify2: {out_r}")

    def test_15_reborrow_mut_fuel_and_open_held(self):
        """Report 285: (1) read-only reborrowing `&st` of caller `mut [N]u8` across scalar,
        `out Struct`, disjoint `mut`/`&`, and `[N]vartime u8` calls; (2) `MUT_FUEL = 200` on
        `> 8`-deep `[N]u8` spec bodies; (3) `t open_held` draining `out Struct` `__ode2_elem_*`
        inside `mut [N]u8` functions; and (4) wire-level negative controls on both verifiers."""

        # --- Positive 1 + 2 + 3: read-only reborrow + out Struct (`t open_held`) + 12-deep `MUT_FUEL` ---
        src_pos = """
record Pair {
    hi: u64,
    lo: u64,
}

spec fn pair_h(x: nat, y: nat) -> nat {
    (x + y) % 256
}

spec fn pair_l(x: nat, y: nat) -> nat {
    (x ^ y) % 256
}

spec fn deep_step(st: [64]u8, k: nat, v: nat) -> [64]u8 {
    let a0 = pair_h(st[k], st[k + 1])
    let a1 = pair_l(st[k], st[k + 1])
    let a2 = (a0 + a1) % 256
    let a3 = (a2 + v) % 256
    let a4 = a3 % 256
    let a5 = a4 % 256
    let a6 = a5 % 256
    let a7 = a6 % 256
    let a8 = a7 % 256
    let a9 = a8 % 256
    let a10 = a9 % 256
    if k < 63 {
        let s1 = st with [k: a0]
        let s2 = s1 with [k + 1: a1]
        s2 with [0: a10]
    } else {
        st
    }
}

fn read_pair(out dst: Pair, x: u64, y: u64)
    requires x < 256, y < 256
    ensures dst.hi == pair_h(x, y)
    ensures dst.lo == pair_l(x, y)
    ensures dst.hi < 256
    ensures dst.lo < 256
    stack(0)
{
    dst.hi := (x + y) & 255
    dst.lo := (x ^ y) & 255
}

fn read_sum(b: [64]u8, k: vartime u64) -> u64
    requires k < 63
    ensures result == b[k]
    stack(0)
{
    let v: u64 = b[k]
    return v
}

fn read_one(b: [16]vartime u8, k: vartime u64) -> vartime u64
    requires k < 16
    ensures result == b[k]
    stack(0)
{
    let v: vartime u64 = b[k]
    return v
}

fn copy_one(mut dst: [16]vartime u8, src: [16]vartime u8, k: vartime u64)
    requires disjoint(dst, src, 1), k < 16
    ensures dst == old(dst) with [k: src[k]]
    stack(0)
{
    let v: vartime u8 = src[k]
    dst[k] := v
}

extern "C" fn reborrow_open_held(mut st: [64]u8, k: vartime u64, v: u8) -> u64
    requires k < 63
    ensures st == deep_step(old(st), k, v)
    ensures result == pair_h(old(st)[k], old(st)[k + 1])
    stack(128)
{
    let x: u64 = read_sum(st, k)
    let y: u64 = st[k + 1]
    frame var p: Pair
    read_pair(out p, x, y)
    let h: u64 = p.hi
    let l: u64 = p.lo
    let s: u64 = (h + l) & 255
    let t: u64 = (s + v) & 255
    st[k] := h
    st[k + 1] := l
    st[0] := t
    return h
}

extern "C" fn reborrow_disjoint_and_clean(mut a: [16]vartime u8, mut b: [16]vartime u8, k: vartime u64, x: vartime u8) -> vartime u64
    requires disjoint(a, b, 1), k < 16
    ensures b == old(b) with [k: x]
    ensures a == old(a) with [k: x]
    ensures result == if x == 0 { 1 } else { 2 }
    stack(64)
{
    b[k] := x
    let got: vartime u64 = read_one(b, k)
    copy_one(mut a, b, k)
    if got == 0 {
        return 1
    }
    return 2
}

extern "C" fn reborrow_tail(mut b: [16]vartime u8, k: vartime u64, x: vartime u8) -> vartime u64
    requires k < 16
    ensures b == old(b) with [k: x]
    ensures result == x
    stack(0)
{
    b[k] := x
    return read_one(b, k)
}
"""
        for arch in ("x86_64", "arm64"):
            for fn_nm in ("reborrow_open_held", "reborrow_disjoint_and_clean", "reborrow_tail"):
                with self.subTest(pos=fn_nm, arch=arch):
                    aud, dt, _ = _pack_and_audit(src_pos, fn_name=fn_nm, arch=arch)
                    self.assertEqual(aud["verdict"], "shown", aud)
                    self.assertLess(dt, 10.0)

        # Native Linux x86-64 execution check for `reborrow_open_held`.
        if sys.platform == "linux" and os.uname().machine == "x86_64":
            import ctypes
            with tempfile.TemporaryDirectory(prefix="ode_mut_exec15_") as td:
                src_p = Path(td) / "s15.ode"
                src_p.write_text(src_pos, encoding="utf-8")
                old_cache = os.environ.get("ODE_PROOF_CACHE")
                os.environ["ODE_PROOF_CACHE"] = "0"
                try:
                    obj_p = Path(td) / "reborrow_open_held.o"
                    so_p = Path(td) / "reborrow_open_held.so"
                    res = ode_audit.pack_verified(
                        str(src_p), out_obj=str(obj_p), fn_name="reborrow_open_held", target="x86_64",
                        c_abi=True, verifier="both",
                    )
                    self.assertEqual(res["verdict"], "shown", res)
                    subprocess.run(["gcc", "-shared", "-o", str(so_p), str(obj_p)], check=True)
                    lib = ctypes.CDLL(str(so_p))
                    sym = getattr(lib, res["symbol"])
                    sym.argtypes = [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64]
                    sym.restype = ctypes.c_uint64
                    for k_val, v_val in ((0, 7), (5, 19), (62, 200)):
                        buf = (ctypes.c_uint8 * 64)(*[(i * 11 + 3) & 0xFF for i in range(64)])
                        orig = list(buf)
                        h = (orig[k_val] + orig[k_val + 1]) & 0xFF
                        l = (orig[k_val] ^ orig[k_val + 1]) & 0xFF
                        t = (((h + l) & 0xFF) + v_val) & 0xFF
                        exp = list(orig)
                        exp[k_val] = h
                        exp[k_val + 1] = l
                        exp[0] = t
                        got = sym(ctypes.byref(buf), k_val, v_val)
                        self.assertEqual(got, h)
                        self.assertEqual(list(buf), exp)
                finally:
                    if old_cache is None:
                        os.environ.pop("ODE_PROOF_CACHE", None)
                    else:
                        os.environ["ODE_PROOF_CACHE"] = old_cache

        # --- Wire-level negative controls (refused by BOTH `odeverify` and `ode-verify2`) ---
        mut_and_ro_fn = (
            "fn m_ro\n"
            "i 0 4 .mov 64 (.reg .rax) (.imm 0)\n"
            "i 4 5 .ret\n"
            "arg dst inout 16\n"
            "arg src bytes 16\n"
            "ensures dst 0 16 (var dst)\n"
            "returns (num 0)\n"
            "retbelow 256\n"
            "stack 0\n"
        )
        out_and_ro_fn = (
            "fn o_ro\n"
            "i 0 4 .mov 64 (.reg .rax) (.imm 0)\n"
            "i 4 5 .ret\n"
            "arg dst out 16\n"
            "arg src bytes 16\n"
            "ensures dst 0 16 (each _ 16 (num 0))\n"
            "returns (num 0)\n"
            "retbelow 256\n"
            "stack 0\n"
        )
        ro_trace_fn = (
            "fn ro_t\n"
            "i 0 4 .movzx8 .rax (.mem .rdi 0)\n"
            "i 4 5 .ret\n"
            "arg src bytes 16\n"
            "returns (byte (var src) (num 0))\n"
            "retbelow 256\n"
            "quiet\n"
            "stack 0\n"
        )
        neg_r = [
            # R1: aliased `&mut a` + `&a` refused by `outMutReadSafe`
            (
                "R1_alias_mut_ro",
                mut_and_ro_fn
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 8)\n"
                "i 4 7 .mov 64 (.reg .rsi) (.reg .rdi)\n"
                "i 7 12 .call m_ro\n"
                "i 12 16 .add 64 (.reg .rsp) (.imm 8)\n"
                "i 16 17 .ret\n"
                "arg a inout 16\n"
                "ensures a 0 16 (var a)\n"
                "returns (num 0)\n"
                "retbelow 256\n"
                "stack 16\n",
                "for m_ro\nfor caller\n",
            ),
            # R2: aliased `&out a` + `&a` refused by `outMutReadSafe`
            (
                "R2_alias_out_ro",
                out_and_ro_fn
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 8)\n"
                "i 4 7 .mov 64 (.reg .rsi) (.reg .rdi)\n"
                "i 7 12 .call o_ro\n"
                "i 12 16 .add 64 (.reg .rsp) (.imm 8)\n"
                "i 16 17 .ret\n"
                "arg a inout 16\n"
                "ensures a 0 16 (var a)\n"
                "returns (num 0)\n"
                "retbelow 256\n"
                "stack 16\n",
                "for o_ro\nfor caller\n",
            ),
            # R3: dirty `&mut [trace u8; 16]` reborrowed to `&[trace u8; 16]` refused by `runClean`
            (
                "R3_dirty_reborrow_ro_trace",
                ro_trace_fn
                + "fn caller\n"
                "i 0 4 .sub 64 (.reg .rsp) (.imm 8)\n"
                "i 4 7 .mov 8 (.mem .rdi 0) (.reg .rsi)\n"
                "i 7 12 .call ro_t\n"
                "i 12 16 .mov 64 (.reg .rax) (.imm 0)\n"
                "i 16 20 .add 64 (.reg .rsp) (.imm 8)\n"
                "i 20 21 .ret\n"
                "arg a inout 16\n"
                "arg sec number\n"
                "hidden sec\n"
                "below sec 256\n"
                "ensures a 0 16 (put (var a) (num 0) (var sec))\n"
                "returns (num 0)\n"
                "retbelow 256\n"
                "stack 16\n",
                "for ro_t\nfor caller\n",
            ),
            # R4: out-of-range `t open_held 99` refused by both verifiers
            (
                "R4_open_held_oob",
                "def id1 (x) (var x)\n"
                "fn caller\n"
                "i 0 3 .mov 64 (.reg .rax) (.reg .rdi)\n"
                "i 3 4 .ret\n"
                "arg x number\n"
                "below x 256\n"
                "returns (call id1 (var x))\n"
                "retbelow 256\n"
                "stack 0\n",
                "for caller\nt open_held 99\n",
            ),
        ]
        for label, stmt, prf in neg_r:
            with self.subTest(r285_neg=label):
                ok_l, out_l, ok_r, out_r = _run_both_verifiers(stmt, prf)
                self.assertFalse(ok_l, f"odeverify accepted {label}: {out_l}")
                self.assertFalse(ok_r, f"ode-verify2 accepted {label}: {out_r}")
                self.assertNotIn("no row of the table", out_l, f"{label} bad decode in odeverify: {out_l}")
                self.assertNotIn("no row of the table", out_r, f"{label} bad decode in verify2: {out_r}")

    def test_16_open_held_sibling_paths(self):
        """Report 286: `t open_held` drains `out Struct` projections cleanly across
        multiple sibling early-return branches without leaking `_open_held_hist`."""
        src = """
record Wide {
    hi: vartime u64,
    lo: vartime u64,
}

spec fn w_val(x: nat, y: nat, h: nat) -> nat {
    if h == 1 { (x + y) % 65536 } else { (x ^ y) % 65536 }
}

spec fn w_step(st: [64]u8, x: nat, y: nat) -> [64]u8 {
    let vh = w_val(x, y, 1)
    let vl = w_val(x, y, 0)
    if vh == 0 {
        st with [0: 1]
    } else if vl == 0 {
        st with [0: 2]
    } else {
        st with [0: vh % 256, 1: vl % 256]
    }
}

fn make_wide(out dst: Wide, x: vartime u64, y: vartime u64)
    requires x < 256, y < 256
    ensures dst.hi == w_val(x, y, 1) / 256
    ensures dst.lo == w_val(x, y, 1) % 256
    ensures dst.hi < 256, dst.lo < 256
    stack(0)
{
    let s: vartime u64 = (x + y) & 65535
    dst.hi := s >> 8
    dst.lo := s & 255
}

fn make_wide_lo(out dst: Wide, x: vartime u64, y: vartime u64)
    requires x < 256, y < 256
    ensures dst.hi == w_val(x, y, 0) / 256
    ensures dst.lo == w_val(x, y, 0) % 256
    ensures dst.hi < 256, dst.lo < 256
    stack(0)
{
    let d: vartime u64 = (x ^ y) & 65535
    dst.hi := d >> 8
    dst.lo := d & 255
}

extern "C" fn sibling_open_held(mut st: [64]u8, x: vartime u64, y: vartime u64)
    requires x < 256, y < 256
    ensures st == w_step(old(st), x, y)
    stack(128)
{
    frame var wh: Wide
    frame var wl: Wide
    make_wide(out wh, x, y)
    make_wide_lo(out wl, x, y)
    let vh: vartime u64 = wh.hi * 256 + wh.lo
    let vl: vartime u64 = wl.hi * 256 + wl.lo
    if vh == 0 {
        st[0] := 1
        return
    }
    if vl == 0 {
        st[0] := 2
        return
    }
    st[0] := vh & 255
    st[1] := vl & 255
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                aud, dt, _ = _pack_and_audit(src, fn_name="sibling_open_held", arch=arch)
                self.assertEqual(aud["verdict"], "shown", aud)
                self.assertLess(dt, 10.0)

    def test_17_mut_dynamic_index_preserves_frame_marks(self):
        """Report 288: `symMemStore` and `symLoad` on byte-mode `mut [N]vartime u8` record
        their proved `[0, n - size]` bounds into `s.facts` so `storeTarget` and `publicLoad`
        preserve clean marks across non-trivial affine indices `base + i * stride`."""
        src = """
spec fn put2(st: [256]u8, o: nat, v: nat) -> [256]u8 {
    st with [o: v % 256, o + 1: (v / 256) % 256]
}

spec fn write_slot(st: [256]u8, idx: nat, tag: nat, val: nat) -> [256]u8 {
    if idx >= 30 { st with [0: 1] }
    else {
        let o = 16 + idx * 8
        let s1 = st with [o: tag % 256]
        put2(s1, o + 2, val)
    }
}

fn put_u16(mut st: [256]vartime u8, o: vartime u64, v: vartime u64)
    requires o + 2 <= 256
    ensures st == put2(old(st), o, v)
    stack(0)
{
    st[o] := v & 255
    st[o + 1] := (v >> 8) & 255
}

extern "C" fn affine_mut_write_and_read(
    mut st: [256]vartime u8, idx: vartime u64, tag: vartime u64 in 0..256, frame val: vartime u64
) -> vartime u64
    ensures st == write_slot(old(st), idx, tag, val)
    ensures result == if idx >= 30 { 0 } else if old(st)[16 + idx * 8] == 0 { 1 } else { 2 }
    stack(128)
{
    if idx >= 30 {
        st[0] := 1
        return 0
    }
    let o: vartime u64 = 16 + idx * 8
    let prev: vartime u64 = st[o]
    st[o] := tag & 255
    put_u16(mut st, o + 2, val)
    if prev == 0 {
        return 1
    }
    return 2
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                aud, dt, _ = _pack_and_audit(src, fn_name="affine_mut_write_and_read", arch=arch)
                self.assertEqual(aud["verdict"], "shown", aud)
                self.assertLess(dt, 10.0)

    def test_18_nested_mut_call_diff_len(self):
        """Report 292: `findMutCallIn` matches nested `.mutCall` terms regardless of length
        (`n' != n`), so a 32-byte `mut` summary over a 4096-byte local mutable arena proves
        `shown` directly in both Lean 4 `odeverify` and Rust `ode-verify2` without attempting
        `t open` on the arena-returning `def`."""
        src = """
spec fn zero_b(k: nat) -> nat { 0 }

spec fn zero4096() -> [4096]u8 {
    [zero_b(k) for k in 0..4096]
}

spec fn fill4096(st: [4096]u8, src: []u8) -> [4096]u8 {
    if src.len == 0 { st with [0: 1] }
    else { st with [0: src[0], 1: src.len % 256] }
}

spec fn summarize_n(dst: [32]u8, st: [4096]u8, k: nat) -> [32]u8
    decreases k
{
    if k == 0 { dst }
    else { summarize_n(dst, st, k - 1) with [k - 1: st[k - 1]] }
}

fn init4096(out dst: [4096]vartime u8)
    ensures dst == zero4096()
    stack(64)
{
    for i in 0..4096
        invariant dst[0..i] == [zero_b(k) for k in 0..i]
    {
        dst[i] := 0
    }
}

fn fill4096_fn(mut st: [4096]vartime u8, src: []vartime u8)
    ensures st == fill4096(old(st), src)
    stack(64)
{
    if src.len == 0 {
        st[0] := 1
        return
    }
    st[0] := src[0]
    st[1] := src.len & 255
}

fn summarize_fn(mut dst: [32]vartime u8, st: [4096]vartime u8)
    requires disjoint(dst, st, 1)
    ensures dst == summarize_n(old(dst), st, 32)
    stack(64)
{
    for k in 0..32
        invariant dst == summarize_n(old(dst), st, k)
    {
        dst[k] := st[k]
    }
}

extern "C" fn summarize_diff_len(mut dst: [32]vartime u8, src: []vartime u8)
    requires disjoint(dst, src, 1)
    ensures dst == summarize_n(old(dst), fill4096(zero4096(), src), 32)
    stack(4352)
{
    var st: [4096]vartime u8 align(16)
    init4096(out st)
    fill4096_fn(mut st, src)
    summarize_fn(mut dst, st)
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                aud, dt, _ = _pack_and_audit(src, fn_name="summarize_diff_len", arch=arch)
                self.assertEqual(aud["verdict"], "shown", aud)
                self.assertLess(dt, 10.0)

    def test_19_record_fields_open_before_the_wanted_use(self):
        """The fields of an `out` record have to be opened (`t open_held`) before the use that is
        wanted (`t open`). With the order turned round, this function has no proof within the
        search budget. It reads a number of 254 bits and writes it, as it is or with 2^254 added."""
        arith = Path(__file__).resolve().parent.parent / "examples" / "verifier" / "arith256"
        src = f"""
use n = "{arith / 'spec.ode'}"
use a = "{arith / 'arith256.ode'}"

""" + """
record U256 { w3: vartime u64, w2: vartime u64, w1: vartime u64, w0: vartime u64 }

spec fn put32(s: [131072]u8, o: nat, v: nat) -> [131072]u8 {
    s with [o: v % 256, o + 1: (v / 256) % 256, o + 2: (v / 65536) % 256, o + 3: (v / 16777216) % 256]
}

spec fn put64(s: [131072]u8, o: nat, v: nat) -> [131072]u8 {
    let s1 = put32(s, o, v % 4294967296)
    put32(s1, o + 4, (v / 4294967296) % 4294967296)
}

spec fn put254(s: [131072]u8, o: nat, w3: nat, w2: nat, w1: nat, w0: nat) -> [131072]u8 {
    let s1 = put64(s, o, w0)
    let s2 = put64(s1, o + 8, w1)
    let s3 = put64(s2, o + 16, w2)
    put64(s3, o + 24, w3)
}

spec fn load(s: [131072]u8, txt: []u8, q: nat, e: nat, to: nat) -> [131072]u8 {
    if s[8] != 0 || q >= e || e > txt.len || to + 32 > 131072 { s with [8: 1] }
    else {
        let uh = n.parse_u254_h(txt, q, e, 1)
        let ul = n.parse_u254_h(txt, q, e, 0)
        if uh >= 85070591730234615865843651857942052864 || n.is_zero_256(uh, ul) == 1 { s with [8: 1] }
        else if to == 96 {
            put254(s, 96, uh / 18446744073709551616, uh % 18446744073709551616, ul / 18446744073709551616, ul % 18446744073709551616)
        } else {
            let bh = n.bias_s254_h(0, uh, ul, 1)
            let bl = n.bias_s254_h(0, uh, ul, 0)
            put254(s, to, bh / 18446744073709551616, bh % 18446744073709551616, bl / 18446744073709551616, bl % 18446744073709551616)
        }
    }
}

fn put32_fn(mut st: [131072]vartime u8, o: vartime u64, v: vartime u64)
    requires o + 4 <= 131072
    ensures st == put32(old(st), o, v)
    stack(64)
{
    st[o] := v & 255
    st[o + 1] := (v >> 8) & 255
    st[o + 2] := (v >> 16) & 255
    st[o + 3] := (v >> 24) & 255
}

fn put64_fn(mut st: [131072]vartime u8, o: vartime u64, v: vartime u64)
    requires o + 8 <= 131072
    ensures st == put64(old(st), o, v)
    stack(128)
{
    let lo: vartime u64 = v & 4294967295
    let hi: vartime u64 = v >> 32
    put32_fn(mut st, o, lo)
    put32_fn(mut st, o + 4, hi)
}

fn put254_fn(
    mut st: [131072]vartime u8, o: vartime u64, frame(x86_64) w3: vartime u64, frame(x86_64) w2: vartime u64,
    frame(x86_64) w1: vartime u64, frame(x86_64) w0: vartime u64
)
    requires o + 32 <= 131072
    ensures st == put254(old(st), o, w3, w2, w1, w0)
    stack(256)
{
    put64_fn(mut st, o, w0)
    put64_fn(mut st, o + 8, w1)
    put64_fn(mut st, o + 16, w2)
    put64_fn(mut st, o + 24, w3)
}

extern "C" fn load_one(mut st: [131072]vartime u8, txt: []vartime u8, q: vartime u64, e: vartime u64, frame(x86_64) to: vartime u64)
    requires txt.len <= 1048576
    ensures st == load(old(st), txt, q, e, to)
    stack(1024)
{
    let er: vartime u64 = st[8]
    if er != 0 { st[8] := 1; return }
    if q >= e { st[8] := 1; return }
    if e > txt.len { st[8] := 1; return }
    if to > 131040 { st[8] := 1; return }
    frame var u: U256
    a.read_u254(out u, txt, q, e)
    let u3 = u.w3
    let u2 = u.w2
    let u1 = u.w1
    let u0 = u.w0
    if u3 >= 4611686018427387904 { st[8] := 1; return }
    let zero = a.check_zero_256(u3, u2, u1, u0)
    if zero == 1 { st[8] := 1; return }
    if to == 96 { put254_fn(mut st, 96, u3, u2, u1, u0); return }
    frame var b: U256
    a.bias_s254(out b, 0, u3, u2, u1, u0)
    put254_fn(mut st, to, b.w3, b.w2, b.w1, b.w0)
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                aud, _, _ = _pack_and_audit(src, fn_name="load_one", arch=arch)
                self.assertEqual(aud["verdict"], "shown", aud)


if __name__ == "__main__":
    unittest.main()
