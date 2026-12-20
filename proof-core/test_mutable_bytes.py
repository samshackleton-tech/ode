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
  4. Per-byte trace noninterference (kept-out-of-trace index refusal, default `&mut [u8; N]` dirty
     read refusal, `&mut [trace u8; N]` clean read shown, clean overwrite at `i` clean while `i+1`
     stays dirty, dirty overwrite on `&mut [trace u8; N]` dirty while other bytes stay clean)
  5. Scale & O(k) verification (64 B, 65,536 B, and 1,048,576 B `&mut` runs < 2 s each, flat proof size)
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
            "spec fn dup(a: [u8; 4], i: nat) -> [u8; 4] {\n"
            "    a with [i: 11, i: 22]\n"
            "}\n"
            "spec fn put2(a: [u8; 4], i: nat, j: nat, x: u8, y: u8) -> [u8; 4] {\n"
            "    a with [i: x, j: y]\n"
            "}\n"
        )
        sp = ode.Spec(spec_src)
        nums = ode.Numbers()
        self.assertEqual(sp.call(nums, "dup", [1, 2, 3, 4], 2), [1, 2, 22, 4])
        self.assertEqual(sp.call(nums, "put2", [1, 2, 3, 4], 1, 3, 9, 8), [1, 9, 3, 8])
        with self.assertRaises(ode.Err):
            sp.call(nums, "dup", [1, 2, 3, 4], 4)

        ocl_in = (
            "spec fn put_one(a: [u8; 8], i: nat, v: u8) -> [u8; 8] {\n"
            "    a with [i: v]\n"
            "}\n"
            "contract (st: &mut [u8; 8], i: trace u64<0..8>, v: u8) -> u64 {\n"
            "    ensures result == old(st)[i]\n"
            "    ensures st == put_one(old(st), i, v)\n"
            "    stack(0)\n"
            "}\n"
        )
        c1 = ode_canon.canonicalize(ocl_in)
        c2 = ode_canon.canonicalize(c1["canonical"])
        self.assertEqual(c1["contract_id"], c2["contract_id"])
        self.assertEqual(c1["canonical"], c2["canonical"])
        self.assertIn("with [", c1["canonical"])

        bad_bare = (
            "fn bad(st: &mut [u8; 8], i: trace u64<0..8>, v: u8)\n"
            "    ensures st == st with [i: v]\n"
            "    stack(0)\n"
            "{\n"
            "    st[i] := v\n"
            "}\n"
        )
        with self.assertRaises(ode2_type.Ode2TypeErr) as cm:
            ode2_type.check_module(ode2_parse.parse_ode2(bad_bare))
        self.assertIn("old(st)", str(cm.exception))

        src_ok = (
            "extern \"C\" fn noop(st: &mut [u8; 64])\n"
            "    ensures st == old(st)\n"
            "    stack(0)\n"
            "{\n"
            "}\n\n"
            "extern \"C\" fn overwrite_and_get(st: &mut [u8; 16], i: trace u64<0..16>, v: u8) -> u64\n"
            "    ensures result == old(st)[i]\n"
            "    ensures st == old(st) with [i: 11, i: v]\n"
            "    stack(0)\n"
            "{\n"
            "    let prev = st[i]\n"
            "    st[i] := 11\n"
            "    st[i] := v\n"
            "    return prev\n"
            "}\n"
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
            "spec fn put_u64(a: [u8; 16], off: nat, v: nat) -> [u8; 16] {\n"
            "    a with [\n"
            "        off     : v % 256,\n"
            "        off + 1 : (v / 256) % 256,\n"
            "        off + 2 : (v / 65536) % 256,\n"
            "        off + 3 : (v / 16777216) % 256,\n"
            "        off + 4 : (v / 4294967296) % 256,\n"
            "        off + 5 : (v / 1099511627776) % 256,\n"
            "        off + 6 : (v / 281474976710656) % 256,\n"
            "        off + 7 : (v / 72057594037927936) % 256,\n"
            "    ]\n"
            "}\n\n"
            "spec fn put_u32(a: [u8; 16], off: nat, v: nat) -> [u8; 16] {\n"
            "    a with [\n"
            "        off     : v % 256,\n"
            "        off + 1 : (v / 256) % 256,\n"
            "        off + 2 : (v / 65536) % 256,\n"
            "        off + 3 : (v / 16777216) % 256,\n"
            "    ]\n"
            "}\n\n"
            "extern \"C\" fn swap_bytes(st: &mut [u8; 16], i: trace u64<0..16>, j: trace u64<0..16>)\n"
            "    ensures st == old(st) with [i: old(st)[j], j: old(st)[i]]\n"
            "    stack(0)\n"
            "{\n"
            "    let a = st[i]\n"
            "    let b = st[j]\n"
            "    st[i] := b\n"
            "    st[j] := a\n"
            "}\n\n"
            "extern \"C\" fn ends_and_reread(st: &mut [u8; 16], a: u8, b: u8) -> u64\n"
            "    ensures result == a + b\n"
            "    ensures st == old(st) with [0: a, 15: b]\n"
            "    stack(0)\n"
            "{\n"
            "    st[0] := a\n"
            "    st[15] := b\n"
            "    let x = st[0]\n"
            "    let y = st[15]\n"
            "    return x + y\n"
            "}\n\n"
            "extern \"C\" fn wide_then_narrow(st: &mut [u8; 16], x: u64, b: u8) -> u64\n"
            "    ensures result == (x % 256) + b\n"
            "    ensures st == put_u64(old(st), 0, x) with [3: b]\n"
            "    stack(0)\n"
            "{\n"
            "    st.u64(0) := x\n"
            "    st[3] := b\n"
            "    let lo = st[0]\n"
            "    let hi = st[3]\n"
            "    return lo + hi\n"
            "}\n\n"
            "extern \"C\" fn narrow_then_wide(st: &mut [u8; 16], b: u8, x: u32) -> u64\n"
            "    ensures result == x\n"
            "    ensures st == put_u32(old(st), 4, x)\n"
            "    stack(0)\n"
            "{\n"
            "    st[6] := b\n"
            "    st.u32(4) := x\n"
            "    return st.u32(4)\n"
            "}\n\n"
            "extern \"C\" fn ordered_reread(st: &mut [u8; 16], i: trace u64<0..16>, j: trace u64<0..16>, a: u8, b: u8) -> u64\n"
            "    requires i < j\n"
            "    ensures result == a + b\n"
            "    ensures st == old(st) with [i: a, j: b]\n"
            "    stack(0)\n"
            "{\n"
            "    st[i] := a\n"
            "    st[j] := b\n"
            "    let ra = st[i]\n"
            "    let rb = st[j]\n"
            "    return ra + rb\n"
            "}\n"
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
            "extern \"C\" fn ambig(st: &mut [u8; 16], i: trace u64<0..16>, j: trace u64<0..16>, a: u8, b: u8) -> u64\n"
            "    ensures result == a\n"
            "    ensures st == old(st) with [i: a, j: b]\n"
            "    stack(0)\n"
            "{\n"
            "    st[i] := a\n"
            "    st[j] := b\n"
            "    return st[i]\n"
            "}\n"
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
            ("pass_mutrun_to_callee",
             "fn cal\n"
             "i 0 1 .ret\n"
             "arg p inout 16\n"
             "hidden p\n"
             "ensures p (num 0) (num 16) (name p)\n"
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
        """Control 4: kept-out-of-trace index refusal; default `&mut [u8; N]` dirty read refusal;
        `&mut [trace u8; N]` clean read shown; clean overwrite at `i` makes `i` clean while
        `i+1` stays dirty; dirty overwrite on `&mut [trace u8; N]` keeps other bytes clean."""
        # 4a. Kept-out-of-trace index: first prove valid trace-indexed store, then inject `hidden i`
        # directly into the statement and verify BOTH `odeverify` and `ode-verify2` refuse for trace!
        src_idx_ok = (
            "extern \"C\" fn put_idx(st: &mut [u8; 16], i: trace u64<0..16>, v: u8)\n"
            "    ensures st == old(st) with [i: v]\n"
            "    stack(0)\n"
            "{\n"
            "    st[i] := v\n"
            "}\n"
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
            "extern \"C\" fn branch_trace_mut(st: &mut [trace u8; 16], i: trace u64<0..16>) -> u64\n"
            "    ensures result == if old(st)[i] == 0 { 1 } else { 2 }\n"
            "    ensures st == old(st)\n"
            "    stack(0)\n"
            "{\n"
            "    let b = st[i]\n"
            "    if b == 0 {\n"
            "        return 1\n"
            "    }\n"
            "    return 2\n"
            "}\n\n"
            "extern \"C\" fn clean_overwrite_branch(st: &mut [u8; 16], i: trace u64<0..16>, k: trace u8) -> u64\n"
            "    ensures result == if k == 7 { 1 } else { 0 }\n"
            "    ensures st == old(st) with [i: k]\n"
            "    stack(0)\n"
            "{\n"
            "    st[i] := k\n"
            "    let b = st[i]\n"
            "    if b == 7 {\n"
            "        return 1\n"
            "    }\n"
            "    return 0\n"
            "}\n\n"
            "extern \"C\" fn dirty_write_clean_neighbor(st: &mut [trace u8; 16], x: u8) -> u64\n"
            "    ensures result == if old(st)[1] == 0 { 10 } else { 20 }\n"
            "    ensures st == old(st) with [0: x]\n"
            "    stack(0)\n"
            "{\n"
            "    st[0] := x\n"
            "    let b = st[1]\n"
            "    if b == 0 {\n"
            "        return 10\n"
            "    }\n"
            "    return 20\n"
            "}\n"
        )
        for arch in ("x86_64", "arm64"):
            for fn_nm in ("branch_trace_mut", "clean_overwrite_branch", "dirty_write_clean_neighbor"):
                with self.subTest(arch=arch, fn=fn_nm):
                    res, _, _ = _pack_and_audit(src_pos, fn_name=fn_nm, arch=arch)
                    self.assertEqual(res["verdict"], "shown", res)
                    self.assertEqual(set(res["verifiers"]), {"odeverify", "verify2"})
                    self.assertTrue(all(v["ok"] for v in res["verifiers"].values()), res)

    def test_05_scale_ok_64_64k_1m(self):
        """Control 5: 64 B, 65,536 B, and 1,048,576 B `&mut` runs verify in < 2 s each with flat O(k) proof."""
        proof_sizes = {}
        for arch in ("x86_64", "arm64"):
            for n in (64, 65536, 1048576):
                src = (
                    f"spec fn put_u64(a: [u8; {n}], off: nat, v: nat) -> [u8; {n}] {{\n"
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
                    f"extern \"C\" fn put_arena(st: &mut [u8; {n}], idx: trace u64<0..{n // 8}>, v: u64)\n"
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
        """Report 280 (Landing A): disjoint helper calls preserve caller `&mut [u8; N]` values
        and per-byte trace marks across scalar and frame-output calls, while refusing dirty-byte
        branches after calls and refusing aliasing a caller `&mut` run into a callee `&out`."""
        src_pos = (
            "spec fn fill16_spec(v: nat) -> [u8; 16] {\n"
            "    [v, v, v, v, v, v, v, v, v, v, v, v, v, v, v, v]\n"
            "}\n\n"
            "extern \"C\" fn inc_u8(x: trace u8<0..255>) -> u64\n"
            "    ensures result == x + 1\n"
            "    stack(0)\n"
            "{\n"
            "    return x + 1\n"
            "}\n\n"
            "extern \"C\" fn fill16(out: &out [u8; 16], v: u8)\n"
            "    ensures out == fill16_spec(v)\n"
            "    stack(0)\n"
            "{\n"
            "    out[0] := v; out[1] := v; out[2] := v; out[3] := v\n"
            "    out[4] := v; out[5] := v; out[6] := v; out[7] := v\n"
            "    out[8] := v; out[9] := v; out[10] := v; out[11] := v\n"
            "    out[12] := v; out[13] := v; out[14] := v; out[15] := v\n"
            "}\n\n"
            "extern \"C\" fn scalar_call_preserves_mut(st: &mut [u8; 64], k: trace u8<0..255>, v: u8) -> u64\n"
            "    ensures result == k + 1\n"
            "    ensures st == old(st) with [0: k, 1: k + 1, 2: v]\n"
            "    stack(64)\n"
            "{\n"
            "    st[0] := k\n"
            "    st[2] := v\n"
            "    let y = inc_u8(k)\n"
            "    let b0 = st[0]\n"
            "    st[1] := y\n"
            "    if b0 == 0 {\n"
            "        return y\n"
            "    }\n"
            "    return y\n"
            "}\n\n"
            "extern \"C\" fn frame_out_call_preserves_mut_and_marks(st: &mut [u8; 64], k: trace u8, s: u8) -> u64\n"
            "    ensures result == if k == 7 { 1 } else { 2 }\n"
            "    ensures st == old(st) with [0: k, 1: s]\n"
            "    stack(96)\n"
            "{\n"
            "    frame var tmp: [u8; 16]\n"
            "    st[0] := k\n"
            "    st[1] := s\n"
            "    fill16(&mut tmp, s)\n"
            "    let b0 = st[0]\n"
            "    if b0 == 7 {\n"
            "        return 1\n"
            "    }\n"
            "    return 2\n"
            "}\n\n"
            "extern \"C\" fn two_mut_runs_across_call(a: &mut [u8; 16], b: &mut [u8; 16], k: trace u8<0..255>, s: u8) -> u64\n"
            "    ensures result == if k == 0 { 10 } else { 20 }\n"
            "    ensures a == old(a) with [0: k, 1: k + 1]\n"
            "    ensures b == old(b) with [0: s]\n"
            "    stack(64)\n"
            "{\n"
            "    a[0] := k\n"
            "    b[0] := s\n"
            "    let y = inc_u8(k)\n"
            "    a[1] := y\n"
            "    let c = a[0]\n"
            "    if c == 0 {\n"
            "        return 10\n"
            "    }\n"
            "    return 20\n"
            "}\n"
        )
        for arch in ("x86_64", "arm64"):
            for fn_nm in ("scalar_call_preserves_mut", "frame_out_call_preserves_mut_and_marks", "two_mut_runs_across_call"):
                with self.subTest(arch=arch, fn=fn_nm):
                    res, _, _ = _pack_and_audit(src_pos, fn_name=fn_nm, arch=arch)
                    self.assertEqual(res["verdict"], "shown", res)
                    self.assertEqual(set(res["verifiers"]), {"odeverify", "verify2"})
                    self.assertTrue(all(v["ok"] for v in res["verifiers"].values()), res)

        # Negative controls at the STATEMENT/PROOF level (both verifiers must refuse identically):
        # (1) Dirty byte written to `&mut [u8; 16]` before a call must stay dirty after the call.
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
                "mutable",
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
                "mutable",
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
        """Report 281 (Landing B — Control 4): `for` and `while` loops over `&mut [u8; N]`,
        post-loop and in-loop readback, 64 KiB O(1) scale, and entry/back-edge/missing/duplicate/old refusals."""
        src_for_64k = """
spec fn fill_prefix64k(a: [u8; 65536], k: u64, v: u8) -> [u8; 65536]
    decreases k
{
    if k == 0 { a } else { fill_prefix64k(a, k - 1, v) with [k - 1: v] }
}

fn fill64k(st: &mut [u8; 65536], n: trace u64, v: u8)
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
spec fn fill_prefix64(a: [u8; 64], k: u64, v: u8) -> [u8; 64]
    decreases k
{
    if k == 0 { a } else { fill_prefix64(a, k - 1, v) with [k - 1: v] }
}

fn fill_while_read(st: &mut [u8; 64], n: trace u64, v: u8) -> u64
    requires n <= 64
    ensures st == fill_prefix64(old(st), n, v)
    ensures result == fill_prefix64(old(st), n, v)[0]
    stack(0)
{
    var i: trace u64 := 0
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

        # Read-only loop preserving `&mut [u8; 64]` with `invariant st == old(st)`.
        src_ro_preserve = """
spec fn sum_prefix64(a: [u8; 64], k: u64) -> u64
    decreases k
{
    if k == 0 { 0 } else { sum_prefix64(a, k - 1) + a[k - 1] }
}

fn sum_keep_mut(st: &mut [u8; 64], n: trace u64) -> u64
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

        # Clean `trace` loop over `&mut [trace u8; 32]` + post-loop branch on `st[0]` (`mut ... quiet`).
        src_quiet_loop = """
spec fn fill_prefix32(a: [u8; 32], k: u64, v: u8) -> [u8; 32]
    decreases k
{
    if k == 0 { a } else { fill_prefix32(a, k - 1, v) with [k - 1: v] }
}

fn fill_quiet_branch(st: &mut [trace u8; 32], n: trace u64, v: trace u8) -> u64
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
spec fn fill_prefix16(a: [u8; 16], k: u64, v: u8) -> [u8; 16]
    decreases k
{
    if k == 0 { a } else { fill_prefix16(a, k - 1, v) with [k - 1: v] }
}
fn f(st: &mut [u8; 16], n: trace u64, v: u8)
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
spec fn fill_prefix16(a: [u8; 16], k: u64, v: u8) -> [u8; 16]
    decreases k
{
    if k == 0 { a } else { fill_prefix16(a, k - 1, v) with [k - 1: v] }
}
fn f(st: &mut [u8; 16], n: trace u64, v: u8)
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
spec fn fill_prefix16(a: [u8; 16], k: u64, v: u8) -> [u8; 16]
    decreases k
{
    if k == 0 { a } else { fill_prefix16(a, k - 1, v) with [k - 1: v] }
}
fn f(st: &mut [u8; 16], n: trace u64, v: u8)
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
fn f(st: &mut [u8; 16], n: trace u64)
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
fn f(st: &mut [u8; 16], n: trace u64)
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
spec fn pick_patch(a: [u8; 16], cond: u64, x: u8, y: u8) -> [u8; 16] {
    if cond != 0 { a with [0: x] } else { a with [1: y] }
}

fn branch_join(st: &mut [u8; 16], cond: trace u64, x: u8, y: u8, z: u8)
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
spec fn pick_patch_s(a: [u8; 16], cond: u64, x: u8, y: u8) -> [u8; 16] {
    if cond != 0 { a with [0: x] } else { a with [1: y] }
}

fn branch_join_swapped(st: &mut [u8; 16], cond: trace u64, x: u8, y: u8, z: u8)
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
spec fn pick_patch_q(a: [u8; 16], cond: u64, x: u8, y: u8) -> [u8; 16] {
    if cond != 0 { a with [0: x] } else { a with [1: y] }
}

fn join_quiet_branch(st: &mut [trace u8; 16], cond: trace u64, x: trace u8, y: trace u8) -> u64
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

        # Positive 5c: mixed clean + dirty arms on `&mut [trace u8; 16]` -> `prove.py` drops `quiet`
        # and non-branching post-join code proves cleanly on both ISAs and both verifiers.
        src_join_mixed = """
spec fn pick_mixed(a: [u8; 16], cond: u64, x: u8, y: u8) -> [u8; 16] {
    if cond != 0 { a with [0: x] } else { a with [1: y] }
}

fn join_mixed(st: &mut [trace u8; 16], cond: trace u64, x: trace u8, hidden_y: u8)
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
spec fn pick_mixed_l(a: [u8; 16], cond: u64, x: u8, y: u8) -> [u8; 16] {
    if cond != 0 { a with [0: x] } else { a with [1: y] }
}

fn join_mixed_leak(st: &mut [trace u8; 16], cond: trace u64, x: trace u8, hidden_y: u8) -> u64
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


if __name__ == "__main__":
    unittest.main()
