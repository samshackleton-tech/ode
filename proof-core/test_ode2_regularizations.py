#!/usr/bin/env python3
"""Causal end-to-end tests for the four Ode 2.0 core verifier regularizations & diagnostics:
1. Uniform strided runs `(off, len, elemBytes in {1, 2, 4, 8})` + `le_bytes(eb, ...)` + 3-tuple `frq`.
2. Pre-join `wrote` & `range` preservation + `drop_wrote` fallback (complementing `test_framed_output_loops.py`).
3. Combined `&out` + single scalar return at byte-output callees (including caller-frame and caller-out).
4. 64-bit wrapping multiplication (`*%` / `imul64_rr` / `mul_rrr` / `mul64`).
5. `ProveMain` outer-`spec fn` unfold-stack location diagnostic.
"""
import os
import re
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
ODEPROVE_BIN = os.path.join(HERE, ".lake", "build", "bin", "odeprove")
VERIFY2_BIN = os.path.join(HERE, "verify2-rs", "target", "release", "ode-verify2")
VERIFIER = "both" if os.path.exists(VERIFY2_BIN) else "odeverify"


def _pack(src, fn_name=None, target="x86_64", verifier=VERIFIER, keep_artifacts=False):
    with tempfile.TemporaryDirectory() as td:
        src_p = os.path.join(td, "t.ode")
        obj_p = os.path.join(td, "t.o")
        prf_p = os.path.join(td, "t.proof")
        with open(src_p, "w", encoding="utf-8") as f:
            f.write(src)
        res = ode_audit.pack_verified(
            src_p,
            out_obj=obj_p,
            out_proof=prf_p,
            fn_name=fn_name,
            target=target,
            verifier=verifier,
        )
        assert res.get("verdict") == "shown", f"{fn_name} ({target}): {res}"
        vmap = res.get("verifiers") or {}
        if verifier == "both":
            assert vmap.get("odeverify", {}).get("ok") is True, f"odeverify failed: {vmap}"
            assert vmap.get("verify2", {}).get("ok") is True, f"verify2 failed: {vmap}"
        if keep_artifacts:
            with open(prf_p, "r", encoding="utf-8") as f:
                res["_proof_text"] = f.read()
            import kdecode
            import statement as stmt_mod
            ocl_text = kdecode.Elf(obj_p).bytes_of(".ode.ocl").decode("utf-8")
            sym = res["symbol"]
            named_spec = re.sub(r"\bcontract\s*\(", f"contract {sym}(", ocl_text, count=1)
            res["_stmt_text"] = "\n".join(stmt_mod.statement(named_spec, [(obj_p, sym)])) + "\n"
        return res


def _must_refuse(src, fn_name=None, target="x86_64"):
    try:
        res = _pack(src, fn_name=fn_name, target=target, verifier=VERIFIER)
    except (Exception, SystemExit) as exc:
        return str(exc)
    raise AssertionError(f"{fn_name} ({target}) unexpectedly proved: {res}")


def _both_verifiers_refuse(stmt_text, proof_text, isa="x86_64"):
    """Invoke Lean `odeverify` and Rust `ode-verify2` directly and require both to refuse."""
    with tempfile.TemporaryDirectory() as td:
        sp = os.path.join(td, "s.statement")
        pp = os.path.join(td, "p.proof")
        with open(sp, "w", encoding="utf-8") as f:
            f.write(stmt_text)
        with open(pp, "w", encoding="utf-8") as f:
            f.write(proof_text)
        tab = os.path.join(ROOT, "core", "x86.tab") if isa == "x86_64" else os.path.join(ROOT, "arm64", "arm64.tab")
        outs = {}
        for name, vbin in (("odeverify", ODEVERIFY_BIN), ("verify2", VERIFY2_BIN)):
            if not os.path.exists(vbin):
                continue
            r = subprocess.run([vbin, tab, sp, pp], capture_output=True, text=True)
            out = (r.stdout + r.stderr).strip()
            assert r.returncode != 0 and "shown" not in out.splitlines()[:1], (
                f"{name} unexpectedly accepted tampered strided proof: rc={r.returncode} out={out}"
            )
            outs[name] = out
        return outs


class TestOde2Regularizations(unittest.TestCase):
    # --- Regularization 1: Uniform strided runs (u16/u32/u64) + le_bytes ---

    def test_01_strided_u16_u32_u64_loops_and_frame_runs(self):
        src = """
spec fn elem16(k: u64, i: nat) -> u16 { u16((k + i) % 0x10000) }
spec fn tbl16(k: u64) -> [u16; 8] { [elem16(k, i) for i in 0..8] }

fn fill_u16(out: &out [u16; 8], k: u64)
    requires k < 0x10000
    ensures out == tbl16(k)
{
    for i in 0..8
        invariant out[..i] == tbl16(k)[..i]
    {
        out[i] := (k + i) & 0xffff
    }
}

spec fn elem32(k: u64, i: nat) -> u32 { u32((k + i) % 0x100000000) }
spec fn tbl32(k: u64) -> [u32; 8] { [elem32(k, i) for i in 0..8] }

fn fill_u32(out: &out [u32; 8], k: u64)
    requires k < 0x100000000
    ensures out == tbl32(k)
{
    for i in 0..8
        invariant out[..i] == tbl32(k)[..i]
    {
        out[i] := (k + i) & 0xffffffff
    }
}

fn copy_frame_u32(out: &out [u32; 8], k: u64)
    requires k < 0x100000000
    ensures out == tbl32(k)
{
    var tmp: [u32; 8]
    fill_u32(&out tmp, k)
    for i in 0..8
        invariant out[..i] == tbl32(k)[..i]
    {
        let v: u32 = tmp[i]
        out[i] := v
    }
}

spec fn elem64(k: u64, i: nat) -> u64 { k *% (i + 1) }
spec fn tbl64(k: u64) -> [u64; 4] { [elem64(k, i) for i in 0..4] }

fn fill_u64(out: &out [u64; 4], k: u64)
    ensures out == tbl64(k)
{
    for i in 0..4
        invariant out[..i] == tbl64(k)[..i]
    {
        out[i] := k *% (i + 1)
    }
}

fn copy_frame_u64(out: &out [u64; 4], k: u64)
    ensures out == tbl64(k)
{
    var tmp: [u64; 4]
    fill_u64(&out tmp, k)
    for i in 0..4
        invariant out[..i] == tbl64(k)[..i]
    {
        let v: u64 = tmp[i]
        out[i] := v
    }
}
"""
        for fn in ("fill_u16", "copy_frame_u32", "copy_frame_u64"):
            for arch in ARCHES:
                _pack(src, fn_name=fn, target=arch)

    def test_02_strided_refuses_tampered_stride_directly_in_both_verifiers(self):
        # 1. Wrong element expression in strided loop must be refused on both ISAs.
        bad_elem = """
spec fn elem32(k: u64, i: nat) -> u32 { u32((k + i) % 0x100000000) }
spec fn tbl32(k: u64) -> [u32; 8] { [elem32(k, i) for i in 0..8] }

fn bad_fill_u32(out: &out [u32; 8], k: u64)
    requires k < 0x100000000
    ensures out == tbl32(k)
{
    for i in 0..8
        invariant out[..i] == tbl32(k)[..i]
    {
        out[i] := (k + i + 1) & 0xffffffff
    }
}
"""
        for arch in ARCHES:
            _must_refuse(bad_elem, fn_name="bad_fill_u32", target=arch)

        # 2. Direct verifier tamper check: mutate proved `fill_u32` statement so `tbl32`
        # claims `le_bytes(2, [.. 0..16])` instead of `le_bytes(4, [.. 0..8])` (same 32 bytes!)
        # and confirm BOTH Lean `odeverify` and Rust `ode-verify2` refuse it directly.
        ok_src = """
spec fn elem32(k: u64, i: nat) -> u32 { u32((k + i) % 0x100000000) }
spec fn tbl32(k: u64) -> [u32; 8] { [elem32(k, i) for i in 0..8] }

fn fill_u32(out: &out [u32; 8], k: u64)
    requires k < 0x100000000
    ensures out == tbl32(k)
{
    for i in 0..8
        invariant out[..i] == tbl32(k)[..i]
    {
        out[i] := (k + i) & 0xffffffff
    }
}
"""
        res = _pack(ok_src, fn_name="fill_u32", target="x86_64", verifier=VERIFIER, keep_artifacts=True)
        stmt_txt = res["_stmt_text"]
        proof_txt = res["_proof_text"]
        self.assertIn("(call le_bytes (num 4)", stmt_txt)
        mut_stmt = stmt_txt.replace("(call le_bytes (num 4) (each", "(call le_bytes (num 2) (each", 1)
        mut_stmt = mut_stmt.replace("(num 0) (num 8)))", "(num 0) (num 16)))", 1)
        self.assertNotEqual(mut_stmt, stmt_txt)
        outs = _both_verifiers_refuse(mut_stmt, proof_txt, isa="x86_64")
        self.assertIn("odeverify", outs)
        if os.path.exists(VERIFY2_BIN):
            self.assertIn("verify2", outs)

    def test_03_strided_trace_cleanliness_frame_run(self):
        clean_src = """
spec fn elem32(k: u64, i: nat) -> u32 { u32((k + i) % 0x100000000) }
spec fn tbl32(k: u64) -> [u32; 4] { [elem32(k, i) for i in 0..4] }

fn fill_clean(out: &out [trace u32; 4], k: trace u64)
    requires k < 0x100000000
    ensures out == tbl32(k)
{
    for i in 0..4
        invariant out[..i] == tbl32(k)[..i]
    {
        out[i] := (k + i) & 0xffffffff
    }
}

fn use_clean_strided(k: trace u64, hidden_v: u64) -> trace u64
    requires k < 0x100000000
    ensures result == if elem32(k, 2) == 5 { 1 } else { 0 }
{
    var tmp: [trace u32; 4]
    fill_clean(&out tmp, k)
    let x: trace u32 = tmp[2]
    if x == 5 {
        return 1
    }
    return 0
}
"""
        leaky_src = clean_src.replace(
            "fill_clean(&out tmp, k)", "fill_clean(&out tmp, hidden_v)"
        ).replace(
            "requires k < 0x100000000\n    ensures result == if elem32(k, 2)",
            "requires k < 0x100000000, hidden_v < 0x100000000\n    ensures result == if elem32(hidden_v, 2)",
        )
        for arch in ARCHES:
            _pack(clean_src, fn_name="use_clean_strided", target=arch)
            msg = _must_refuse(leaky_src, fn_name="use_clean_strided", target=arch)
            self.assertIn("trace", msg)

    # --- Regularization 3: Combined &out + single scalar return ---

    def test_04_combined_out_and_scalar_return(self):
        src = """
spec fn byte_at(k: u64, i: nat) -> u8 { u8((k + i) % 256) }
spec fn seq8(k: u64) -> [u8; 8] { [byte_at(k, i) for i in 0..8] }

fn fill_and_tag(out: &out [u8; 8], k: u64) -> u64
    requires k < 1000
    ensures out == seq8(k), result == k + 8
{
    for i in 0..8
        invariant out[..i] == seq8(k)[..i]
    {
        out[i] := (k + i) & 255
    }
    return k + 8
}

fn caller_out(dst: &out [u8; 8], k: u64) -> u64
    requires k < 1000
    ensures dst == seq8(k), result == k + 9
{
    let r: u64 = fill_and_tag(dst, k)
    return r + 1
}

fn caller_frame(k: u64) -> u64
    requires k < 1000
    ensures result == byte_at(k, 3) + (k + 8)
{
    var tmp: [u8; 8]
    let r: u64 = fill_and_tag(&out tmp, k)
    let b: u8 = tmp[3]
    return b + r
}
"""
        bad_src = src.replace("result == k + 9", "result == k + 10")
        for arch in ARCHES:
            _pack(src, fn_name="caller_out", target=arch)
            _pack(src, fn_name="caller_frame", target=arch)
            _must_refuse(bad_src, fn_name="caller_out", target=arch)

    # --- Regularization 4: 64-bit wrapping multiplication (*%) ---

    def test_05_wrapping_mul64_positive_and_negative(self):
        src = """
spec fn av_step1(x: u64) -> u64 { (x ^ (x >> 33)) *% 0xff51afd7ed558ccd }
spec fn av_step2(x: u64) -> u64 { (av_step1(x) ^ (av_step1(x) >> 33)) *% 0xc4ceb9fe1a85ec53 }
spec fn avalanche(x: u64) -> u64 { av_step2(x) ^ (av_step2(x) >> 33) }

fn xxh_avalanche(x: u64) -> u64
    ensures result == avalanche(x)
{
    let a: u64 = (x ^ (x >> 33)) *% 0xff51afd7ed558ccd
    let b: u64 = (a ^ (a >> 33)) *% 0xc4ceb9fe1a85ec53
    return b ^ (b >> 33)
}

fn mul_comm(a: u64, b: u64) -> u64
    ensures result == a *% b
{
    return b *% a
}

fn mul_wrap() -> u64
    ensures result == 2
{
    let x: u64 = 0x8000000000000001
    return x *% 2
}
"""
        bad_src = """
fn bad_mul_is_add(a: u64, b: u64) -> u64
    ensures result == a *% b
{
    return a +% b
}
"""
        for fn in ("xxh_avalanche", "mul_comm", "mul_wrap"):
            for arch in ARCHES:
                _pack(src, fn_name=fn, target=arch)
        for arch in ARCHES:
            _must_refuse(bad_src, fn_name="bad_mul_is_add", target=arch)

    # --- Diagnostic: ProveMain outer-spec-fn unfold stack ---

    def test_06_provemain_unfold_stack_diagnostic(self):
        if not os.path.exists(ODEPROVE_BIN):
            self.skipTest("odeprove binary not built")
        ok_src = """
spec fn inner_fn(x: nat) -> nat
    decreases x
{
    if x == 0 { 0 } else { inner_fn(x - 1) + 1 }
}
spec fn outer_fn(x: nat) -> nat { inner_fn(x) }

fn id_small(x: trace u64) -> trace u64
    requires x < 2
    ensures result == outer_fn(x)
{
    if x == 0 {
        return 0
    }
    return 1
}
"""
        res = _pack(ok_src, fn_name="id_small", target="x86_64", verifier=VERIFIER, keep_artifacts=True)
        stmt_txt = res["_stmt_text"]
        proof_txt = res["_proof_text"]
        lines = proof_txt.splitlines()
        gt_idx = next((i for i, l in enumerate(lines) if l.strip() == "t gt"), None)
        self.assertIsNotNone(gt_idx, f"expected `t gt` step in proof:\n{proof_txt}")
        bad_proof = "\n".join(lines[: gt_idx + 2] + ["t open 999"]) + "\n"
        with tempfile.TemporaryDirectory() as td:
            sp = os.path.join(td, "m.statement")
            pp = os.path.join(td, "m.proof")
            with open(sp, "w", encoding="utf-8") as f:
                f.write(stmt_txt)
            with open(pp, "w", encoding="utf-8") as f:
                f.write(bad_proof)
            r = subprocess.run(
                [ODEPROVE_BIN, "--locate", os.path.join(ROOT, "core", "x86.tab"), sp, pp],
                capture_output=True,
                text=True,
            )
            out = r.stdout + r.stderr
            self.assertIn("(while unfolding ", out)
            self.assertIn(" -> ", out)


if __name__ == "__main__":
    unittest.main()
