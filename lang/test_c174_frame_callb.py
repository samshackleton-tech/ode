#!/usr/bin/env python3
"""Causal tests for Commit 174: `callB` local stack `buf` symmetry + `FrameRun` dynamic byte reads.

Tests BOTH x86_64 and arm64 with dual verification (`odeverify` Lean + `ode-verify2` Rust):
  1. `cc.chacha20_block(block, kn, knn, ctr)` writing into a local stack `buf block[64] align 16`,
     followed by constant read `block[0]` AND loop-carried dynamic read `block[i]` across `for i in 0..64`.
  2. Overwriting a byte inside `block` invalidates `FrameRun` so stale reads are refused.
"""
import os
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
for p in ("lang", "core", "proof-core", "kcheck"):
    sys.path.insert(0, os.path.join(ROOT, p))

import ode_audit

STD_CHACHA20_HASH = "24yyo5fjzzn5ysgcjqi657ngrneqwmksb7strghbztbeharly4qa"

SRC_VALID = f"""\
use cc = "{STD_CHACHA20_HASH}"

def xor_ks_block(msg, kn) {{
    [msg[i] ^ cc.cc_ks_byte(kn, 1, i) for i in 0..64]
}}

fn encrypt_one_block(out: 64 bytes, msg: mn bytes, mn: number, kn: knn bytes, knn: number) -> u64
    requires disjoint(out, msg, 1), disjoint(out, kn, 1), mn >= 64, mn <= 64, knn >= 44, knn <= 44
    ensures out = xor_ks_block(msg, kn)
    returns cc.cc_ks_byte(kn, 0, 0) below 256
    trace depends on mn, knn
    stack 1536
{{
    buf block[64] align 16
    cc.chacha20_block(block, kn, knn, 0)
    stack let b0: u64 := block[0]
    cc.chacha20_block(block, kn, knn, 1)
    for i in 0..64
        maintains i <= 64
        writes out[.. i] = xor_ks_block(msg, kn)
    {{
        let ks: u64 := block[i]
        out[i] := msg[i] ^ ks
    }}
    return b0
}}
"""

SRC_STALE_OVERWRITE = f"""\
use cc = "{STD_CHACHA20_HASH}"

fn stale_after_write(kn: knn bytes, knn: number) -> u64
    requires knn >= 44, knn <= 44
    returns cc.cc_ks_byte(kn, 0, 1) below 256
    trace depends on knn
    stack 1536
{{
    buf block[64] align 16
    cc.chacha20_block(block, kn, knn, 0)
    block[0] := 7
    let b1: u64 := block[1]
    return b1
}}
"""


SRC_STALE_CONTROL = SRC_STALE_OVERWRITE.replace("    block[0] := 7\n", "")

SRC_BIGINT_LITERAL = """
def elem(k, i) { (k + i) % 256 }
def fill8(x) { [elem(9223372036854775808, i) for i in 0..8] }
def one_elem(x) { [elem(9223372036854775808, i) for i in 0..1] }

fn make_eight(out: 8 bytes, x: number)
  ensures out = fill8(x)
{
  out[0] := 0
  out[1] := 1
  out[2] := 2
  out[3] := 3
  out[4] := 4
  out[5] := 5
  out[6] := 6
  out[7] := 7
}

fn read_bigint_frame(dst: 1 bytes, x: number)
  ensures dst = one_elem(x)
  stack 128
{
  buf b[8] align 8
  make_eight(b, x)
  var v: u64 := b[0]
  dst[0] := v
}
"""


SRC_PASSTHROUGH_WRAPPER = f"""\
use cc = "{STD_CHACHA20_HASH}"

def stream_block(kn, ctr) {{
    [cc.cc_ks_byte(kn, ctr, i) for i in 0..64]
}}

fn keystream_wrap(out: 64 bytes, kn: knn bytes, knn: number, ctr: number)
    requires disjoint(out, kn, 1), knn >= 44, knn <= 44, ctr < 4
    ensures out = stream_block(kn, ctr)
    trace depends on knn, ctr
{{
    cc.chacha20_block(out, kn, knn, ctr)
}}

fn use_wrap(out: 64 bytes, kn: knn bytes, knn: number)
    requires disjoint(out, kn, 1), knn >= 44, knn <= 44
    ensures out = stream_block(kn, 0)
    trace depends on knn
    stack 1536
{{
    buf blk[64] align 16
    keystream_wrap(blk, kn, knn, 0)
    for i in 0..64
        writes out[.. i] = stream_block(kn, 0)
    {{
        out[i] := blk[i]
    }}
}}
"""

SRC_PLAIN_FRAME_READ = r"""
def step_byte(src, i) { (src[i % 16] + i) % 256 }
def fill_bytes(src) { [step_byte(src, i) for i in 0..16] }
def first_two(blk) { blk[0] + 256 * blk[1] }
def expected_two(src) { step_byte(src, 0) + 256 * step_byte(src, 1) }

fn fill_blk(out: 16 bytes, src: 16 bytes)
    requires disjoint(out, src, 1)
    ensures out = fill_bytes(src)
{
    for i in 0..16
        writes out[.. i] = fill_bytes(src)
    {
        out[i] := (src[i] + i) & 255
    }
}

fn read_two(blk: 16 bytes)
    returns first_two(blk)
{
    let b0: u64 := blk[0]
    let b1: u64 := blk[1]
    return b0 + b1 * 256
}

fn caller_plain_and_overwrite(src: 16 bytes)
    returns expected_two(src)
    stack 256
{
    buf scratch[16] align 16
    fill_blk(scratch, src)
    let r: u64 := read_two(scratch)
    scratch[0] := 0
    return r
}
"""

SRC_CALLB_CHAIN_FRAME_READ = r"""
def step_byte(src, i) { (src[i % 16] + i) % 256 }
def fill_bytes(src) { [step_byte(src, i) for i in 0..16] }
def xor_byte(msg, ks, i) { msg[i] ^ ks[i] }
def xor_bytes(msg, ks) { [xor_byte(msg, ks, i) for i in 0..16] }
def first_two(b) { b[0] + 256 * b[1] + len(b) }
def expected_chain(msg, src) { (msg[0] ^ step_byte(src, 0)) + 256 * (msg[1] ^ step_byte(src, 1)) + 16 }
def chain_sum(msg, src, n) {
    if n == 0 then 0 else chain_sum(msg, src, n - 1) + (msg[n - 1] ^ step_byte(src, n - 1))
}

fn fill_blk(out: 16 bytes, src: 16 bytes)
    requires disjoint(out, src, 1)
    ensures out = fill_bytes(src)
{
    for i in 0..16
        writes out[.. i] = fill_bytes(src)
    {
        out[i] := (src[i] + i) & 255
    }
}

fn xor_blk(dst: 16 bytes, msg: 16 bytes, ks: 16 bytes)
    requires disjoint(dst, msg, 1), disjoint(dst, ks, 1)
    ensures dst = xor_bytes(msg, ks)
{
    for i in 0..16
        writes dst[.. i] = xor_bytes(msg, ks)
    {
        dst[i] := msg[i] ^ ks[i]
    }
}

fn read_two(b: 16 bytes) -> u64
    returns first_two(b)
{
    return b[0] + (b[1] << 8) + 16
}

fn chain_caller(msg: 16 bytes, src: 16 bytes) -> u64
    returns expected_chain(msg, src)
    stack 512
{
    buf scratch[16] align 16
    buf ct[16] align 16
    fill_blk(scratch, src)
    xor_blk(ct, msg, scratch)
    var res : u64 := read_two(ct)
    scratch[0] := 0
    ct[0] := 0
    return res
}

fn chain_loop_caller(msg: 16 bytes, src: 16 bytes) -> u64
    returns chain_sum(msg, src, 16)
    stack 512
{
    buf scratch[16] align 16
    buf ct[16] align 16
    fill_blk(scratch, src)
    xor_blk(ct, msg, scratch)
    var acc: u64 := 0
    for i in 0..16
        maintains acc <= i * 255
        maintains acc == chain_sum(msg, src, i)
    {
        acc += ct[i]
    }
    return acc
}
"""

SRC_STALE_PLAIN_CALL = r"""
def step_byte(src, i) { (src[i % 16] + i) % 256 }
def fill_bytes(src) { [step_byte(src, i) for i in 0..16] }
def two_bytes(b) { b[0] + 256 * b[1] }
def expected_two(src) { step_byte(src, 0) + 256 * step_byte(src, 1) }

fn fill_blk(out: 16 bytes, src: 16 bytes)
    requires disjoint(out, src, 1)
    ensures out = fill_bytes(src)
{
    for i in 0..16
        writes out[.. i] = fill_bytes(src)
    {
        out[i] := (src[i] + i) & 255
    }
}

fn read_two(b: 16 bytes) -> u64
    returns two_bytes(b)
{
    return b[0] + (b[1] << 8)
}

fn good_plain_caller(src: 16 bytes) -> u64
    returns expected_two(src)
    stack 256
{
    buf scratch[16] align 16
    fill_blk(scratch, src)
    return read_two(scratch)
}

fn stale_plain_caller(src: 16 bytes) -> u64
    returns expected_two(src)
    stack 256
{
    buf scratch[16] align 16
    fill_blk(scratch, src)
    scratch[3] := 0
    return read_two(scratch)
}
"""

SRC_CALLB_ALIAS_REFUSED = r"""
def step_byte(src, i) { (src[i % 16] + i) % 256 }
def fill_bytes(src) { [step_byte(src, i) for i in 0..16] }
def xor_byte(msg, ks, i) { msg[i] ^ ks[i] }
def xor_bytes(msg, ks) { [xor_byte(msg, ks, i) for i in 0..16] }

fn fill_blk(out: 16 bytes, src: 16 bytes)
    requires disjoint(out, src, 1)
    ensures out = fill_bytes(src)
{
    for i in 0..16
        writes out[.. i] = fill_bytes(src)
    {
        out[i] := (src[i] + i) & 255
    }
}

fn xor_blk_nodisj(dst: 16 bytes, msg: 16 bytes, ks: 16 bytes)
    requires disjoint(dst, msg, 1)
    ensures dst = xor_bytes(msg, ks)
{
    for i in 0..16
        writes dst[.. i] = xor_bytes(msg, ks)
    {
        dst[i] := msg[i] ^ ks[i]
    }
}

fn good_disj_caller(msg: 16 bytes, src: 16 bytes)
    returns 0
    stack 512
{
    buf scratch[16] align 16
    buf out_buf[16] align 16
    fill_blk(scratch, src)
    xor_blk_nodisj(out_buf, msg, scratch)
    return 0
}

fn bad_alias_caller(msg: 16 bytes, src: 16 bytes)
    returns 0
    stack 512
{
    buf scratch[16] align 16
    fill_blk(scratch, src)
    xor_blk_nodisj(scratch, msg, scratch)
    return 0
}
"""


class FrameCallBTests(unittest.TestCase):
    def test_01_callb_local_buf_const_and_loop_reads_both_isas(self):
        std_dir = os.path.join(ROOT, "std")
        with tempfile.TemporaryDirectory() as td:
            ode_p = os.path.join(td, "valid.ode")
            with open(ode_p, "w", encoding="utf-8") as f:
                f.write(SRC_VALID)
            for arch in ("x86_64", "arm64"):
                with self.subTest(arch=arch):
                    res = ode_audit.pack_verified(
                        ode_p, None,
                        os.path.join(td, f"valid_{arch}.o"),
                        os.path.join(td, f"valid_{arch}.proof"),
                        fn_name="encrypt_one_block", target=arch, c_abi=True,
                        verifier="both", stores=[std_dir],
                    )
                    self.assertEqual(res.get("verdict"), "shown", f"{arch} failed: {res}")

    def test_02_callb_local_buf_invalidation_rejects_stale_read(self):
        std_dir = os.path.join(ROOT, "std")
        with tempfile.TemporaryDirectory() as td:
            stale_p = os.path.join(td, "stale.ode")
            ctrl_p = os.path.join(td, "ctrl.ode")
            with open(stale_p, "w", encoding="utf-8") as f:
                f.write(SRC_STALE_OVERWRITE)
            with open(ctrl_p, "w", encoding="utf-8") as f:
                f.write(SRC_STALE_CONTROL)
            for arch in ("x86_64", "arm64"):
                with self.subTest(arch=arch):
                    ctrl = ode_audit.pack_verified(
                        ctrl_p, None,
                        os.path.join(td, f"ctrl_{arch}.o"),
                        os.path.join(td, f"ctrl_{arch}.proof"),
                        fn_name="stale_after_write", target=arch, c_abi=True,
                        verifier="both", stores=[std_dir],
                    )
                    self.assertEqual(ctrl.get("verdict"), "shown", f"control failed on {arch}: {ctrl}")
                    with self.assertRaises(ode_audit.PackProofError) as cm:
                        ode_audit.pack_verified(
                            stale_p, None,
                            os.path.join(td, f"stale_{arch}.o"),
                            os.path.join(td, f"stale_{arch}.proof"),
                            fn_name="stale_after_write", target=arch, c_abi=True,
                            verifier="both", stores=[std_dir],
                        )
                    self.assertIn(
                        "a read of the frame where nothing was written",
                        str(cm.exception),
                        f"unexpected refusal on {arch}: {cm.exception}",
                    )

    def test_03_bigint_comprehension_literal_lean_rust_parity(self):
        with tempfile.TemporaryDirectory() as td:
            ode_p = os.path.join(td, "bigint.ode")
            with open(ode_p, "w", encoding="utf-8") as f:
                f.write(SRC_BIGINT_LITERAL)
            for arch in ("x86_64", "arm64"):
                with self.subTest(arch=arch):
                    res = ode_audit.pack_verified(
                        ode_p, None,
                        os.path.join(td, f"bigint_{arch}.o"),
                        os.path.join(td, f"bigint_{arch}.proof"),
                        fn_name="read_bigint_frame", target=arch, c_abi=True,
                        verifier="both",
                    )
                    self.assertEqual(res.get("verdict"), "shown", f"{arch} bigint parity failed: {res}")

    def test_04_callb_passthrough_wrapper_both_isas(self):
        """A wrapper calling a byte-ensuring callee into its own `out` parameter satisfies `ensures`
        via `symEnsureBytesW` in BOTH `odeprove` (`ProveMain.lean`) and `odeverify`/`ode-verify2`."""
        std_dir = os.path.join(ROOT, "std")
        with tempfile.TemporaryDirectory() as td:
            ode_p = os.path.join(td, "wrap.ode")
            with open(ode_p, "w", encoding="utf-8") as f:
                f.write(SRC_PASSTHROUGH_WRAPPER)
            for arch in ("x86_64", "arm64"):
                with self.subTest(arch=arch):
                    res = ode_audit.pack_verified(
                        ode_p, None,
                        os.path.join(td, f"wrap_{arch}.o"),
                        os.path.join(td, f"wrap_{arch}.proof"),
                        fn_name="use_wrap", target=arch, c_abi=True,
                        verifier="both", stores=[std_dir],
                    )
                    self.assertEqual(res.get("verdict"), "shown", f"{arch} wrapper failed: {res}")

    def test_05_callb_then_plain_frame_read_arg_both_isas(self):
        """Passing a local `buf` written by `callB` as a read-only fixed-size `bytes` argument to a
        scalar-returning checked `fn` (`symCallPlain`) verifies on both ISAs and remains valid even
        after the caller overwrites the `buf`."""
        with tempfile.TemporaryDirectory() as td:
            ode_p = os.path.join(td, "plain_read.ode")
            with open(ode_p, "w", encoding="utf-8") as f:
                f.write(SRC_PLAIN_FRAME_READ)
            for arch in ("x86_64", "arm64"):
                with self.subTest(arch=arch):
                    res = ode_audit.pack_verified(
                        ode_p, None,
                        os.path.join(td, f"plain_{arch}.o"),
                        os.path.join(td, f"plain_{arch}.proof"),
                        fn_name="caller_plain_and_overwrite", target=arch, c_abi=True,
                        verifier="both",
                    )
                    self.assertEqual(res.get("verdict"), "shown", f"{arch} plain frame read failed: {res}")

    def test_06_callb_then_callb_frame_read_arg_and_chain_both_isas(self):
        """Passing a local `buf` (`scratch`) written by `callB` as a read-only fixed-size `bytes` arg
        to another `callB` writing a disjoint local `buf` (`ct`) propagates `FrameRun` across the
        chain so dynamic `ct[i]` reads verify on both ISAs and both verifiers."""
        with tempfile.TemporaryDirectory() as td:
            ode_p = os.path.join(td, "chain_read.ode")
            with open(ode_p, "w", encoding="utf-8") as f:
                f.write(SRC_CALLB_CHAIN_FRAME_READ)
            for arch in ("x86_64", "arm64"):
                with self.subTest(arch=arch):
                    res = ode_audit.pack_verified(
                        ode_p, None,
                        os.path.join(td, f"chain_{arch}.o"),
                        os.path.join(td, f"chain_{arch}.proof"),
                        fn_name="chain_caller", target=arch, c_abi=True,
                        verifier="both",
                    )
                    self.assertEqual(res.get("verdict"), "shown", f"{arch} chained callB frame read failed: {res}")
                    res_lp = ode_audit.pack_verified(
                        ode_p, None,
                        os.path.join(td, f"chain_loop_{arch}.o"),
                        os.path.join(td, f"chain_loop_{arch}.proof"),
                        fn_name="chain_loop_caller", target=arch, c_abi=True,
                        verifier="both",
                    )
                    self.assertEqual(res_lp.get("verdict"), "shown", f"{arch} chained callB loop read failed: {res_lp}")

    def test_07_callb_overlapping_frame_arg_refused(self):
        """Passing the same local `buf` as BOTH writable output and read-only `bytes` input to `callB`
        must be refused by BOTH `odeverify` and `ode-verify2` even when the callee omits
        `requires disjoint(dst, ks, 1)` (while the disjoint control passes both verifiers)."""
        with tempfile.TemporaryDirectory() as td:
            ode_p = os.path.join(td, "alias.ode")
            with open(ode_p, "w", encoding="utf-8") as f:
                f.write(SRC_CALLB_ALIAS_REFUSED)
            for arch in ("x86_64", "arm64"):
                with self.subTest(arch=arch):
                    good_o = os.path.join(td, f"good_{arch}.o")
                    good_p = os.path.join(td, f"good_{arch}.proof")
                    good_res = ode_audit.pack_verified(
                        ode_p, None, good_o, good_p,
                        fn_name="good_disj_caller", target=arch, c_abi=True,
                        verifier="both",
                    )
                    self.assertEqual(good_res.get("verdict"), "shown", f"{arch} disjoint control failed: {good_res}")

                    alias_o = os.path.join(td, f"alias_{arch}.o")
                    alias_p = os.path.join(td, f"alias_{arch}.proof")
                    with self.assertRaises(ode_audit.PackProofError) as cm:
                        ode_audit.pack_verified(
                            ode_p, None, alias_o, alias_p,
                            fn_name="bad_alias_caller", target=arch, c_abi=True,
                            verifier="both",
                        )
                    self.assertIn(
                        "a called function is given a run of bytes that is no part of a run of bytes this function was given",
                        str(cm.exception),
                    )
                    # Replay the valid helper proof directly against the aliasing binary in BOTH
                    # independent verifiers (`odeverify` + `verify2`) so neither can accept aliasing.
                    audit = ode_audit.audit_binary(alias_o, good_p, verifier="both")
                    self.assertEqual(audit.get("verdict"), "refused", f"{arch} alias audit must refuse: {audit}")
                    v_lean = (audit.get("verifiers") or {}).get("odeverify") or {}
                    v_rust = (audit.get("verifiers") or {}).get("verify2") or {}
                    self.assertFalse(v_lean.get("ok"), f"{arch} odeverify accepted aliased callB: {v_lean}")
                    self.assertIn(
                        "a called function is given a run of bytes that is no part of a run of bytes this function was given",
                        v_lean.get("output", ""),
                    )
                    self.assertFalse(v_rust.get("ok"), f"{arch} verify2 accepted aliased callB: {v_rust}")
                    self.assertTrue(
                        ("not shown to be 1-byte disjoint" in v_rust.get("output", ""))
                        or ("aliases output buffer in caller frame" in v_rust.get("output", "")),
                        f"{arch} other verify2 refusal: {v_rust}",
                    )
                    # Also strip any auto-emitted `(disjoint ...)` from the statement and invoke
                    # `ode-verify2` directly so the `calleeB` frame-aliasing guard itself is tested.
                    sys.path.insert(0, os.path.join(ROOT, "proof-core"))
                    import prove as _prove
                    with open(good_p, encoding="utf-8") as gf:
                        order, helper_spec, raw_pf = ode_audit.split_proof_bundle(gf.read())
                    exp_sym = good_res["symbol"]
                    bound_spec = good_res["canonical_ocl"].replace("\ncontract (", f"\ncontract {exp_sym}(", 1)
                    if bound_spec.startswith("contract ("):
                        bound_spec = f"contract {exp_sym}(" + bound_spec[len("contract ("):]
                    comb_spec = (bound_spec + "\n" + helper_spec) if helper_spec.strip() else bound_spec
                    ord_fns = _prove.ordered([(alias_o, s) for s in order])
                    stmt_lines = _prove.statement(comb_spec, ord_fns)
                    stmt_nodisj = [ln for ln in stmt_lines if not ln.lstrip().startswith("disjoint ")]
                    st_p = os.path.join(td, f"alias_nodisj_{arch}.statement")
                    pf_p = os.path.join(td, f"alias_nodisj_{arch}.proof")
                    with open(st_p, "w", encoding="utf-8") as sf:
                        sf.write("\n".join(stmt_nodisj) + "\n")
                    with open(pf_p, "w", encoding="utf-8") as pf:
                        pf.write(raw_pf)
                    tbl_p = _prove.table_for(st_p)
                    with self.assertRaises(ode_audit.Verify2Refuse) as cm2:
                        ode_audit.verify2_files(tbl_p, st_p, pf_p)
                    self.assertIn("aliases output buffer in caller frame", str(cm2.exception))

    def test_08_stale_plain_frame_read_after_partial_overwrite_refused(self):
        """Overwriting a byte of a local `buf` between `callB` and a plain `bytesConst` call must
        invalidate the tracked `FrameRun` so BOTH `odeverify` and `ode-verify2` refuse the call."""
        with tempfile.TemporaryDirectory() as td:
            ode_p = os.path.join(td, "stale_plain.ode")
            with open(ode_p, "w", encoding="utf-8") as f:
                f.write(SRC_STALE_PLAIN_CALL)
            for arch in ("x86_64", "arm64"):
                with self.subTest(arch=arch):
                    good_o = os.path.join(td, f"good_{arch}.o")
                    good_p = os.path.join(td, f"good_{arch}.proof")
                    good_res = ode_audit.pack_verified(
                        ode_p, None, good_o, good_p,
                        fn_name="good_plain_caller", target=arch, c_abi=True,
                        verifier="both",
                    )
                    self.assertEqual(good_res.get("verdict"), "shown", f"{arch} control failed: {good_res}")

                    stale_o = os.path.join(td, f"stale_{arch}.o")
                    stale_p = os.path.join(td, f"stale_{arch}.proof")
                    with self.assertRaises(ode_audit.PackProofError) as cm:
                        ode_audit.pack_verified(
                            ode_p, None, stale_o, stale_p,
                            fn_name="stale_plain_caller", target=arch, c_abi=True,
                            verifier="both",
                        )
                    self.assertIn(
                        "a called function is given a run of bytes that is not one this function was given, whole",
                        str(cm.exception),
                    )
                    audit = ode_audit.audit_binary(stale_o, good_p, verifier="both")
                    self.assertEqual(audit.get("verdict"), "refused")
                    v_lean = (audit.get("verifiers") or {}).get("odeverify") or {}
                    v_rust = (audit.get("verifiers") or {}).get("verify2") or {}
                    self.assertFalse(v_lean.get("ok"), f"{arch} odeverify accepted stale frame read: {v_lean}")
                    self.assertFalse(v_rust.get("ok"), f"{arch} verify2 accepted stale frame read: {v_rust}")

    def test_09_oversized_bytes_const_rejected_fast_both_verifiers(self):
        """A `callB` callee declaring a huge `bytesConst` length (2^40 bytes) called with a 16-byte
        local frame `buf` must pass helper verification and then be rejected promptly at the call
        site by BOTH `odeverify` and `ode-verify2` without iterating `cnt / 4`."""
        import subprocess
        import time
        sys.path.insert(0, os.path.join(ROOT, "proof-core"))
        import prove as _prove
        src_huge = r"""
def zero_byte(i) { 0 }
def zeros16() { [zero_byte(i) for i in 0..16] }

fn fill_ignore_ks(dst: 16 bytes, ks: 16 bytes)
    ensures dst = zeros16()
{
    for i in 0..16
        writes dst[.. i] = zeros16()
    {
        dst[i] := 0
    }
}

fn good_caller(src: 16 bytes)
    returns 0
    stack 256
{
    buf out[16] align 16
    fill_ignore_ks(out, src)
    return 0
}

fn bad_huge_frame_caller(src: 16 bytes)
    returns 0
    stack 256
{
    buf out[16] align 16
    buf small[16] align 16
    small[0] := 0
    fill_ignore_ks(out, small)
    return 0
}
"""
        with tempfile.TemporaryDirectory() as td:
            ode_p = os.path.join(td, "huge_len.ode")
            with open(ode_p, "w", encoding="utf-8") as f:
                f.write(src_huge)
            # Compile & prove `good_caller` first so `h0` (`fill_ignore_ks`) has a valid proof.
            good_o = os.path.join(td, "good_x86.o")
            good_p = os.path.join(td, "good_x86.proof")
            good_res = ode_audit.pack_verified(
                ode_p, None, good_o, good_p,
                fn_name="good_caller", target="x86_64", c_abi=True,
                verifier="both",
            )
            self.assertEqual(good_res.get("verdict"), "shown", f"control failed: {good_res}")

            # Compile `bad_huge_frame_caller` to obtain `bad_x86.o` (calling `h0` with `buf small`).
            bad_o = os.path.join(td, "bad_x86.o")
            bad_p = os.path.join(td, "bad_x86.proof")
            with self.assertRaises(ode_audit.PackProofError):
                ode_audit.pack_verified(
                    ode_p, None, bad_o, bad_p,
                    fn_name="bad_huge_frame_caller", target="x86_64", c_abi=True,
                    verifier="both",
                )

            # Mutate `h0`'s unused `ks` parameter to 2^40 bytes in the direct `.statement` and
            # strip `disjoint`: `h0` still verifies cleanly, so BOTH verifiers reach `callFrameTouchB`
            # / `call_frame_touch_b` in `bad_huge_frame_caller` with `cnt = 2^40` on `small`!
            with open(good_p, encoding="utf-8") as gf:
                _, helper_spec, raw_pf = ode_audit.split_proof_bundle(gf.read())
            h0_pf = raw_pf.split("\nfor ode_")[0] + "\n"
            bad_sym = good_res["symbol"]
            bound_spec = good_res["canonical_ocl"].replace("\ncontract (", f"\ncontract {bad_sym}(", 1)
            if bound_spec.startswith("contract ("):
                bound_spec = f"contract {bad_sym}(" + bound_spec[len("contract ("):]
            comb_spec = bound_spec + "\n" + helper_spec
            ord_fns = _prove.ordered([(bad_o, "h0"), (bad_o, bad_sym)])
            raw_stmt = _prove.statement(comb_spec, ord_fns)
            stmt_lines = []
            changed = 0
            for ln in raw_stmt:
                if ln.lstrip().startswith("disjoint "):
                    continue
                if ln.strip() == "arg ks bytes 16":
                    stmt_lines.append("  arg ks bytes 1099511627776")
                    changed += 1
                else:
                    stmt_lines.append(ln)
            self.assertEqual(changed, 1, "expected exactly one `arg ks bytes 16` in statement")
            st_p = os.path.join(td, "huge.statement")
            pf_p = os.path.join(td, "huge.proof")
            with open(st_p, "w", encoding="utf-8") as sf:
                sf.write("\n".join(stmt_lines) + "\n")
            with open(pf_p, "w", encoding="utf-8") as pf:
                pf.write(h0_pf + f"for {bad_sym}\n")
            tbl_p = _prove.table_for(st_p)

            t1 = time.monotonic()
            r1 = subprocess.run([ode_audit._find_odeverify(), tbl_p, st_p, pf_p], capture_output=True, text=True)
            dt1 = time.monotonic() - t1
            self.assertNotEqual(r1.returncode, 0, "odeverify accepted 2^40 bytesConst frame arg")
            self.assertIn(bad_sym, r1.stdout + r1.stderr, f"odeverify did not reach caller: {r1.stdout}{r1.stderr}")
            self.assertLess(dt1, 2.0, f"odeverify took too long ({dt1:.2f}s) on oversized bytesConst")

            t2 = time.monotonic()
            with self.assertRaises(ode_audit.Verify2Refuse) as cm2:
                ode_audit.verify2_files(tbl_p, st_p, pf_p)
            dt2 = time.monotonic() - t2
            self.assertIn(bad_sym, str(cm2.exception), f"verify2 did not reach caller: {cm2.exception}")
            self.assertLess(dt2, 2.0, f"verify2 took too long ({dt2:.2f}s) on oversized bytesConst")

    def test_10_sequential_symbolic_writes_loops_both_isas(self):
        """Sequential multi-phase `for` loops (`0..n`, `n..n+8`, `n+8..32`) sharing `writes out[.. i]`
        connect seamlessly via `constOf s.facts diff` across BOTH ISAs and BOTH verifiers."""
        src_tp = r"""
def out_byte(src, n, i) {
    if i < n then src[i] else if i < n + 8 then 1 else 0
}
def out_bytes(src, n) {
    [out_byte(src, n, i) for i in 0..32]
}

fn three_phase(out: 32 bytes, src: 32 bytes, n: number)
    requires n <= 24
    requires disjoint(out, src, 1)
    ensures out = out_bytes(src, n)
    trace depends on n
{
    for i in 0..n
        writes out[.. i] = out_bytes(src, n)
    {
        out[i] := src[i]
    }
    for i in n..n + 8
        writes out[.. i] = out_bytes(src, n)
    {
        out[i] := 1
    }
    for i in n + 8..32
        writes out[.. i] = out_bytes(src, n)
    {
        out[i] := 0
    }
}
"""
        with tempfile.TemporaryDirectory() as td:
            ode_p = os.path.join(td, "three_phase.ode")
            with open(ode_p, "w", encoding="utf-8") as f:
                f.write(src_tp)
            for arch in ("x86_64", "arm64"):
                with self.subTest(arch=arch):
                    res = ode_audit.pack_verified(
                        ode_p, None,
                        os.path.join(td, f"tp_{arch}.o"),
                        os.path.join(td, f"tp_{arch}.proof"),
                        fn_name="three_phase", target=arch, c_abi=True,
                        verifier="both",
                    )
                    self.assertEqual(res.get("verdict"), "shown", f"{arch} sequential writes failed: {res}")

    def test_11_lazy_hold_seq_compound_returns_both_isas(self):
        """Two-layer `SVal.seq` byte reads (depth > DEEP=8) plus compound `returns` (`u32_le(b, 11)
        + 2^32 * (b[15] % 16)`) verify via lazy `t hold` on BOTH ISAs and BOTH verifiers."""
        src_clean = r"""
def d0(a, i) { (a[i] + 1) % 256 }
def d1(a, i) { d0(a, i) }
def d2(a, i) { d1(a, i) }
def d3(a, i) { d2(a, i) }
def d4(a, i) { d3(a, i) }
def d5(a, i) { d4(a, i) }
def l1_bytes(a) { [d5(a, i) for i in 0..16] }
def e0(b, i) { if i == 15 then b[i] % 16 else b[i] }
def e1(b, i) { e0(b, i) }
def e2(b, i) { e1(b, i) }
def e3(b, i) { e2(b, i) }
def e4(b, i) { e3(b, i) }
def l2_bytes(b) { [e4(b, i) for i in 0..16] }
def u32_le(b, o) { b[o] + 256 * b[o + 1] + 65536 * b[o + 2] + 16777216 * b[o + 3] }
def r2_of(b) { u32_le(b, 11) + 4294967296 * (b[15] % 16) }

fn make_l1(dst: 16 bytes, src: 16 bytes)
    requires disjoint(dst, src, 1)
    ensures dst = l1_bytes(src)
{
    for i in 0..16
        writes dst[.. i] = l1_bytes(src)
    {
        dst[i] := (src[i] + 1) & 255
    }
}

fn make_l2(dst: 16 bytes, k: 16 bytes)
    requires disjoint(dst, k, 1)
    ensures dst = l2_bytes(k)
{
    for i in 0..16
        writes dst[.. i] = l2_bytes(k)
    {
        let b: u64 := k[i]
        if i == 15 {
            dst[i] := b & 15
        } else {
            dst[i] := b
        }
    }
}

fn read_r2(b: 16 bytes) -> u64
    returns u32_le(b, 11) + 4294967296 * (b[15] % 16)
{
    let w: u64 := b[11] + 256 * b[12] + 65536 * b[13] + 16777216 * b[14]
    let hi: u64 := b[15] & 15
    return w + 4294967296 * hi
}

fn read_u32(b: 16 bytes) -> u64
    returns u32_le(b, 11) below 4294967296
{
    return b[11] + 256 * b[12] + 65536 * b[13] + 16777216 * b[14]
}

fn top_r2(src: 16 bytes) -> u64
    returns 0
    stack 256
{
    buf b1[16] align 16
    buf b2[16] align 16
    make_l1(b1, src)
    make_l2(b2, b1)
    let r: u64 := read_r2(b2)
    let w: u64 := read_u32(b2)
    let b15: u64 := b2[15]
    let expect: u64 := w + 4294967296 * (b15 & 15)
    return r - expect
}
"""
        with tempfile.TemporaryDirectory() as td:
            ode_p = os.path.join(td, "lazy_r2.ode")
            with open(ode_p, "w", encoding="utf-8") as f:
                f.write(src_clean)
            for arch in ("x86_64", "arm64"):
                with self.subTest(arch=arch):
                    pf_p = os.path.join(td, f"r2_{arch}.proof")
                    res = ode_audit.pack_verified(
                        ode_p, None,
                        os.path.join(td, f"r2_{arch}.o"),
                        pf_p,
                        fn_name="top_r2", target=arch, c_abi=True,
                        verifier="both",
                    )
                    self.assertEqual(res.get("verdict"), "shown", f"{arch} lazy_r2 failed: {res}")
                    with open(pf_p, encoding="utf-8") as pf:
                        self.assertIn("t hold", pf.read(), f"{arch} expected `t hold` in proof")

    def test_12_lazy_hold_deep_scalar_returns_and_fallback_both_isas(self):
        """Compound `returns` over deep non-`.seq` scalar defs (> DEEP=8) proves via `t hold`,
        and `if small_flag(x) < 10` falls back cleanly from `t hold` to `t open` on BOTH ISAs."""
        src_deep = r"""
def s0(x) { (x + 3) % 128 }
def s1(x) { s0(x) }
def s2(x) { s1(x) }
def s3(x) { s2(x) }
def s4(x) { s3(x) }
def s5(x) { s4(x) }
def s6(x) { s5(x) }
def s7(x) { s6(x) }
def s8(x) { s7(x) }
def s9(x) { s8(x) }
def s10(x) { s9(x) }
def small_flag(x) { x % 8 }
def deep_comb(x) { s10(x) + 2 * s10(x + 1) }

fn calc_s(x: u64) -> u64
    requires x < 1000
    returns s10(x) below 128
{
    return (x + 3) & 127
}

fn calc_pair(x: u64) -> u64
    requires x < 900
    returns s10(x) + 2 * s10(x + 1) below 400
    stack 128
{
    let a: u64 := calc_s(x)
    let b: u64 := calc_s(x + 1)
    return a + 2 * b
}

fn top_deep(x: u64) -> u64
    requires x < 900
    returns deep_comb(x)
    stack 256
{
    let p: u64 := calc_pair(x)
    return p
}

fn calc_fb(x: u64) -> u64
    requires x < 900
    returns (if small_flag(x) < 10 then 1 else 2) + s10(x) below 200
    stack 128
{
    let a: u64 := calc_s(x)
    return 1 + a
}

fn top_fb(x: u64) -> u64
    requires x < 900
    returns 1 + s10(x)
    stack 256
{
    let v: u64 := calc_fb(x)
    return v
}
"""
        with tempfile.TemporaryDirectory() as td:
            ode_p = os.path.join(td, "deep_scalar.ode")
            with open(ode_p, "w", encoding="utf-8") as f:
                f.write(src_deep)
            for arch in ("x86_64", "arm64"):
                for fn_nm in ("top_deep", "top_fb"):
                    with self.subTest(arch=arch, fn=fn_nm):
                        pf_p = os.path.join(td, f"{fn_nm}_{arch}.proof")
                        res = ode_audit.pack_verified(
                            ode_p, None,
                            os.path.join(td, f"{fn_nm}_{arch}.o"),
                            pf_p,
                            fn_name=fn_nm, target=arch, c_abi=True,
                            verifier="both",
                        )
                        self.assertEqual(res.get("verdict"), "shown", f"{arch} {fn_nm} failed: {res}")
                        with open(pf_p, encoding="utf-8") as pf:
                            self.assertIn("t hold", pf.read(), f"{arch} {fn_nm} expected `t hold` in proof")

    def test_13_lazy_hold_soundness_refused_both_verifiers(self):
        """`t hold` MUST be refused by BOTH `odeverify` and `ode-verify2` in all three forbidden
        positions: (a) outside `symCallPlain` on a non-byte def, (b) inside a symbolic `.bit` `ifx`
        branch of a callee `returns`, and (c) in a non-byte `argumentV` position of a callee `returns`."""
        import subprocess
        sys.path.insert(0, os.path.join(ROOT, "proof-core"))
        import prove as _prove

        def _assert_t_hold_refused(td, tag, stmt_lines, pf_lines):
            st_p = os.path.join(td, f"{tag}.statement")
            pf_p = os.path.join(td, f"{tag}.proof")
            with open(st_p, "w", encoding="utf-8") as sf:
                sf.write("\n".join(stmt_lines) + "\n")
            with open(pf_p, "w", encoding="utf-8") as pf:
                pf.write("\n".join(pf_lines) + "\n")
            tbl_p = _prove.table_for(st_p)
            r1 = subprocess.run([ode_audit._find_odeverify(), tbl_p, st_p, pf_p], capture_output=True, text=True)
            self.assertNotEqual(r1.returncode, 0, f"{tag}: odeverify MUST refuse `t hold`")
            self.assertIn(
                "cannot hold a use of a definition here",
                r1.stdout + r1.stderr,
                f"{tag}: odeverify refused for wrong reason: {r1.stdout}{r1.stderr}",
            )
            with self.assertRaises(ode_audit.Verify2Refuse) as cm2:
                ode_audit.verify2_files(tbl_p, st_p, pf_p)
            self.assertIn(
                "cannot hold a use of a definition here",
                str(cm2.exception),
                f"{tag}: verify2 refused for wrong reason: {cm2.exception}",
            )

        def _extract_stmt_and_helper_pf(td, tag, src, fn_name):
            ode_p = os.path.join(td, f"{tag}.ode")
            with open(ode_p, "w", encoding="utf-8") as f:
                f.write(src)
            o_p = os.path.join(td, f"{tag}.o")
            p_p = os.path.join(td, f"{tag}.proof")
            res = ode_audit.pack_verified(
                ode_p, None, o_p, p_p,
                fn_name=fn_name, target="x86_64", c_abi=True,
                verifier="both",
            )
            self.assertEqual(res.get("verdict"), "shown", f"{tag} baseline failed: {res}")
            with open(p_p, encoding="utf-8") as pf:
                order, helper_spec, raw_pf = ode_audit.split_proof_bundle(pf.read())
            sym = res["symbol"]
            bound_spec = res["canonical_ocl"].replace("\ncontract (", f"\ncontract {sym}(", 1)
            if bound_spec.startswith("contract ("):
                bound_spec = f"contract {sym}(" + bound_spec[len("contract ("):]
            comb_spec = (bound_spec + "\n" + helper_spec) if helper_spec.strip() else bound_spec
            ord_fns = _prove.ordered([(o_p, s) for s in (order or [sym])])
            stmt_lines = _prove.statement(comb_spec, ord_fns)
            return sym, stmt_lines, raw_pf

        with tempfile.TemporaryDirectory() as td:
            # (a) Outside `symCallPlain`: caller's own `returns f(x) + 1` hits `heldFor` with `holdOk = false`
            src_a = r"""
def f(x) { x }
fn top_a(x: u64) -> u64
    requires x < 100
    returns f(x) + 1
{
    return x + 1
}
"""
            sym_a, stmt_a, _ = _extract_stmt_and_helper_pf(td, "neg_a", src_a, "top_a")
            _assert_t_hold_refused(td, "neg_a", stmt_a, [f"for {sym_a}", "t hold"])

            # (b) Inside a symbolic `.bit` `ifx` branch of a callee `returns` (`holdOk := false` reset)
            src_b = r"""
def fa(x) { 1 }
def fb(x) { 2 }
fn cal_b(b: u64) -> u64
    requires b <= 1
    returns if b == 1 then fa(b) + 1 else fb(b) + 1
    trace depends on b
{
    if b == 1 { return 2 }
    return 3
}
fn top_b(b: u64) -> u64
    requires b <= 1
    returns if b == 1 then 2 else 3
    trace depends on b
    stack 128
{
    let v: u64 := cal_b(b)
    return v
}
"""
            sym_b, stmt_b, raw_pf_b = _extract_stmt_and_helper_pf(td, "neg_b", src_b, "top_b")
            helper_pf_b = raw_pf_b.split(f"\nfor {sym_b}")[0].splitlines()
            _assert_t_hold_refused(td, "neg_b", stmt_b, helper_pf_b + [f"for {sym_b}", "t hold"])

            # (c) Inside a non-byte `argumentV` position of a callee `returns` (`holdOk := false` reset)
            src_c = r"""
def inner(x) { x }
def outer(y) { y + 1 }
fn cal_c(x: u64) -> u64
    requires x < 100
    returns outer(inner(x)) + 1
{
    return x + 2
}
fn top_c(x: u64) -> u64
    requires x < 100
    returns x + 2
    stack 128
{
    let v: u64 := cal_c(x)
    return v
}
"""
            sym_c, stmt_c, raw_pf_c = _extract_stmt_and_helper_pf(td, "neg_c", src_c, "top_c")
            helper_pf_c = raw_pf_c.split(f"\nfor {sym_c}")[0].splitlines()
            _assert_t_hold_refused(td, "neg_c", stmt_c, helper_pf_c + [f"for {sym_c}", "t hold"])

    def test_14_step1_audit_fixes_both_isas(self):
        """Step-1 audit regressions: (a) wrapper `def wrap_b(b, i) { b[i] }` preserves `isByte`
        across `t open` for `t hold` even inside a symbolic `if` (`holdOk = false`);
        (b) `need spec` retries `t hold` with `t open` when `b[0] < 10` needs unfolding;
        (c) 5 sequential outer `t hold -> t open` fallbacks succeed."""
        src_wrap = r"""
def d1(k, i) { (k[i] + 1) % 256 }
def d2(k, i) { d1(k, i) }
def d3(k, i) { d2(k, i) }
def d4(k, i) { d3(k, i) }
def d5(k, i) { d4(k, i) }
def d6(k, i) { d5(k, i) }
def d7(k, i) { d6(k, i) }
def mk_b(k) { [d7(k, i) for i in 0..16] }
def wrap_b(b, i) { b[i] }
def wrap_b2(b, i) { wrap_b(b, i) }

fn fill_b(dst: 16 bytes, k: 16 bytes)
    requires disjoint(dst, k, 1)
    ensures dst = mk_b(k)
{
    for i in 0..16
        writes dst[.. i] = mk_b(k)
    {
        dst[i] := (k[i] + 1) & 255
    }
}

fn cal_wrap(b: 16 bytes, x: u64) -> u64
    requires x <= 1
    returns if x == 0 then (wrap_b2(b, 2) + 1) - (wrap_b2(b, 2) + 1) else 0
    trace depends on x
{
    if x == 0 {
        let v: u64 := b[2]
        return (v + 1) - (v + 1)
    }
    return 0
}

fn top_wrap(k: 16 bytes, x: u64) -> u64
    requires x <= 1
    returns 0
    trace depends on x
    stack 256
{
    buf b[16]
    fill_b(b, k)
    let r: u64 := cal_wrap(b, x)
    return r
}
"""
        src_inner_fb = r"""
def const2(i) { 2 }
def mk_c() { [const2(i) for i in 0..8] }
def pick_c(b) { if b[0] < 10 then 1 else 2 }
def want1(x) { if x == 0 then 1 else 1 }

fn fill_c(dst: 8 bytes)
    ensures dst = mk_c()
{
    for i in 0..8
        writes dst[.. i] = mk_c()
    {
        dst[i] := 2
    }
}

fn cal_pick(b: 8 bytes) -> u64
    returns pick_c(b)
{
    let v: u64 := b[0]
    return select(v < 10, 1, 2)
}

fn top_inner_fb() -> u64
    returns want1(0)
    stack 256
{
    buf b[8]
    fill_c(b)
    let r: u64 := cal_pick(b)
    return r
}
"""
        src_five_fb = r"""
def flg(x) { if x < 2 then 1 else 2 }

fn cal_f(x: u64) -> u64
    requires x < 10
    returns flg(x) + 1
    trace depends on x
{
    if x < 2 { return 2 }
    return 3
}

fn top_five_fb(x: u64) -> u64
    requires x == 0
    returns 13
    trace depends on x
    stack 256
{
    let s: u64 := 0
    let a1: u64 := cal_f(x)
    if a1 >= 3 { return 999 }
    s := s + 2
    let a2: u64 := cal_f(x + 1)
    if a2 >= 3 { return 999 }
    s := s + 2
    let a3: u64 := cal_f(x + 2)
    if a3 < 3 { return 999 }
    s := s + 3
    let a4: u64 := cal_f(x + 3)
    if a4 < 3 { return 999 }
    s := s + 3
    let a5: u64 := cal_f(x + 4)
    if a5 < 3 { return 999 }
    s := s + 3
    return s
}
"""
        for arch in ("x86_64", "arm64"):
            for label, src, fn_name in (
                ("wrap_b", src_wrap, "top_wrap"),
                ("inner_fb", src_inner_fb, "top_inner_fb"),
                ("five_fb", src_five_fb, "top_five_fb"),
            ):
                with self.subTest(arch=arch, case=label):
                    with tempfile.TemporaryDirectory() as td:
                        od = os.path.join(td, f"{label}_{arch}.ode")
                        with open(od, "w", encoding="utf-8") as f:
                            f.write(src)
                        out_obj = os.path.join(td, f"{label}_{arch}.o")
                        out_pf = os.path.join(td, f"{label}_{arch}.proof")
                        res = ode_audit.pack_verified(
                            od, fn_name, out_obj, out_pf, target=arch, verifier="both"
                        )
                        self.assertEqual(res["verdict"], "shown")
                        if label == "wrap_b":
                            with open(out_pf, encoding="utf-8") as f:
                                self.assertIn("t hold", f.read())


if __name__ == "__main__":
    unittest.main()
