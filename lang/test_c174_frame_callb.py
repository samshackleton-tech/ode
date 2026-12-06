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


if __name__ == "__main__":
    unittest.main()
