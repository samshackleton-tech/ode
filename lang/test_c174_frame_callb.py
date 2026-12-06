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


if __name__ == "__main__":
    unittest.main()
