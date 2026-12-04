#!/usr/bin/env python3
"""Causal tests for Commit 130 Wirthian ergonomics improvements:
1. 6.2: Private helper `fn`s with written buffer parameters auto-derive pairwise
   `requires disjoint(w, other, 1)` (while exported C-ABI functions keep explicit
   `requires disjoint(...)` so `.ocl` stays self-contained and contract IDs stay the same).
2. 7.5 (TOOWTDI): `requires x % A == 0` / `(x & (A-1)) == 0` for power-of-two `A >= 2`
   produces an immediate parse-time lint pointing directly to `requires aligned(x, A)`.
3. 7.3: Nested-call register-allocation failures name the source call `f(...)` instead of
   leaking synthetic `__call_0` temporary names.
"""
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for p in (HERE, os.path.join(ROOT, "proof-core")):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit
import ode_unified


class TestWirthErgonomicsC130(unittest.TestCase):
    def test_01_private_helper_auto_disjoint_both_arches(self):
        """Private helper writing `dst` omits `requires disjoint(src, dst, 1)` and dual-verifies
        on x86_64 and arm64; exported C-ABI fn without `requires disjoint` is still refused."""
        src = """\
def xor_byte(a, k) {
    [ (a[i] ^ k) for i in 0..4 ]
}

fn xor_helper(src: 4 bytes, dst: 4 bytes, k: u8)
    ensures dst = xor_byte(src, k)
    trace depends on nothing
{
    unroll i in 0..4 {
        dst[i] := src[i] ^ k
    }
}

fn xor_entry(a: 4 bytes, out: 4 bytes, k: u8)
    requires disjoint(a, out, 1)
    ensures out = xor_byte(a, k)
    trace depends on nothing
{
    xor_helper(a, out, k)
}
"""
        # Use variable-length buffers so byte loads/stores work on both targets cleanly
        src_dyn = """\
def xor_w(w) {
    [ w[0] ^ w[4], w[1] ^ w[5], w[2] ^ w[6], w[3] ^ w[7] ]
}

fn xor_helper(src: 32 bytes, dst: 16 bytes)
    ensures dst = bytes_of(xor_w(words(src)))
    trace depends on nothing
{
    let v0: u32x4 := src.u32x4(0)
    let v1: u32x4 := src.u32x4(16)
    dst.u32x4(0) := v0 ^ v1
}

fn xor_entry(a: 32 bytes, out: 16 bytes)
    requires disjoint(a, out, 1)
    ensures out = bytes_of(xor_w(words(a)))
    trace depends on nothing
{
    xor_helper(a, out)
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_autodj_") as td:
            p = os.path.join(td, "t.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src_dyn)
            for arch in ("x86_64", "arm64"):
                res = ode_audit.pack_verified(
                    p, None, os.path.join(td, f"{arch}.o"), os.path.join(td, f"{arch}.proof"),
                    fn_name="xor_entry", target=arch, c_abi=True, verifier="odeverify",
                )
                self.assertEqual(res["verdict"], "shown", arch)

            # Exported C-ABI fn omitting `requires disjoint(a, out, 1)` MUST still be refused!
            bad_export = src_dyn.replace("    requires disjoint(a, out, 1)\n", "")
            self.assertNotEqual(bad_export, src_dyn)
            p_bad = os.path.join(td, "bad_exp.ode")
            with open(p_bad, "w", encoding="utf-8") as f:
                f.write(bad_export)
            with self.assertRaises(ode_audit.PackProofError) as ctx:
                ode_audit.pack_verified(
                    p_bad, None, os.path.join(td, "b.o"), os.path.join(td, "b.proof"),
                    fn_name="xor_entry", target="x86_64", c_abi=True,
                )
            self.assertIn("disjoint", ctx.exception.reason)

    def test_02_requires_alignment_toowtdi_lint(self):
        """`requires x % 4 == 0` and `requires (x & 15) == 0` fail immediately with `aligned(x, A)` hint;
        non-power-of-two `x % 3 == 0` does not falsely suggest `aligned(x, 3)`."""
        base = """\
fn f(x: u64) -> u64
    requires {REQ}
    returns x
    trace depends on x
{
    return x
}
"""
        for req, want in (
            ("x % 4 == 0", "aligned(x, 4)"),
            ("0 == x % 8", "aligned(x, 8)"),
            ("(x & 15) == 0", "aligned(x, 16)"),
            ("x & 0x3f == 0", "aligned(x, 64)"),
        ):
            src = base.replace("{REQ}", req)
            with self.assertRaises(ode_unified.UnifiedErr, msg=req) as ctx:
                parsed = ode_unified.parse_unified(src, "<lint>", c_abi_fn="f")
                ode_unified.extract_spec(parsed, target_key="x86_64", fn_name="f", src="<lint>")
            self.assertIn(want, str(ctx.exception), req)

        # Non-power-of-two `% 3 == 0` must NOT trigger a bogus `aligned(x, 3)` suggestion
        src3 = base.replace("{REQ}", "x % 3 == 0")
        parsed3 = ode_unified.parse_unified(src3, "<lint3>", c_abi_fn="f")
        spec3, _ = ode_unified.extract_spec(parsed3, target_key="x86_64", fn_name="f", src="<lint3>")
        self.assertIn("x % 3 == 0", spec3)

    def test_03_nested_call_regalloc_never_leaks_synthetic_call_name(self):
        """Nested-call register overflow names the source callee (`id1(...)`), never `__call_0`."""
        src_nc = """\
fn id1(x: number, y: number, z: number, u: number, v: number, w: number) -> u64
    requires x <= 100, y <= 100, z <= 100, u <= 100, v <= 100, w <= 100
    returns x
    trace depends on x, y, z, u, v, w
{
    let t1: u64 := y + 1
    let t2: u64 := z + 1
    let t3: u64 := u + 1
    let t4: u64 := v + 1
    let t5: u64 := w + 1
    let t6: u64 := (t1 + t2 + t3 + t4 + t5) * 0
    return x + t6
}
fn nested_spill(a: number, b: number, c: number, d: number, e: number, f: number) -> u64
    requires a <= 10, b <= 10, c <= 10, d <= 10, e <= 10, f <= 10
    returns a + b + c + d + e + f
    trace depends on a, b, c, d, e, f
{
    let g: u64 := a + b
    let r: u64 := id1(
        id1(a, b, c, d, e, f),
        id1(b, c, d, e, f, a),
        c, d, e, f
    )
    return r + b + c + d + e + f + g
}
"""
        parsed = ode_unified.parse_unified(src_nc, "<nc>", c_abi_fn="nested_spill")
        with self.assertRaises(ode_unified.UnifiedErr) as ctx:
            ode_unified._select_impl(parsed["fns_by_name"]["nested_spill"], "x86_64", "<nc>")
        msg = str(ctx.exception)
        self.assertIn("the return value of nested call `id1(...)`", msg)
        self.assertIn("nested-call temporary", msg)
        self.assertIn("call-live constraint: `result of id1(...)`", msg)
        self.assertNotIn("__call_", msg)


if __name__ == "__main__":
    unittest.main()
