#!/usr/bin/env python3
"""Causal tests for Proposal 1 (`paper/PROPOSALS/bool-bitops-01.md`):
non-splitting 0/1 bitwise `&` and `|` in `Core.lean` and `verify2-rs`."""
import os
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "lang"))
sys.path.insert(0, os.path.join(ROOT, "core"))
sys.path.insert(0, os.path.join(ROOT, "proof-core"))

import ode_audit
import prove

X86_TAB = os.path.join(ROOT, "core", "x86.tab")
ODEVERIFY = os.path.join(ROOT, "proof-core", ".lake", "build", "bin", "odeverify")
VERIFY2 = os.path.join(ROOT, "proof-core", "verify2-rs", "target", "release", "ode-verify2")
HAVE_BINS = os.path.isfile(ODEVERIFY) and os.path.isfile(VERIFY2)


def _pack(src, entry, arch):
    with tempfile.TemporaryDirectory() as td:
        p = os.path.join(td, f"{entry}.ode")
        with open(p, "w", encoding="utf-8") as f:
            f.write(src)
        return ode_audit.pack_verified(
            p,
            out_obj=os.path.join(td, f"{entry}.o"),
            out_proof=os.path.join(td, f"{entry}.proof"),
            fn_name=entry,
            target=arch,
            c_abi=True,
            verifier="both",
        )


def _run_both(stmt_txt, proof_txt):
    with tempfile.TemporaryDirectory() as td:
        sp = os.path.join(td, "t.stmt")
        pp = os.path.join(td, "t.proof")
        with open(sp, "w", encoding="utf-8") as f:
            f.write(stmt_txt)
        with open(pp, "w", encoding="utf-8") as f:
            f.write(proof_txt)
        rl = subprocess.run([ODEVERIFY, X86_TAB, sp, pp], capture_output=True, text=True)
        rv = subprocess.run([VERIFY2, X86_TAB, sp, pp], capture_output=True, text=True)
        return (rl.returncode, (rl.stdout + rl.stderr).strip()), (rv.returncode, (rv.stdout + rv.stderr).strip())


class TestBoolBitops01(unittest.TestCase):
    @unittest.skipUnless(HAVE_BINS, "requires built odeverify and ode-verify2")
    def test_01_chain_8_flags_with_and_no_select_splits_both_arches(self):
        """8 chained 0/1 `&` flags verify cleanly on x86_64 and arm64 with dual verifiers."""
        src = """
def ok_byte(b) {
    if b >= 65 && b <= 90 then 1 else 0
}

def all8_ok(buf) {
    if ok_byte(buf[0]) == 1 && ok_byte(buf[1]) == 1 && ok_byte(buf[2]) == 1 && ok_byte(buf[3]) == 1
       && ok_byte(buf[4]) == 1 && ok_byte(buf[5]) == 1 && ok_byte(buf[6]) == 1 && ok_byte(buf[7]) == 1
    then 1 else 0
}

fn check_one(b: u64) -> u64
    requires b < 256
    returns ok_byte(b) below 2
    trace depends on
{
    return select((b -% 65) <= 25, 1, 0)
}

fn check8_and(buf: n bytes, n: u64) -> u64
    requires n == 8
    returns all8_ok(buf) below 2
    trace depends on n
{
    var ok: u64 := check_one(buf[0])
    ok := ok & check_one(buf[1])
    ok := ok & check_one(buf[2])
    ok := ok & check_one(buf[3])
    ok := ok & check_one(buf[4])
    ok := ok & check_one(buf[5])
    ok := ok & check_one(buf[6])
    ok := ok & check_one(buf[7])
    return ok
}
"""
        for arch in ("x86_64", "arm64"):
            res = _pack(src, "check8_and", arch)
            self.assertEqual(res["verdict"], "shown", arch)

    @unittest.skipUnless(HAVE_BINS, "requires built odeverify and ode-verify2")
    def test_02_chain_8_error_flags_with_or_no_select_splits_both_arches(self):
        """8 chained 0/1 `|` error flags verify cleanly on x86_64 and arm64 with dual verifiers."""
        src = """
def bad_byte(b) {
    if b >= 65 && b <= 90 then 0 else 1
}

def any8_bad(buf) {
    if bad_byte(buf[0]) == 1 || bad_byte(buf[1]) == 1 || bad_byte(buf[2]) == 1 || bad_byte(buf[3]) == 1
       || bad_byte(buf[4]) == 1 || bad_byte(buf[5]) == 1 || bad_byte(buf[6]) == 1 || bad_byte(buf[7]) == 1
    then 1 else 0
}

fn is_bad(b: u64) -> u64
    requires b < 256
    returns bad_byte(b) below 2
    trace depends on
{
    return select((b -% 65) <= 25, 0, 1)
}

fn check8_or(buf: n bytes, n: u64) -> u64
    requires n == 8
    returns any8_bad(buf) below 2
    trace depends on n
{
    var bad: u64 := is_bad(buf[0])
    bad := bad | is_bad(buf[1])
    bad := bad | is_bad(buf[2])
    bad := bad | is_bad(buf[3])
    bad := bad | is_bad(buf[4])
    bad := bad | is_bad(buf[5])
    bad := bad | is_bad(buf[6])
    bad := bad | is_bad(buf[7])
    return bad
}
"""
        for arch in ("x86_64", "arm64"):
            res = _pack(src, "check8_or", arch)
            self.assertEqual(res["verdict"], "shown", arch)

    @unittest.skipUnless(HAVE_BINS, "requires built odeverify and ode-verify2")
    def test_03_loop_and_accumulator_ct_pattern_both_arches(self):
        """Loop combining 0/1 validity flags via `ok := ok & flag` dual-verifies on both arches."""
        src = """
def ok_b(b) {
    if b >= 65 && b <= 90 then 1 else 0
}

def all_ok_from(buf, i, n, acc) {
    if i >= n then acc
    else all_ok_from(buf, i + 1, n, if acc == 1 && ok_b(buf[i]) == 1 then 1 else 0)
}

fn ok_one(b: u64) -> u64
    requires b < 256
    returns ok_b(b) below 2
    trace depends on
{
    return select((b -% 65) <= 25, 1, 0)
}

fn ct_all_upper(buf: n bytes, n: u64) -> u64
    requires n <= 64
    returns all_ok_from(buf, 0, n, 1) below 2
    trace depends on n
{
    var ok: u64 := 1
    for i in 0..n
        maintains ok <= 1
        maintains all_ok_from(buf, 0, n, 1) == all_ok_from(buf, i, n, ok)
    {
        let f := ok_one(buf[i])
        ok := ok & f
    }
    return ok
}
"""
        for arch in ("x86_64", "arm64"):
            res = _pack(src, "ct_all_upper", arch)
            self.assertEqual(res["verdict"], "shown", arch)

    @unittest.skipUnless(HAVE_BINS, "requires built odeverify and ode-verify2")
    def test_04_soundness_non_bit_and_refused_by_both_verifiers(self):
        """Non-0/1 variable `and64` (e.g. `a < 4, b < 4`) MUST NOT falsely prove `(a & b) <= 1`."""
        # Pack the valid `a < 2, b < 2` proof of `returns 0`, then weaken `below a 2` / `below b 2`
        # to `below a 4` / `below b 4` in the emitted statement. If a verifier omits the `a <= 1` /
        # `b <= 1` entailment on variable `and64`, it falsely accepts the proof of `returns 0` even
        # though `bad_and(3, 3)` returns `1`.
        src = """
fn bad_and(a: u64, b: u64) -> u64
    requires a < 2
    requires b < 2
    returns 0
    trace depends on a, b
{
    let c: u64 := a & b
    if c < 2 { return 0 }
    return 1
}
"""
        import statement as stmt_mod
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, "b.ode")
            obj = os.path.join(td, "b.o")
            pf = os.path.join(td, "b.proof")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src)
            res = ode_audit.pack_verified(
                p, out_obj=obj, out_proof=pf, fn_name="bad_and", target="x86_64", c_abi=True, verifier="both"
            )
            self.assertEqual(res["verdict"], "shown")
            named_spec = res["canonical_ocl"].replace("contract (", f"contract {res['symbol']}(", 1)
            stmt_lines = stmt_mod.statement(named_spec, [(obj, res["symbol"])])
            st_txt = "\n".join(stmt_lines) + "\n"
            self.assertIn("below a0 2", st_txt)
            self.assertIn("below a1 2", st_txt)
            mut_txt = st_txt.replace("below a0 2", "below a0 4").replace("below a1 2", "below a1 4")
            with open(pf, "r", encoding="utf-8") as f:
                pf_txt = f.read()
            (rc_l, out_l), (rc_v, out_v) = _run_both(mut_txt, pf_txt)
            self.assertNotEqual(rc_l, 0, f"odeverify accepted non-bit and64: {out_l}")
            self.assertNotEqual(rc_v, 0, f"ode-verify2 accepted non-bit and64: {out_v}")

    def test_05_both_searches_hint_recommends_bitop_for_flags(self):
        """When BOTH_SEARCHES hits >=6 splits, extra_note advises bitwise `&`/`|` for 0/1 flags."""
        exc = RuntimeError(
            f"prove: no proof of ct_foo found ({prove.BOTH_SEARCHES}).\n"
            "The verifier's last word:\nneed below\nin ct_foo\n"
        )
        compiled = {
            "ct_foo": {
                "source_name": "ct_foo",
                "line_map": {i * 4: (10 + i, "", "csel x0, x1, x2, eq") for i in range(8)},
            }
        }
        with self.assertRaises(ode_audit.PackProofError) as ctx:
            ode_audit._raise_pack_proof_error(
                exc, "/nonexistent.stmt", "/nonexistent.proof", {}, compiled, "", "arm64"
            )
        self.assertIn("ok & flag", ctx.exception.extra_note)

    @unittest.skipUnless(HAVE_BINS, "requires built odeverify and ode-verify2")
    def test_06_single_loop_ct_base32_decode_with_bitand_both_arches(self):
        """Real ct_base32_decode spec verified in ONE loop combining 8 validity flags via `&` (0 select splits)."""
        spec_path = os.path.join(ROOT, "paper", "EXPERIMENTS", "tasks", "ct_base32_decode_spec.ode")
        with open(spec_path, "r", encoding="utf-8") as f:
            spec_src = f.read()
        src = spec_src + """
fn b32_dec_fn(c: u8) -> u64
    returns b32_dec(c) below 64
    trace depends on nothing
{
    var r: u64 := 0
    r := select((c -% 50) <= 5, c + 8, r)
    r := select((c -% 97) <= 25, c -% 65, r)
    return r
}

fn b32_ok_fn(c: u8) -> u64
    returns b32_ok(c) below 2
    trace depends on nothing
{
    let d: u64 := b32_dec_fn(c)
    return select(d >= 32, 1, 0)
}

fn ct_base32_decode(out: 100 bytes, src: n bytes, n: number)
    requires disjoint(out, src, 1)
    requires n >= 160
    requires n <= 160
    ensures out = b32_decode(src)
    returns b32_valid(src)
    trace depends on n
    stack 128
{
    var ok: u64 := 1
    for g in 0..20
        maintains 0 <= ok, ok <= 1
        maintains b32_valid(src) == b32_valid_from(src, 8 * g, ok)
        writes out[.. 5 * g] = b32_decode(src)
    {
        let si: u64 := g << 3
        let di: u64 := (g << 2) + g
        let v0: u64 := b32_dec_fn(src[si]) & 31
        let v1: u64 := b32_dec_fn(src[si + 1]) & 31
        out[di] := (v0 << 3) + (v1 >> 2)
        let v2: u64 := b32_dec_fn(src[si + 2]) & 31
        let v3: u64 := b32_dec_fn(src[si + 3]) & 31
        out[di + 1] := ((v1 & 3) << 6) + (v2 << 1) + (v3 >> 4)
        let v4: u64 := b32_dec_fn(src[si + 4]) & 31
        out[di + 2] := ((v3 & 15) << 4) + (v4 >> 1)
        let v5: u64 := b32_dec_fn(src[si + 5]) & 31
        let v6: u64 := b32_dec_fn(src[si + 6]) & 31
        out[di + 3] := ((v4 & 1) << 7) + (v5 << 2) + (v6 >> 3)
        let v7: u64 := b32_dec_fn(src[si + 7]) & 31
        out[di + 4] := ((v6 & 7) << 5) + v7
        ok := ok & b32_ok_fn(src[si])
        ok := ok & b32_ok_fn(src[si + 1])
        ok := ok & b32_ok_fn(src[si + 2])
        ok := ok & b32_ok_fn(src[si + 3])
        ok := ok & b32_ok_fn(src[si + 4])
        ok := ok & b32_ok_fn(src[si + 5])
        ok := ok & b32_ok_fn(src[si + 6])
        ok := ok & b32_ok_fn(src[si + 7])
    }
    return ok
}
"""
        for arch in ("x86_64", "arm64"):
            res = _pack(src, "ct_base32_decode", arch)
            self.assertEqual(res["verdict"], "shown", arch)

    @unittest.skipUnless(HAVE_BINS, "requires built odeverify and ode-verify2")
    def test_07_bit_ifx_general_constant_arms_no_split_both_arches(self):
        """`if bit == 0 then 0 else 2` and `if bit == 1 then 10 else 3` fold linearly with 0 splits."""
        src = """
def ok_b(b) {
    if b >= 65 && b <= 90 then 1 else 0
}

def scaled_op(b) {
    if ok_b(b) == 0 then 0 else 2
}

def affine_score(b) {
    if ok_b(b) == 1 then 10 else 3
}

fn ok_one(b: u64) -> u64
    requires b < 256
    returns ok_b(b) below 2
    trace depends on nothing
{
    return select((b -% 65) <= 25, 1, 0)
}

fn a_op_fn(b: u64) -> u64
    requires b < 256
    returns scaled_op(b)
    trace depends on nothing
{
    let k: u64 := ok_one(b)
    return k + k
}

fn score_fn(b: u64) -> u64
    requires b < 256
    returns affine_score(b)
    trace depends on nothing
{
    let k: u64 := ok_one(b)
    return 3 + 7 * k
}
"""
        for arch in ("x86_64", "arm64"):
            for fn in ("a_op_fn", "score_fn"):
                res = _pack(src, fn, arch)
                self.assertEqual(res["verdict"], "shown", (arch, fn))

    @unittest.skipUnless(HAVE_BINS, "requires built odeverify and ode-verify2")
    def test_08_bit_ifx_symbolic_arms_fallback_both_arches(self):
        """`if bit == 0 then 0 else v` with symbolic arm `v` falls back cleanly instead of refusing."""
        src = """
def masked_val(a, b, v) {
    if a == 0 then 0 else v
}

fn masked_when_sum_zero(a: u64, b: u64, v: u64) -> u64
    requires a < 2
    requires b < 2
    requires a + b <= 0
    requires v < 100
    returns masked_val(a, b, v)
    trace depends on nothing
{
    return 0
}
"""
        for arch in ("x86_64", "arm64"):
            res = _pack(src, "masked_when_sum_zero", arch)
            self.assertEqual(res["verdict"], "shown", arch)

    @unittest.skipUnless(HAVE_BINS, "requires built odeverify and ode-verify2")
    def test_09_bit_ifx_two_bit_arms_cond_fallback_both_arches(self):
        """Nested bit condition `if a == 1 then (b == 1) else (c == 1)` falls back cleanly."""
        src = """
def mux_bit(a, b, c) {
    if (if a == 1 then b == 1 else c == 1) then 1 else 0
}

fn mux_when_sum_zero(a: u64, d: u64, b: u64, c: u64) -> u64
    requires a < 2
    requires d < 2
    requires a + d <= 0
    requires b < 2
    requires c < 2
    returns mux_bit(a, b, c) below 2
    trace depends on nothing
{
    return c
}
"""
        for arch in ("x86_64", "arm64"):
            res = _pack(src, "mux_when_sum_zero", arch)
            self.assertEqual(res["verdict"], "shown", arch)


if __name__ == "__main__":
    unittest.main()
