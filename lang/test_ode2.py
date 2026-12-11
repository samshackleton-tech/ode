#!/usr/bin/env python3
"""Causal end-to-end tests for the Ode 2.0 front end (Layers 0-1: `ode2_parse`, `ode2_proto`,
`ode2_type`, `ode2_lower`) across both `x86_64` and `arm64` in both Lean `odeverify` and Rust
`ode-verify2` (`ODE_PROOF_CACHE=0`).

Covers every feature locked in `paper/PROPOSALS/ode-2-typeful-capability-language.md`:
  1. §8.1 `all_zero`: typed `spec fn` + `extern "C" fn` + `&[trace u8]` + `-> trace bool` + `stack(0)`.
  2. §8.2 SoA `[RankEntry; 4]` + strided `[u32; 4]` (`le_bytes(4, ...)`) + multi-FrameRun `pickFrameRun`.
  3. §8.3 Indexed `struct Fe[B: nat]` + `&Fe[B]` / `&out Fe[B]` + oblivious default + in-place
     `&mut [u32; 4] ~> [u32; 4]` with `old(x)` and `u32x4` SIMD vector ops.
  4. §8.4 `frame(x86_64) var st: DecodeState` (0 GPRs on x86_64, GPRs on arm64, identical `.ocl` ID),
     combined `&out` + scalar return `(h: u64)`, Post-ABI `calling { preserves_all }`, and `*%`.
  5. §8.5 `proto` / `mixin` / `fix` (`self`, `super`, `override`, contravariant `needs` refusal) +
     contracted `inline fn` higher-order lambdas (`return`-in-loop refusal).
  6. Exhaustive negative checks: Option 1A punctuation, totality (`decreases`), silent narrowing vs.
     branch narrowing, capability exclusivity/aliasing, `&out` read refusal, `&` write refusal,
     `old(...)` misuse, trace-boundary leak, and verifier refusal on wrong postconditions.
"""
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for p in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "core"), os.path.join(ROOT, "arm64")):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit
import ode_unified
import ode2_parse
import ode2_proto
import ode2_type
import ode2_lower

ARCHES = ("x86_64", "arm64")
VERIFY2_BIN = os.path.join(ROOT, "proof-core", "verify2-rs", "target", "release", "ode-verify2")
VERIFIER = "both" if os.path.exists(VERIFY2_BIN) else "odeverify"


def _pack_both(src, fn_name, check_same_id=True):
    ids = {}
    results = {}
    for target in ARCHES:
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, f"{fn_name}.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src)
            res = ode_audit.pack_verified(
                p,
                out_obj=os.path.join(td, "t.o"),
                out_proof=os.path.join(td, "t.proof"),
                fn_name=fn_name,
                target=target,
                verifier=VERIFIER,
            )
            assert res.get("verdict") == "shown", f"{fn_name} ({target}): {res}"
            vmap = res.get("verifiers") or {}
            assert vmap.get("odeverify", {}).get("ok") is True, f"odeverify failed: {vmap}"
            if VERIFIER == "both":
                assert vmap.get("verify2", {}).get("ok") is True, f"verify2 failed: {vmap}"
            sym = res.get("symbol", "")
            assert sym.startswith("ode_") and len(sym) == 56, sym
            ids[target] = sym
            results[target] = res
    if check_same_id:
        assert ids["x86_64"] == ids["arm64"], f"cross-target .ocl IDs differed: {ids}"
    return results


class TestOde2EndToEnd(unittest.TestCase):
    def test_01_all_zero_showcase_dual_isa_dual_verified(self):
        src = """
spec fn zeros_from(a: &[u8], i: nat) -> bool
    requires i <= a.len
    decreases a.len - i
{
    if i == a.len { true }
    else if a[i] != 0 { false }
    else { zeros_from(a, i + 1) }
}

extern "C" fn all_zero(a: &[trace u8]) -> trace bool
    ensures result == zeros_from(a, 0)
    stack(0)
{
    for i in 0..a.len
        invariant zeros_from(a, i) == zeros_from(a, 0)
    {
        if a[i] != 0 { return false }
    }
    return true
}
"""
        _pack_both(src, "all_zero", check_same_id=True)

    def test_02_soa_rank_entries_and_multi_strided_frameruns(self):
        src = """
struct RankEntry {
    start: trace u32,
    sym_off: trace u32,
}

spec fn rank_start(k: u64, i: nat) -> u32 { u32((k + i) & 0xffffffff) }
spec fn rank_off(k: u64, i: nat) -> u32 { u32((k + i + 10) & 0xffffffff) }
spec fn expected_out(k: u64) -> [u32; 4] {
    [u32((rank_start(k, i) + rank_off(k, i)) & 0xffffffff) for i in 0..4]
}

fn fill_u32s(out: &out [u32; 4], k: trace u64)
    requires k < 1000
    ensures out == [rank_start(k, i) for i in 0..4]
{
    for i in 0..4
        invariant out[0..i] == [rank_start(k, j) for j in 0..i]
    {
        out[i] := u32(k + i)
    }
}

fn fill_offs(out: &out [u32; 4], k: trace u64)
    requires k < 1000
    ensures out == [rank_off(k, i) for i in 0..4]
{
    for i in 0..4
        invariant out[0..i] == [rank_off(k, j) for j in 0..i]
    {
        out[i] := u32(k + i + 10)
    }
}

extern "C" fn soa_rank_sum(out: &out [u32; 4], k: trace u64)
    requires k < 1000
    ensures out == expected_out(k)
{
    var ranks: [RankEntry; 4]
    fill_u32s(&out ranks__start, k)
    fill_offs(&out ranks__sym_off, k)
    for i in 0..4
        invariant out[0..i] == expected_out(k)[0..i]
    {
        let a = ranks[i].start
        let b = ranks[i].sym_off
        out[i] := u32(a + b)
    }
}
"""
        _pack_both(src, "soa_rank_sum", check_same_id=True)

    def test_03_indexed_struct_fe_and_inplace_mut_simd_strong_update(self):
        src_fe = """
const MASK51: u64 = 0x7ffffffffffff

struct Fe[B: nat] {
    l0: u64<0..B>,
    l1: u64<0..B>,
}

fn fe_add(out: &out Fe[1 << 54], a: &Fe[1 << 51], b: &Fe[1 << 51])
    ensures out.l0 == (a.l0 +% b.l0),
            out.l1 == (a.l1 +% b.l1)
{
    out.l0 := a.l0 +% b.l0
    out.l1 := a.l1 +% b.l1
}

fn fe_carry_out(out: &out Fe[1 << 51], x: &Fe[1 << 54])
    ensures out.l0 == (x.l0 & MASK51),
            out.l1 == ((x.l1 +% (x.l0 >> 51)) & MASK51)
{
    let c0 = x.l0 >> 51
    out.l0 := x.l0 & MASK51
    out.l1 := (x.l1 +% c0) & MASK51
}
"""
        _pack_both(src_fe, "fe_add", check_same_id=True)
        _pack_both(src_fe, "fe_carry_out", check_same_id=True)

        # In-place `&mut [u32; 4] ~> [u32; 4]` with `old(x)` and `u32x4` SIMD vector ops!
        src_mut = """
spec fn add4_spec(x: &[u32; 4], y: &[u32; 4]) -> [u32; 4] {
    [x[0] +% y[0], x[1] +% y[1], x[2] +% y[2], x[3] +% y[3]]
}

extern "C" fn add4_inplace(x: &mut [u32; 4] ~> [u32; 4], y: &[u32; 4])
    ensures x == add4_spec(old(x), y)
{
    let vx: u32x4 = x.u32x4(0)
    let vy: u32x4 = y.u32x4(0)
    x.u32x4(0) := vx +% vy
}
"""
        # `x86_64` auto-infers `needs avx` for `u32x4`, whereas `arm64` uses baseline NEON.
        _pack_both(src_mut, "add4_inplace", check_same_id=False)

    def test_04_frame_x86_64_preserves_all_and_combined_out_scalar_return(self):
        src = """
const PRIME64_1: u64 = 0x9e3779b185ebca87

spec fn xxh_step(acc: u64, lane: u64) -> u64 {
    (acc +% (lane *% PRIME64_1))
}

spec fn out_byte(k: u64, i: nat) -> u8 {
    u8((k +% i) & 255)
}

struct DecodeState {
    acc: u64,
    cnt: trace u64<0..=8>,
}

fn xxh_round(acc: u64, lane: u64) -> u64
    ensures result == xxh_step(acc, lane)
    calling { preserves_all }
{
    let prod = lane *% PRIME64_1
    return acc +% prod
}

extern "C" fn frame_decode_mini(out: &out [u8; 8], seed: u64, lane: u64) -> (h: u64)
    ensures h == xxh_step(seed, lane),
            out == [out_byte(seed, i) for i in 0..8]
    stack(128)
{
    frame(x86_64) var st: DecodeState
    st.acc := xxh_round(seed, lane)
    st.cnt := 0
    for i in 0..8
        invariant out[0..i] == [out_byte(seed, j) for j in 0..i]
    {
        out[i] := u8(seed +% i)
    }
    return st.acc
}
"""
        # 1. Verify BOTH ISAs + BOTH verifiers + cross-target identical `.ocl` ID.
        _pack_both(src, "frame_decode_mini", check_same_id=True)

        # 2. Verify Post-ABI `calling { preserves_all }` on `xxh_round` actually preserves ALL
        # non-return caller-saved GPRs on x86_64 (rdi, rsi, rdx, rcx, r8, r9, r10, r11, rbx..r15).
        parsed = ode_unified.parse_unified(src, "s4.ode")
        im_x86 = parsed["fns_by_name"]["xxh_round"]["impls"]["x86_64"]
        call_txt = im_x86.get("calling_text") or ""
        for reg in ("rdi", "rsi", "rdx", "rcx", "r8", "r9", "r10", "r11", "rbx", "rbp", "r12", "r13", "r14", "r15"):
            self.assertIn(reg, call_txt, f"preserves_all missed {reg} in:\n{call_txt}")
        # 3. Verify `frame(x86_64) var st: DecodeState` lowers directly to `hl_ast.LetStmt(on_stack=True)`
        # on x86_64 and `on_stack=False` on arm64 (ZERO pre-2.0 text intermediate!).
        fn_im = parsed["fns_by_name"]["frame_decode_mini"]["impls"]
        x86_st = [s for s in fn_im["x86_64"]["stmts"] if getattr(s, "name", "") == "st__acc"]
        arm_st = [s for s in fn_im["arm64"]["stmts"] if getattr(s, "name", "") == "st__acc"]
        self.assertTrue(x86_st and x86_st[0].on_stack is True)
        self.assertTrue(arm_st and arm_st[0].on_stack is False)

    def test_05_proto_mixin_fix_and_contracted_inline_lambda(self):
        src = """
proto HashBase {
    spec fn step_spec(x: u64) -> u64 { x *% 0xff51afd7ed558ccd }
    fn step(x: u64) -> u64
        ensures result == self.step_spec(x)
    {
        return x *% 0xff51afd7ed558ccd
    }
    fn run_hash(x: u64) -> u64
        ensures result == self.step_spec(x)
    {
        return self.step(x)
    }
}

mixin HashFast on HashBase {
    override fn step(x: u64) -> u64
        ensures result == self.step_spec(x)
    {
        return super.step(x)
    }
}

module HashMod = fix(HashFast mix HashBase)

inline fn apply_twice(x: u64, f: inline fn(v: u64) -> u64 ensures result == v +% 1) -> u64
    ensures result == x +% 2
{
    let a = f(x)
    return f(a)
}

extern "C" fn test_lambda(x: u64) -> u64
    ensures result == x +% 2
{
    return apply_twice(x, inline fn(v: u64) -> u64 { v +% 1 })
}
"""
        _pack_both(src, "run_hash", check_same_id=False)
        _pack_both(src, "test_lambda", check_same_id=True)

    def test_06_negative_syntax_staging_type_capability_trace_and_verifier_refusals(self):
        # 1. Option 1A punctuation errors
        for bad in (
            "fn f(x: u64) -> u64 ensures result == x { let y := x\n return y }",
            "fn f(x: u64) -> u64 ensures result == x { var y: u64 = x\n return y }",
            "fn f(x: u64) -> u64 ensures result == x { var y: u64 := 0\n y = x\n return y }",
        ):
            with self.assertRaises(ode2_parse.Ode2ParseErr):
                ode2_parse.parse_ode2(bad, "bad_punct.ode")

        # 2. Contravariant `needs` violation in `mixin` override
        bad_needs = """
proto Base { fn f(x: u64) -> u64 ensures result == x { return x } }
mixin Sneaky on Base {
    override fn f(x: u64) -> u64 ensures result == x needs(avx512f) { return x }
}
module M = fix(Sneaky mix Base)
"""
        with self.assertRaisesRegex(ode2_proto.Ode2ProtoErr, "contravariant"):
            ode2_proto.stage_file(ode2_parse.parse_ode2(bad_needs, "bad_needs.ode"))

        # 3. `return` inside runtime loop in `inline fn`
        bad_inl = """
inline fn bad(n: trace u64) -> u64 {
    for i in 0..n { if i == 1 { return i } }
    return 0
}
"""
        with self.assertRaises(ode2_proto.Ode2ProtoErr):
            ode2_proto.stage_file(ode2_parse.parse_ode2(bad_inl, "bad_inl.ode"))

        # 4. Type / capability / refinement / trace refusals
        bad_typed = [
            ("rec_spec_no_dec", "spec fn r(n: nat) -> nat { if n == 0 { 0 } else { r(n - 1) } }"),
            ("while_no_dec", "fn f(n: trace u64) -> u64 ensures result == 0 { var i: trace u64 := 0\n while i < n { i := i +% 1 }\n return 0 }"),
            ("silent_narrow", "fn f(x: u64) -> u8 ensures result == u8(x) { let b: u8 = x\n return b }"),
            ("oblivious_branch", "fn f(x: u64) -> u64 ensures result == 1 { if x == 0 { return 1 }\n return 1 }"),
            ("read_out", "fn f(o: &out [u8; 4]) ensures o == [0 for i in 0..4] { let b = o[0]\n o[0] := b }"),
            ("write_ro", "fn f(a: &[u8; 4]) -> u64 ensures result == 0 { a[0] := 1\n return 0 }"),
            ("alias_mut", "fn g(a: &mut [u8; 4], b: &mut [u8; 4]) ensures a == b { a[0] := 0 }\nfn f(x: &mut [u8; 4]) ensures x == old(x) { g(&mut x, &mut x) }"),
            ("old_on_ro", "fn f(a: &[u8; 4]) -> u64 ensures result == old(a)[0] { return a[0] }"),
            ("no_ensures", "fn f(x: u64) -> u64 { return x }"),
        ]
        for label, code in bad_typed:
            with self.subTest(case=label):
                with self.assertRaises(ode2_type.Ode2TypeErr):
                    flat, mm = ode2_proto.stage_file(ode2_parse.parse_ode2(code, f"{label}.ode"))
                    ode2_type.check_module(flat, mm)

        # 5. Verifier refusal on wrong postcondition (both ISAs, both verifiers!)
        bad_post = """
extern "C" fn wrong_inc(x: u64) -> u64
    ensures result == x +% 2
{
    return x +% 3
}
"""
        for arch in ARCHES:
            with tempfile.TemporaryDirectory() as td:
                p = os.path.join(td, "bad.ode")
                with open(p, "w", encoding="utf-8") as f:
                    f.write(bad_post)
                with self.assertRaises((Exception, SystemExit)):
                    ode_audit.pack_verified(
                        p, out_obj=os.path.join(td, "t.o"), out_proof=os.path.join(td, "t.proof"),
                        fn_name="wrong_inc", target=arch, verifier=VERIFIER,
                    )


    def test_07_ode2_content_addressed_use_import_std_xxh64(self):
        xxh_path = os.path.join(ROOT, "std", "xxh64.ode")
        self.assertTrue(os.path.isfile(xxh_path))
        xxh_hash = ode_unified.module_hash_file(xxh_path)
        caller = f"""
use xxh = "{xxh_hash}"

spec fn out_byte(seed: u64, i: nat) -> u8 {{
    u8((seed +% i) & 255)
}}

struct DecodeState {{
    acc: u64,
    cnt: trace u64<0..=8>,
}}

extern "C" fn decode_with_xxh(out: &out [u8; 8], seed: u64, lane: u64) -> (h: u64)
    ensures h == xxh.xxh64_avalanche_spec(xxh.xxh64_step(seed, lane)),
            out == [out_byte(seed, i) for i in 0..8]
    stack(192)
{{
    frame(x86_64) var st: DecodeState
    let mixed = xxh.xxh64_mix_lane(seed, lane)
    st.acc := xxh.xxh64_avalanche(mixed)
    st.cnt := 0
    for i in 0..8
        invariant out[0..i] == [out_byte(seed, j) for j in 0..i]
    {{
        out[i] := u8(seed +% i)
    }}
    return st.acc
}}
"""
        ids = {}
        for target in ARCHES:
            with tempfile.TemporaryDirectory() as td:
                p = os.path.join(td, "caller.ode")
                with open(p, "w", encoding="utf-8") as f:
                    f.write(caller)
                res = ode_audit.pack_verified(
                    p,
                    out_obj=os.path.join(td, "t.o"),
                    out_proof=os.path.join(td, "t.proof"),
                    fn_name="decode_with_xxh",
                    target=target,
                    verifier=VERIFIER,
                    stores=[os.path.join(ROOT, "std")],
                )
                self.assertEqual(res.get("verdict"), "shown", res)
                vmap = res.get("verifiers") or {}
                self.assertTrue(vmap.get("odeverify", {}).get("ok"))
                if VERIFIER == "both":
                    self.assertTrue(vmap.get("verify2", {}).get("ok"))
                ids[target] = res.get("symbol")
        self.assertEqual(ids["x86_64"], ids["arm64"])


    def test_08_all_pre_2_0_syntax_refused_in_ode_and_ocl(self):
        """Every pre-2.0 `.ode` and `.ocl` syntax form must be refused loudly (TOOWTDI)."""
        import ode_canon
        import ode as kcheck_ode
        pre2_ode_samples = [
            ("def", "def f(x) { x + 1 }"),
            ("layout", "layout L 8 { a: number at 0 }"),
            ("sequence", "sequence S(x) { h[0] = x  h[i + 1] = h[i]  for i in 0..4 }"),
            ("legacy_asm_fn", 'fn foo as "foo" {\n  ret\n}\n'),
            ("old_bytes_param", "fn f(a: n bytes, n: number) returns 0 { return 0 }"),
            ("old_returns", "fn f(x: u64) -> u64 returns x { return x }"),
            ("old_trace_depends", "fn f(x: u64) -> u64 ensures result == x trace depends on x { return x }"),
            ("old_single_eq_ensures", "fn f(out: &out [u8; 4]) ensures out = [0 for i in 0..4] { out[0] := 0 }"),
            ("old_buf", "fn f(x: u64) -> u64 ensures result == x { buf tmp[8]\n return x }"),
            ("old_let_colon_eq", "fn f(x: u64) -> u64 ensures result == x { let y: u64 := x\n return y }"),
            ("old_maintains", "fn f(n: trace u64) -> u64 ensures result == 0 { for i in 0..n maintains i <= n { }\n return 0 }"),
            ("old_writes_loop", "fn f(out: &out [u8; 4]) ensures out == [0 for i in 0..4] { for i in 0..4 writes out[.. i] = g() { out[i] := 0 } }"),
            ("old_if_then_else", "spec fn f(x: u64) -> u64 { if x == 0 then 1 else 2 }"),
        ]
        for label, code in pre2_ode_samples:
            with self.subTest(pre2_ode=label):
                with self.assertRaises((ode2_parse.Ode2ParseErr, ode_unified.UnifiedErr)):
                    ode_unified.parse_unified(code, src=f"old_{label}.ode")

        pre2_ocl_samples = [
            ("ocl_def", "def f0(a0) { a0 }\ncontract (a0: number) { returns f0(a0)\n stack 0 }"),
            ("ocl_number_returns", "contract (a0: number) { returns a0\n stack 0 }"),
            ("ocl_trace_depends", "contract (a0: a1 bytes, a1: number) { returns 0\n trace depends on a0, a1\n stack 0 }"),
            ("ocl_single_eq", "contract (a0: 4 bytes) { ensures a0 = [0 for i in 0..4]\n stack 0 }"),
        ]
        for label, ocl in pre2_ocl_samples:
            with self.subTest(pre2_ocl=label):
                with self.assertRaises(ValueError):
                    ode_canon.canonicalize(ocl)
                with self.assertRaises(kcheck_ode.Err):
                    kcheck_ode.Spec(ocl)

        # Verify canonical `.ocl` produced for Ode 2.0 contains ZERO pre-2.0 keywords!
        az = """
spec fn zeros_from(a: &[u8], i: nat) -> bool
    requires i <= a.len
    decreases a.len - i
{
    if i == a.len { true }
    else if a[i] != 0 { false }
    else { zeros_from(a, i + 1) }
}
extern "C" fn all_zero(a: &[trace u8]) -> trace bool
    ensures result == zeros_from(a, 0)
    stack(0)
{
    for i in 0..a.len
        invariant zeros_from(a, i) == zeros_from(a, 0)
    {
        if a[i] != 0 { return false }
    }
    return true
}
"""
        c = ode_canon.canonicalize_ode(az, fn_name="all_zero", target="x86_64")
        txt = c["canonical"]
        self.assertIn("spec fn f0(", txt)
        self.assertIn("contract (a0: &[trace u8]) -> trace bool", txt)
        self.assertIn("ensures result == f0(a0, 0)", txt)
        self.assertIn("stack(0)", txt)
        for banned in ("def ", "returns ", "trace depends on", ": number", " then "):
            self.assertNotIn(banned, txt)


if __name__ == "__main__":
    unittest.main()
